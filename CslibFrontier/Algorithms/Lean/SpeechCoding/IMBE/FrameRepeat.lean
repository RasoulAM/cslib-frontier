/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Frame

import CslibFrontier.Algorithms.Lean.SpeechCoding.ErrorRate
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Frame repeats and muting in the IMBE vocoder

The decoder of the Project 25 vocoder counts the errors that the Golay and Hamming codes correct in
each received frame, `ε 0` to `ε 6`, and their total `ε_T`, equation (95). From the total it updates
an estimate `ε_R` of the error rate, equation (96): `ε_R(0) = 0.95 ε_R(-1) + 0.000365 ε_T`. It
repeats the previous frame if the decoded pitch code is not one of the 208 codes 0 to 207, or if
`ε 0 ≥ 2` and `ε_T ≥ 10 + 40 ε_R`, equations (97) and (98). It mutes if `ε_R > 0.0875`.

This file proves facts about these rules that the standard does not state. The Golay and Hamming
codes are perfect, so the decoder corrects at most three errors in each Golay vector and one in each
Hamming vector, and `ε_T ≤ 15`. The estimate then stays below `0.1095`. From the initial estimate
`0` the decoder cannot mute before the 32nd frame, 640 ms at 20 ms a frame, and some channel makes
it mute at the 32nd. From any estimate that the decoder can reach, five frames without corrected
errors end the muting. A burst of errors in three consecutive symbols, which the decoder corrects,
never causes a frame repeat.

## Main definitions

* `Cslib.IMBE.golayErrors`, `Cslib.IMBE.hammingErrors`: the corrected errors `ε 0` to `ε 6`.
* `Cslib.IMBE.totalErrors`: their total `ε_T`, equation (95).
* `Cslib.IMBE.nextErrorRate`: the estimate of the error rate, equation (96).
* `Cslib.IMBE.IsRepeat`: the test of Section 7.7, with equations (97) and (98).
* `Cslib.IMBE.IsMuted`: the test of Section 7.8.
* `Cslib.IMBE.DecoderState.next`: the state of the decoder after a frame, equations (99) to (104).
* `Cslib.IMBE.DecoderState.run`: the state after a list of frames, one after the other.

## Main results

* `Cslib.IMBE.totalErrors_le`: the decoder corrects at most 15 errors in a frame.
* `Cslib.IMBE.errorRate_run_lt`: the estimate stays below `0.1095`.
* `Cslib.IMBE.not_isMuted_run_of_length_le`: no muting in the first 31 frames from the initial
  estimate.
* `Cslib.IMBE.isMuted_run_replicate`: some frame, received 32 times, makes the decoder mute.
* `Cslib.IMBE.params_run_of_le_eleven`: from an estimate of at most `0.0875`, the decoder uses all
  frames with few errors.
* `Cslib.IMBE.not_isMuted_run_of_clean`: five frames without corrected errors end the muting.
* `Cslib.IMBE.not_isRepeat_of_burst`: a burst of three symbols causes no frame repeat.
* `Cslib.IMBE.params_next_of_burst`: after such a burst the decoder uses the decoded parameters,
  unless it mutes.

## Implementation notes

The rules follow the text of Sections 7.6 to 7.8. Flow Chart 9 of the standard differs from the
text: its repeat test is `ε_T ≥ 11` and `ε 0 ≥ 2`, it treats the invalid pitch codes 208 to 215,
216 to 219 and 220 to 255 in separate branches, and it has tests for a fourth consecutive invalid
frame and for `ε_R ≥ 0.085`, against the `ε_R > 0.0875` of the text. This file does not formalize
the flow chart.

Equation (98) writes the estimate `ε_R` without an index. The test uses the estimate `ε_R(0)` of the
current frame, which Section 7.6 names as one of the parameters that control the frame repeat. The
initial estimate is `0`, Annex A. The estimate is a real number, and it is updated after every
frame, also after a repeated or muted one. The model parameters of a frame are of any type `P`: the
repeat of Section 7.7 replaces all of them by those of the previous frame, equations (99) to (104),
and the muting of Section 7.8 does the same before it replaces the synthesized speech by noise, the
method that the standard recommends. The noise itself is not modelled.

## References

* [Telecommunications Industry Association, *Project 25 Vocoder Description*][TIA102BABA],
  Section 7.6, pp. 45-46 (equations (95) and (96)); Section 7.7, pp. 46-47 (equations (97) to
  (104));
  Section 7.8, p. 47; Annex A, p. 64 (the initial estimate); Flow Chart 9, pp. 111-112.
-/

public section

namespace Cslib.IMBE

open BitString Cslib.Code.XorLinear

/-- The number of errors that the decoder corrects in each of the vectors `c 0` to `c 3`, the values
`ε 0` to `ε 3` of Section 7.6. As in `decodeVectors`, the vectors `c 1` to `c 3` are first
demodulated with the decoded `u 0`. -/
@[expose] def golayErrors (c : CodeVectors) (j : Fin 4) : ℕ :=
  nearestErrors golayEncode
    (c.golay j ^^^ (modulation (nearestMessage golayEncode (c.golay 0))).golay j)

/-- The number of errors that the decoder corrects in each of the vectors `c 4` to `c 6`, the values
`ε 4` to `ε 6` of Section 7.6. -/
@[expose] def hammingErrors (c : CodeVectors) (j : Fin 3) : ℕ :=
  nearestErrors hammingEncode
    (c.hamming j ^^^ (modulation (nearestMessage golayEncode (c.golay 0))).hamming j)

/-- The total number of corrected errors `ε_T`, equation (95). -/
@[expose] def totalErrors (c : CodeVectors) : ℕ :=
  ∑ j, golayErrors c j + ∑ j, hammingErrors c j

/-- The estimate of the error rate of the current frame, equation (96), from the estimate `r` of the
previous frame and the total `εT` of corrected errors. -/
@[expose] noncomputable def nextErrorRate (r : ℝ) (εT : ℕ) : ℝ :=
  0.95 * r + 0.000365 * εT

/-- The frame repeat test of Section 7.7: the decoded pitch code `b0` is absent or not one of the
208 codes 0 to 207, or equations (97) and (98) hold. Here `ε0` is the number of errors corrected
in `c 0`, `εT` the total and `r` the estimate of the error rate. -/
@[expose] def IsRepeat (b0 : Option ℕ) (ε0 εT : ℕ) (r : ℝ) : Prop :=
  (match b0 with | none => True | some b => 207 < b) ∨ 2 ≤ ε0 ∧ 10 + 40 * r ≤ εT

/-- The muting test of Section 7.8: the estimate of the error rate is above `0.0875`. -/
@[expose] def IsMuted (r : ℝ) : Prop :=
  0.0875 < r

/-- What the decoder keeps from one frame to the next: the model parameters of the previous frame
and the estimate `ε_R(-1)` of its error rate. -/
@[ext]
structure DecoderState (P : Type*) where
  /-- The model parameters of the previous frame. -/
  params : P
  /-- The estimate of the error rate of the previous frame. -/
  errorRate : ℝ

namespace DecoderState

variable {P : Type*} (decode : P → List Bool → P)

open Classical in
/-- The state after the received frame `r`, where `decode p r` gives the model parameters of `r`
after a frame with the parameters `p`. The estimate of the error rate follows equation (96). If the
frame is repeated or muted, the parameters of the previous frame are kept, equations (99) to (104).
-/
@[expose] noncomputable def next (s : DecoderState P) (r : List Bool) : DecoderState P :=
  let ρ := nextErrorRate s.errorRate (totalErrors (deinterleave r))
  { params := if IsRepeat ((decodeFrame r).map (· 0)) (golayErrors (deinterleave r) 0)
        (totalErrors (deinterleave r)) ρ ∨ IsMuted ρ then s.params else decode s.params r
    errorRate := ρ }

/-- The state after the received frames `rs`, one after the other. -/
@[expose] noncomputable def run (s : DecoderState P) (rs : List (List Bool)) : DecoderState P :=
  rs.foldl (next decode) s

end DecoderState

/-! ### The number of corrected errors -/

/-- The decoder corrects at most three errors in each Golay vector: the Golay code is perfect. -/
theorem golayErrors_le (c : CodeVectors) (j : Fin 4) : golayErrors c j ≤ 3 :=
  nearestErrors_golayEncode_le _

/-- The decoder corrects at most one error in each Hamming vector: the Hamming code is perfect. -/
theorem hammingErrors_le (c : CodeVectors) (j : Fin 3) : hammingErrors c j ≤ 1 :=
  nearestErrors_le_of_card hammingEncode_xor (fun _ => three_le_weight_hammingEncode) (by decide) _

/-- **The decoder corrects at most 15 errors in a frame.** -/
theorem totalErrors_le (c : CodeVectors) : totalErrors c ≤ 15 := by
  have hg := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => golayErrors_le c j
  have hh := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hammingErrors_le c j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hg hh
  unfold totalErrors
  omega

/-- If `c 0` is within three errors of the sent vector, the decoder counts the errors of each vector
within its correction radius exactly. -/
private theorem errors_of_weight_le {u : Payload} {c : CodeVectors}
    (h0 : weight (equivBitVec.symm (c.golay 0 ^^^ (encodeVectors u).golay 0)) ≤ 3) :
    (∀ j, weight (equivBitVec.symm (c.golay j ^^^ (encodeVectors u).golay j)) ≤ 3 →
      golayErrors c j = weight (equivBitVec.symm (c.golay j ^^^ (encodeVectors u).golay j))) ∧
    ∀ j, weight (equivBitVec.symm (c.hamming j ^^^ (encodeVectors u).hamming j)) ≤ 1 →
      hammingErrors c j =
        weight (equivBitVec.symm (c.hamming j ^^^ (encodeVectors u).hamming j)) := by
  have hu : nearestMessage golayEncode (c.golay 0) = u.golay 0 := by
    simpa [decodeVectors, modulation] using (decodeVectors_of_weight_le h0).1 0 h0
  refine ⟨fun j h => ?_, fun j h => ?_⟩
  · have := nearestErrors_encode_xor golayEncode_xor (t := 3)
      (fun _ h => Nat.le_of_succ_le (seven_le_weight_golayEncode h)) (u.golay j) h
    rw [encodeVectors, xor_xor_xor_cancel_left] at this
    rwa [golayErrors, hu]
  · have := nearestErrors_encode_xor hammingEncode_xor (t := 1)
      (fun _ h => Nat.le_of_succ_le (three_le_weight_hammingEncode h)) (u.hamming j) h
    rw [encodeVectors, xor_xor_xor_cancel_left] at this
    rwa [hammingErrors, hu]

/-- Without errors, the decoder corrects none. -/
theorem totalErrors_deinterleave_interleave (u : Payload) :
    totalErrors (deinterleave (interleave (encodeVectors u))) = 0 := by
  rw [deinterleave_interleave]
  obtain ⟨hg, hh⟩ := errors_of_weight_le (u := u) (c := encodeVectors u) (by simp [weight])
  simp [totalErrors, hg _ (by simp [weight]), hh _ (by simp [weight]), weight]

/-- **A burst of three symbols.** If all the wrong bits among the 144 places of the received frame
are in three consecutive symbols, the decoder corrects at most one error in each vector. -/
theorem errors_le_one_of_burst (u : Payload) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 144, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 3) :
    (∀ j, golayErrors (deinterleave r) j ≤ 1) ∧ ∀ j, hammingErrors (deinterleave r) j ≤ 1 := by
  obtain ⟨hg, hh⟩ := weight_xor_le_one_of_burst _ r s hr
  obtain ⟨eg, eh⟩ := errors_of_weight_le (u := u) (c := deinterleave r) ((hg 0).trans (by decide))
  exact ⟨fun j => (eg j ((hg j).trans (by decide))).trans_le (hg j),
    fun j => (eh j (hh j)).trans_le (hh j)⟩

/-- A frame in which the decoder corrects 15 errors: three in each Golay vector and one in each
Hamming vector, sent as a full frame of 144 bits. -/
theorem exists_totalErrors_eq_fifteen :
    ∃ r : List Bool, r.length = 144 ∧ totalErrors (deinterleave r) = 15 := by
  let u : Payload := ⟨fun _ => 0, fun _ => 0, 0⟩
  let c : CodeVectors :=
    { golay := fun j => (encodeVectors u).golay j ^^^ 7#23
      hamming := fun j => (encodeVectors u).hamming j ^^^ 1#15
      rest := 0 }
  have h3 : weight (equivBitVec.symm (7#23)) = 3 := by decide
  have h1 : weight (equivBitVec.symm (1#15)) = 1 := by decide
  obtain ⟨hg, hh⟩ := errors_of_weight_le (u := u) (c := c) (by simp [c, xor_xor_cancel_comm, h3])
  refine ⟨interleave c, by simp [interleave, FrameVectors.toList, length_channelOrder], ?_⟩
  rw [deinterleave_interleave]
  simp only [totalErrors, hg _ (by simp [c, xor_xor_cancel_comm, h3]),
    hh _ (by simp [c, xor_xor_cancel_comm, h1]), c, xor_xor_cancel_comm, h3, h1]
  decide

/-! ### The estimate of the error rate and muting -/

/-- The estimate of the error rate stays between `0` and `0.1095`. -/
private theorem nextErrorRate_lt {r : ℝ} (h0 : 0 ≤ r) (h : r < 0.1095) {εT : ℕ} (hT : εT ≤ 15) :
    0 ≤ nextErrorRate r εT ∧ nextErrorRate r εT < 0.1095 := by
  have : (εT : ℝ) ≤ 15 := by exact_mod_cast hT
  have : (0 : ℝ) ≤ εT := Nat.cast_nonneg _
  unfold nextErrorRate
  constructor <;> linarith

namespace DecoderState

variable {P : Type*} (decode : P → List Bool → P)

@[simp] theorem errorRate_next (s : DecoderState P) (r : List Bool) :
    (s.next decode r).errorRate = nextErrorRate s.errorRate (totalErrors (deinterleave r)) :=
  rfl

@[simp] theorem run_nil (s : DecoderState P) : s.run decode [] = s :=
  rfl

@[simp] theorem run_cons (s : DecoderState P) (r : List Bool) (rs : List (List Bool)) :
    s.run decode (r :: rs) = (s.next decode r).run decode rs :=
  rfl

theorem run_append (s : DecoderState P) (rs rs' : List (List Bool)) :
    s.run decode (rs ++ rs') = (s.run decode rs).run decode rs' :=
  List.foldl_append

end DecoderState

open DecoderState

variable {P : Type*} (decode : P → List Bool → P)

/-- The first six bits of `b 0` are the first six places of the order of the 88 bits. -/
private theorem idxOf_bitOrder_zero {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {j : ℕ} (hj : j < 6) :
    (bitOrder L).idxOf (0, j + 2) = 5 - j := by
  rw [bitOrder, ite_eq_left ⟨h9, h56⟩]
  simp only [List.append_assoc]
  rw [List.idxOf_append_of_mem (by interval_cases j <;> decide)]
  interval_cases j <;> decide

/-- For any accepted received frame, the six most significant bits of the decoded pitch code are
those of the decoded `u 0`. -/
theorem decodeFrame_zero_div_four {r : List Bool} {d : ℕ → ℕ} (hd : decodeFrame r = some d) :
    d 0 / 4 = ((decodeVectors (deinterleave r)).golay 0).toNat / 64 := by
  rw [decodeFrame, Option.map_eq_some_iff] at hd
  obtain ⟨L, hrc, rfl⟩ := hd
  obtain ⟨h9, h56⟩ := receivedCount_mem_Icc hrc
  have h8 : valueBits L 0 = 8 := by
    rw [valueBits, ite_eq_left ⟨h9, h56⟩]
    rfl
  refine Nat.eq_of_testBit_eq fun j => ?_
  change (_ / 2 ^ 2).testBit j = (_ / 2 ^ 6).testBit j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  rcases lt_or_ge j 6 with hj | hj
  · have hm : (0, 6 + j) ∈ payloadOrder := FrameVectors.mem_bitList.2 (by omega)
    have h := FrameVectors.getD_toList (c := decodeVectors (deinterleave r)) hm
    rw [idxOf_payloadOrder_zero hj] at h
    rw [unpackBits, testBit_unpackValue (by omega), idxOf_bitOrder_zero h9 h56 hj, h]
    simp [FrameVectors.bit, BitVec.getLsbD, add_comm]
  · have hlt := unpackBits_lt L ((decodeVectors (deinterleave r)).toList payloadOrder) 0
    rw [h8] at hlt
    rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    · exact (BitVec.isLt _).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    · exact hlt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

private theorem decodeFrame_zero_le {r : List Bool} {d : ℕ → ℕ} (hd : decodeFrame r = some d) :
    d 0 ≤ 207 := by
  have hdiv := decodeFrame_zero_div_four hd
  rw [decodeFrame, Option.map_eq_some_iff] at hd
  obtain ⟨L, hrc, _⟩ := hd
  rw [receivedCount] at hrc
  dsimp only at hrc
  split_ifs at hrc with hmsb
  omega

/-- If the estimate is at most `0.0875`, the decoder uses all the frames `rs`. Each of them has a
valid pitch code, at most one error in the first vector and at most 11 errors in all. -/
theorem params_run_of_le_eleven (s : DecoderState P) (hs : s.errorRate ≤ 0.0875)
    {rs : List (List Bool)} (h : ∀ r ∈ rs, (receivedCount r).isSome ∧
      golayErrors (deinterleave r) 0 ≤ 1 ∧ totalErrors (deinterleave r) ≤ 11) :
    (s.run decode rs).params = rs.foldl decode s.params := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨h0, h1, h2⟩ := h r (by simp)
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 h0
    have hd : decodeFrame r =
        some (unpackBits L ((decodeVectors (deinterleave r)).toList payloadOrder)) := by
      rw [decodeFrame, hL, Option.map_some]
    have hb0 := decodeFrame_zero_le hd
    have hx : (s.next decode r).errorRate ≤ 0.0875 := by
      have : (totalErrors (deinterleave r) : ℝ) ≤ 11 := by exact_mod_cast h2
      rw [errorRate_next, nextErrorRate]
      norm_num at hs ⊢
      linarith
    refine (ih _ hx fun r' h' => h r' (by simp [h'])).trans ?_
    rw [List.foldl_cons]
    congr 1
    refine ite_eq_right ?_
    rw [hd, Option.map_some]
    rintro ((h' | ⟨h', -⟩) | h')
    · omega
    · omega
    · exact absurd h' (not_lt.2 hx)

/-- **The estimate stays below `0.1095`** if it starts between `0` and `0.1095`. -/
theorem errorRate_run_lt (s : DecoderState P) (h0 : 0 ≤ s.errorRate) (h : s.errorRate < 0.1095)
    (rs : List (List Bool)) :
    0 ≤ (s.run decode rs).errorRate ∧ (s.run decode rs).errorRate < 0.1095 := by
  induction rs generalizing s with
  | nil => exact ⟨h0, h⟩
  | cons r rs ih =>
    obtain ⟨h0', h'⟩ := nextErrorRate_lt h0 h (totalErrors_le (deinterleave r))
    exact ih _ h0' h'

/-- The estimate after a list of frames is a recursion on the numbers of corrected errors. -/
private theorem errorRate_run (s : DecoderState P) (rs : List (List Bool)) :
    (s.run decode rs).errorRate = rs.foldl
      (fun x r => 0.95 * x + 0.000365 * (totalErrors (deinterleave r) : ℝ)) s.errorRate := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

/-- After `n` frames the estimate is at most `0.1095 + 0.95 ^ n (ε_R - 0.1095)`. -/
private theorem errorRate_run_le (s : DecoderState P) (rs : List (List Bool)) :
    (s.run decode rs).errorRate ≤ 0.1095 + 0.95 ^ rs.length * (s.errorRate - 0.1095) := by
  rw [errorRate_run]
  refine foldl_affine_le (by norm_num) rs (fun r _ => ?_) _
  have : (totalErrors (deinterleave r) : ℝ) ≤ 15 := by exact_mod_cast totalErrors_le _
  linarith

/-- **No muting in the first 31 frames.** From the estimate `0`, the decoder does not mute in any of
the first 31 frames, whatever it receives. -/
theorem not_isMuted_run_of_length_le (s : DecoderState P) (h0 : s.errorRate = 0)
    (rs : List (List Bool)) (hlen : rs.length ≤ 31) : ¬ IsMuted (s.run decode rs).errorRate := by
  have h := errorRate_run_le decode s rs
  have hp : (0.95 : ℝ) ^ 31 ≤ 0.95 ^ rs.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  rw [h0] at h
  unfold IsMuted
  norm_num at hp ⊢
  nlinarith

/-- After `n` frames with 15 corrected errors each, the estimate is `0.1095 + 0.95 ^ n (ε_R -
0.1095)`. -/
private theorem errorRate_run_replicate (s : DecoderState P) {r : List Bool}
    (hr : totalErrors (deinterleave r) = 15) (n : ℕ) :
    (s.run decode (List.replicate n r)).errorRate = 0.1095 + 0.95 ^ n * (s.errorRate - 0.1095) := by
  rw [errorRate_run, foldl_affine_eq (L := 0.1095) _ (fun r' h => ?_), List.length_replicate]
  rw [List.eq_of_mem_replicate h, hr]
  norm_num

/-- **The bound of 31 frames is sharp.** From any estimate of at least `0`, a frame with 15
corrected errors, received 32 times, makes the decoder mute. Such a frame exists by
`exists_totalErrors_eq_fifteen`. -/
theorem isMuted_run_replicate (s : DecoderState P) (h0 : 0 ≤ s.errorRate) {r : List Bool}
    (hr : totalErrors (deinterleave r) = 15) :
    IsMuted (s.run decode (List.replicate 32 r)).errorRate := by
  rw [IsMuted, errorRate_run_replicate decode s hr]
  have hp : (0 : ℝ) ≤ 0.95 ^ 32 := by positivity
  norm_num at hp ⊢
  nlinarith

/-- After frames without corrected errors, the estimate falls by the factor `0.95` each frame. -/
private theorem errorRate_run_of_clean (s : DecoderState P) (rs : List (List Bool))
    (hrs : ∀ r ∈ rs, totalErrors (deinterleave r) = 0) :
    (s.run decode rs).errorRate = 0.95 ^ rs.length * s.errorRate := by
  rw [errorRate_run, foldl_affine_eq (L := 0) _ fun r h => by simp [hrs r h]]
  ring

/-- **Five clean frames end the muting.** From an estimate of at most `0.1095`, which every estimate
that the decoder reaches is by `errorRate_run_lt`, five or more frames in which the decoder corrects
no errors bring the estimate to at most `0.0875`, so the decoder does not mute. Frames received
without errors are such frames by `totalErrors_deinterleave_interleave`. -/
theorem not_isMuted_run_of_clean (s : DecoderState P) (h : s.errorRate ≤ 0.1095)
    (rs : List (List Bool)) (hlen : 5 ≤ rs.length)
    (hrs : ∀ r ∈ rs, totalErrors (deinterleave r) = 0) :
    ¬ IsMuted (s.run decode rs).errorRate := by
  rw [IsMuted, errorRate_run_of_clean decode s rs hrs]
  have hp : (0.95 : ℝ) ^ rs.length ≤ 0.95 ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  have hp0 : (0 : ℝ) ≤ 0.95 ^ rs.length := by positivity
  norm_num at hp ⊢
  rcases le_or_gt 0 s.errorRate with h0 | h0 <;> nlinarith

/-! ### Frame repeats -/

/-- **A burst of three symbols causes no frame repeat.** For any valid encoded frame
`encodeFrame L b = some f`, if all wrong bits among the 144 places are in three consecutive symbols,
the decoded pitch code is valid and `ε 0 ≤ 1`, whatever the estimate `ρ` of the error rate. The two
low bits of the pitch code are in the unprotected vector `u 7`, but changing them cannot make a
valid code invalid. -/
theorem not_isRepeat_of_burst {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ f.getD p false → s ≤ p / 2 ∧ p / 2 < s + 3)
    (ρ : ℝ) :
    ¬ IsRepeat ((decodeFrame r).map (· 0)) (golayErrors (deinterleave r) 0)
      (totalErrors (deinterleave r)) ρ := by
  have hrc : receivedCount r = some L := receivedCount_of_burst hf hr
  have hd : decodeFrame r =
      some (unpackBits L ((decodeVectors (deinterleave r)).toList payloadOrder)) := by
    rw [decodeFrame, hrc, Option.map_some]
  have hb0 := decodeFrame_zero_le hd
  obtain ⟨_, _, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  rw [hd, Option.map_some]
  rintro (h | ⟨h, -⟩)
  · omega
  · have := (errors_le_one_of_burst _ r s hr).1 0
    omega

/-- After a burst of three symbols, unless it mutes, the decoder takes the model parameters of the
received frame. -/
theorem params_next_of_burst (s : DecoderState P) {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) {r : List Bool} {t : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ f.getD p false → t ≤ p / 2 ∧ p / 2 < t + 3)
    (hm : ¬ IsMuted (s.next decode r).errorRate) :
    (s.next decode r).params = decode s.params r := by
  rw [errorRate_next] at hm
  have hn := not_or.2 ⟨not_isRepeat_of_burst hf hr
    (nextErrorRate s.errorRate (totalErrors (deinterleave r))), hm⟩
  simp [next, hn]

end Cslib.IMBE
