/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ToneFrame
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.Lean.SpeechCoding.ErrorRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Frame repeats and muting in the Project 25 half-rate vocoder

The decoder of the half-rate vocoder counts the errors that it finds in the two Golay words of a
frame, `ε 0` and `ε 1`. It does not use an invalid frame, but repeats the parameters of the previous
one. It mutes if its estimate of the error rate is above `0.096`, or at the fourth consecutive
invalid frame.

The standard gives these rules. It does not state the results of this file. A burst of errors in
three consecutive symbols can give a wrong first vector, `Cslib.HalfRate.exists_burst_three`, but
then the decoder finds four errors in the first word, which makes the frame invalid.

## Main definitions

* `Cslib.HalfRate.errors₀`, `Cslib.HalfRate.errors₁`: the numbers of errors `ε 0` and `ε 1`.
* `Cslib.HalfRate.nextErrorRate`: the estimate of the error rate, equations (55) and (56).
* `Cslib.HalfRate.IsInvalid`: the test for an invalid frame, Section 5.6.
* `Cslib.HalfRate.DecoderState.next`: the state of the decoder after a frame.
* `Cslib.HalfRate.DecoderState.IsMuted`: the test for muting, Section 5.7.

## Main results

* `Cslib.HalfRate.errors₀_le`, `Cslib.HalfRate.errors₁_le`: the decoder finds at most four errors in
  the first word and at most three in the second.
* `Cslib.HalfRate.four_le_errors₀_or_decode_of_burst`: if all the wrong bits are in three
  consecutive symbols, the decoder finds four errors in the first word, or it finds both protected
  vectors.
* `Cslib.HalfRate.not_isInvalid_of_burst`: if they are in two consecutive symbols, a voice frame is
  not invalid.
* `Cslib.HalfRate.isInvalid_iff_of_burst_tone`: a tone frame is then invalid exactly if its
  index is.
* `Cslib.HalfRate.DecoderState.params_next_of_burst`: after a burst of two symbols in a voice frame,
  the decoder takes the parameters of the received frame, unless it mutes.
* `Cslib.HalfRate.DecoderState.params_next_of_burst_three`: after a burst of three symbols, the
  decoder repeats the parameters of the previous frame if it does not find both protected vectors.
* `Cslib.HalfRate.DecoderState.errorRate_run_lt`: the estimate stays below `0.14896` if it starts
  below.
* `Cslib.HalfRate.DecoderState.four_le_invalidCount_of_isMuted`: if the estimate starts at zero,
  only four consecutive invalid frames mute the decoder in the first 20 frames.
* `Cslib.HalfRate.DecoderState.errorRate_run_le_of_le_four`: up to four errors in each frame do not
  bring the estimate above `0.096` if it starts at most there.
* `Cslib.HalfRate.DecoderState.params_run_of_le_four`: the decoder then uses all these frames, if
  they are valid.
* `Cslib.HalfRate.DecoderState.not_isMuted_run_of_clean`: nine valid frames without errors end the
  muting, from an estimate of at most `0.14896`.

## Implementation notes

* The model parameters are of any type `P`, and the function `decode` gives those of a frame from
  those of the previous frame. The repeat replaces all of them by those of the previous frame,
  equations (59) to (64). Muting does the same. The noise that replaces the speech is not modelled.
* The estimate is updated after each frame, also after an invalid one.
* Section 5.7 speaks of consecutive voice frames. The count here is over all received frames.
* A tone frame with an invalid index is an erasure frame, Section 7.3. Any other tone frame is not
  one, whatever its value `b 0`: see the module on tone frames for the two tests of Section 7.
* The standard gives no model parameters for a tone frame. If a valid tone frame is received, `next`
  takes what `decode` gives.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 4.1 (p. 5, Table 4), Sections
  5.5 to 5.7 (pp. 17-18) and Section 7 (pp. 19-21, Table 10).
-/

public section

namespace Cslib.HalfRate

open BitString Code Code.XorLinear
open IMBE (golayEncode nearestErrors_golayEncode_le)

/-- The number of errors that the decoder finds in `c 0`, the value `ε 0` of Section 5.5. -/
@[expose] def errors₀ (c : FrameVectors 24 23) : ℕ := nearestErrors extGolayEncode c.v0

/-- The number of errors that the decoder corrects in `c 1`, the value `ε 1` of Section 5.5. -/
@[expose] def errors₁ (c : FrameVectors 24 23) : ℕ :=
  nearestErrors golayEncode (c.v1 ^^^ modulation (nearestMessage extGolayEncode c.v0))

/-- The estimate of the error rate, equations (55) and (56). -/
@[expose] noncomputable def nextErrorRate (x : ℝ) (c : FrameVectors 24 23) : ℝ :=
  0.95 * x + 0.001064 * (errors₀ c + errors₁ c : ℕ)

/-- The decoded frame is an erasure frame, Table 4 and Section 7.3. A tone frame, whose first six
bits are ones, is one if its index is invalid, whatever its value `b 0`. -/
@[expose] def IsErasure (u : FrameVectors 12 12) : Prop :=
  ¬ IsTone u ∧ 120 ≤ unpack u 0 ∧ unpack u 0 ≤ 123 ∨ IsTone u ∧ ¬ IsToneIndex (toneIndex u)

/-- The test for an invalid frame of Section 5.6, with equations (57) and (58). -/
@[expose] def IsInvalid (c : FrameVectors 24 23) : Prop :=
  IsErasure (decodeVectors c) ∨ 4 ≤ errors₀ c ∨ 2 ≤ errors₀ c ∧ 6 ≤ errors₀ c + errors₁ c

/-! ### The number of errors -/

/-- A parity bit adds at most one to the number of errors that a decoder finds. -/
private theorem nearestErrors_extendParity_le {k n t : ℕ} {f : BitVec k → BitVec n}
    (h : ∀ w, nearestErrors f w ≤ t) (v : BitVec (n + 1)) :
    nearestErrors (fun m => extendParity (f m)) v ≤ t + 1 := by
  obtain ⟨w, b, rfl⟩ : ∃ (w : BitVec n) (b : BitVec 1), v = w ++ b :=
    ⟨v.extractLsb' 1 n, v.extractLsb' 0 1, by
      ext i hi
      rcases i with _ | i <;> simp⟩
  refine (nearestErrors_le _ _ (nearestMessage f w)).trans ?_
  rw [extendParity, BitVec.xor_append, weight_equivBitVec_symm_append]
  have h1 (x : BitVec 1) : weight (equivBitVec.symm x) ≤ 1 := by revert x; decide
  exact Nat.add_le_add (h w) (h1 _)

/-- The decoder finds at most four errors in `c 0`. -/
theorem errors₀_le (c : FrameVectors 24 23) : errors₀ c ≤ 4 :=
  nearestErrors_extendParity_le nearestErrors_golayEncode_le c.v0

/-- The decoder corrects at most three errors in `c 1`. -/
theorem errors₁_le (c : FrameVectors 24 23) : errors₁ c ≤ 3 :=
  nearestErrors_golayEncode_le _

/-- The decoder counts up to four errors in `c 0` exactly. -/
private theorem errors₀_eq {u : FrameVectors 12 12} {c : FrameVectors 24 23}
    (h : weight (equivBitVec.symm (c.v0 ^^^ (encodeVectors u).v0)) ≤ 4) :
    errors₀ c = weight (equivBitVec.symm (c.v0 ^^^ (encodeVectors u).v0)) := by
  rw [BitVec.xor_comm] at h ⊢
  have := nearestErrors_extGolayEncode u.v0 h
  rwa [encodeVectors, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this

/-- If the decoder finds `u 0`, it counts at most as many errors in `c 1` as there are. -/
private theorem errors₁_le_weight {u : FrameVectors 12 12} {c : FrameVectors 24 23}
    (h : (decodeVectors c).v0 = u.v0) :
    errors₁ c ≤ weight (equivBitVec.symm (c.v1 ^^^ (encodeVectors u).v1)) := by
  refine (nearestErrors_le _ _ u.v1).trans_eq ?_
  rw [show nearestMessage extGolayEncode c.v0 = u.v0 from h, encodeVectors, BitVec.xor_assoc,
    BitVec.xor_comm (modulation _)]

/-- Without errors, the decoder finds none. -/
theorem errors_deinterleave_interleave (u : FrameVectors 12 12) :
    errors₀ (deinterleave (interleave (encodeVectors u))) = 0 ∧
      errors₁ (deinterleave (interleave (encodeVectors u))) = 0 := by
  have hz {n : ℕ} : weight (equivBitVec.symm (0 : BitVec n)) = 0 := by simp [weight]
  have h0 : errors₀ (encodeVectors u) = 0 := by
    rw [errors₀_eq] <;> rw [BitVec.xor_self]
    exacts [hz, hz.trans_le (by decide)]
  have hu := (decodeVectors_of_weight_le (u := u) (c := encodeVectors u) (by
    rw [BitVec.xor_self]; exact hz.trans_le (by decide))).1
  rw [deinterleave_interleave]
  exact ⟨h0, Nat.le_zero.1 ((errors₁_le_weight hu).trans_eq (by rw [BitVec.xor_self]; exact hz))⟩

/-! ### Bursts of errors -/

/-- **A burst of three symbols is corrected or makes the frame invalid.** If all the wrong bits
among the 72 places are in three consecutive symbols, from the symbol `s`, the decoder finds four
errors in `c 0`, and then the frame is invalid, or it finds the vectors `u 0` and `u 1`. -/
theorem four_le_errors₀_or_decode_of_burst (u : FrameVectors 12 12) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 3) :
    4 ≤ errors₀ (deinterleave r) ∨
      (decodeVectors (deinterleave r)).v0 = u.v0 ∧ (decodeVectors (deinterleave r)).v1 = u.v1 := by
  obtain ⟨h0, h1⟩ := weight_xor_le_of_burst (.inr rfl) _ r s hr
  rw [errors₀_eq h0]
  refine (le_or_gt 4 _).imp_right fun h => ?_
  have := decodeVectors_of_weight_le (u := u) (c := deinterleave r) (Nat.le_of_lt_succ h)
  exact ⟨this.1, this.2 h1⟩

/-- After a burst of two symbols, the decoder finds at most two errors in each word. -/
theorem errors_le_two_of_burst (u : FrameVectors 12 12) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 2) :
    errors₀ (deinterleave r) ≤ 2 ∧ errors₁ (deinterleave r) ≤ 2 := by
  obtain ⟨h0, h1⟩ := weight_xor_le_of_burst (.inl rfl) _ r s hr
  exact ⟨(errors₀_eq (h0.trans (by decide))).trans_le h0,
    (errors₁_le_weight (decode_of_burst u r s hr).1).trans h1⟩

/-- After a burst of two symbols, a voice frame is still a voice frame. Its value `b 0` is below
120, Table 4. The three low bits have no protection, but changing them does not bring it to 120. -/
theorem decodeFrame_zero_lt_of_burst {b : ℕ → ℕ} (hb : b 0 < 120) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 72, r.getD p false ≠ (encodeFrame b).getD p false → s ≤ p / 2 ∧ p / 2 < s + 2) :
    decodeFrame r 0 < 120 := by
  have hlt : decodeFrame r 0 < 2 ^ 7 := BitVec.isLt _
  have hdiv : decodeFrame r 0 / 2 ^ 3 = b 0 / 2 ^ 3 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    rcases lt_or_ge j 4 with hj | hj
    · exact testBit_decodeFrame_of_burst hr (by interval_cases j <;> decide)
    · have h7 : 2 ^ 7 ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
      rw [Nat.testBit_lt_two_pow (hlt.trans_le h7), Nat.testBit_lt_two_pow (by omega)]
  omega

/-- **A burst of two symbols does not make a voice frame invalid.** -/
theorem not_isInvalid_of_burst {b : ℕ → ℕ} (hb : b 0 < 120) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 72, r.getD p false ≠ (encodeFrame b).getD p false → s ≤ p / 2 ∧ p / 2 < s + 2) :
    ¬ IsInvalid (deinterleave r) := by
  obtain ⟨h0, h1⟩ := errors_le_two_of_burst (pack b) r s hr
  have hlt := decodeFrame_zero_lt_of_burst hb hr
  rintro ((⟨-, h, -⟩ | ⟨h, -⟩) | h | h)
  · change 120 ≤ decodeFrame r 0 at h
    omega
  · have : 120 ≤ decodeFrame r 0 := h.le_unpack
    omega
  · omega
  · omega

/-- **After a burst of two symbols, a tone frame is invalid exactly if its index is.** -/
theorem isInvalid_iff_of_burst_tone (I : BitVec 8) (A : BitVec 7) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors (toneVectors I A))).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 2) :
    IsInvalid (deinterleave r) ↔ ¬ IsToneIndex I := by
  obtain ⟨h0, h1⟩ := errors_le_two_of_burst _ r s hr
  obtain ⟨ht, hi, -⟩ := tone_of_burst I A r s hr
  refine ⟨?_, fun h => .inl (.inr ⟨ht, hi.symm ▸ h⟩)⟩
  rintro ((⟨h, -⟩ | ⟨-, h⟩) | h | h)
  · exact absurd ht h
  · exact hi ▸ h
  · omega
  · omega

/-! ### The estimate of the error rate -/

/-- What the decoder keeps from one frame to the next: the model parameters, the estimate of the
error rate and the number of consecutive invalid frames. -/
@[ext]
structure DecoderState (P : Type*) where
  /-- The model parameters of the previous frame. -/
  params : P
  /-- The estimate of the error rate of the previous frame. -/
  errorRate : ℝ
  /-- The number of consecutive invalid frames up to the previous frame. -/
  invalidCount : ℕ

/-- The test for muting of Section 5.7, on the state after a frame. -/
@[expose] def DecoderState.IsMuted {P : Type*} (s : DecoderState P) : Prop :=
  0.096 < s.errorRate ∨ 4 ≤ s.invalidCount

namespace DecoderState

variable {P : Type*} (decode : P → List Bool → P)

open Classical in
/-- The state after the received frame `r`, where `decode p r` gives the model parameters of `r`
after a frame with the parameters `p`. If the frame is invalid or the estimate is above `0.096`, the
parameters of the previous frame are kept. -/
@[expose] noncomputable def next (s : DecoderState P) (r : List Bool) : DecoderState P :=
  let c := deinterleave r
  let x := nextErrorRate s.errorRate c
  let n := if IsInvalid c then s.invalidCount + 1 else 0
  { params := if IsInvalid c ∨ 0.096 < x then s.params else decode s.params r
    errorRate := x
    invalidCount := n }

/-- The state after the received frames `rs`, one after the other. -/
@[expose] noncomputable def run (s : DecoderState P) (rs : List (List Bool)) : DecoderState P :=
  rs.foldl (next decode) s

/-- After a burst of two symbols in a voice frame, unless it mutes, the decoder takes the parameters
of the received frame. -/
theorem params_next_of_burst (s : DecoderState P) {b : ℕ → ℕ} (hb : b 0 < 120) {r : List Bool}
    {t : ℕ} (hr : ∀ p < 72, r.getD p false ≠ (encodeFrame b).getD p false →
      t ≤ p / 2 ∧ p / 2 < t + 2) (hm : ¬ (s.next decode r).IsMuted) :
    (s.next decode r).params = decode s.params r :=
  ite_eq_right (not_or.2 ⟨not_isInvalid_of_burst hb hr, (not_or.1 hm).1⟩)

/-- After a burst of three symbols, if the decoder does not find both protected vectors, it repeats
the parameters of the previous frame. -/
theorem params_next_of_burst_three (s : DecoderState P) (u : FrameVectors 12 12) {r : List Bool}
    {t : ℕ} (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      t ≤ p / 2 ∧ p / 2 < t + 3)
    (h : ¬ ((decodeVectors (deinterleave r)).v0 = u.v0 ∧
      (decodeVectors (deinterleave r)).v1 = u.v1)) :
    (s.next decode r).params = s.params :=
  ite_eq_left (.inl (.inr (.inl ((four_le_errors₀_or_decode_of_burst u r t hr).resolve_right h))))

/-- The estimate after a list of frames is a recursion on the numbers of errors. -/
private theorem errorRate_run (s : DecoderState P) (rs : List (List Bool)) :
    (s.run decode rs).errorRate = rs.foldl (fun x r => 0.95 * x + 0.001064 *
      ((errors₀ (deinterleave r) + errors₁ (deinterleave r) : ℕ) : ℝ)) s.errorRate := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

/-- If the decoder finds at most `t` errors in each frame, the estimate is at most
`0.02128 t + 0.95 ^ n (x - 0.02128 t)` after `n` frames, from the estimate `x`. -/
theorem errorRate_run_le (s : DecoderState P) {t : ℕ} (rs : List (List Bool))
    (h : ∀ r ∈ rs, errors₀ (deinterleave r) + errors₁ (deinterleave r) ≤ t) :
    (s.run decode rs).errorRate ≤
      0.02128 * t + 0.95 ^ rs.length * (s.errorRate - 0.02128 * t) := by
  rw [errorRate_run]
  refine foldl_affine_le (by norm_num) rs (fun r hr => ?_) _
  have : ((errors₀ (deinterleave r) + errors₁ (deinterleave r) : ℕ) : ℝ) ≤ t :=
    Nat.cast_le.2 (h r hr)
  linarith

/-- **The estimate stays below `0.14896`** if it starts below. -/
theorem errorRate_run_lt (s : DecoderState P) (h : s.errorRate < 0.14896)
    (rs : List (List Bool)) : (s.run decode rs).errorRate < 0.14896 := by
  have := errorRate_run_le decode s (t := 7) rs fun r _ =>
    Nat.add_le_add (errors₀_le _) (errors₁_le _)
  have hp : (0 : ℝ) < 0.95 ^ rs.length := by positivity
  norm_num at this h ⊢
  nlinarith

/-- **In the first 20 frames, only four consecutive invalid frames mute the decoder.** The
estimate starts at zero. -/
theorem four_le_invalidCount_of_isMuted (s : DecoderState P) (h0 : s.errorRate = 0)
    (rs : List (List Bool)) (hlen : rs.length ≤ 20) (hm : (s.run decode rs).IsMuted) :
    4 ≤ (s.run decode rs).invalidCount := by
  refine hm.resolve_left (not_lt.2 ?_)
  have := errorRate_run_le decode s (t := 7) rs fun r _ =>
    Nat.add_le_add (errors₀_le _) (errors₁_le _)
  have hp : (0.95 : ℝ) ^ 20 ≤ 0.95 ^ rs.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  rw [h0] at this
  norm_num at this hp ⊢
  nlinarith

/-- **Up to four errors in each frame do not bring the estimate above `0.096`**, if it starts at
most there. -/
theorem errorRate_run_le_of_le_four (s : DecoderState P) (h0 : s.errorRate ≤ 0.096)
    (rs : List (List Bool))
    (h : ∀ r ∈ rs, errors₀ (deinterleave r) + errors₁ (deinterleave r) ≤ 4) :
    (s.run decode rs).errorRate ≤ 0.096 := by
  have := errorRate_run_le decode s rs h
  norm_num at this h0 ⊢
  have hp : (0 : ℝ) < (19 / 20) ^ rs.length := by positivity
  have hp1 : (19 / 20 : ℝ) ^ rs.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- If the estimate is at most `0.096` and the decoder finds at most four errors in each of the
valid frames `rs`, it takes the parameters of each of them. -/
theorem params_run_of_le_four (s : DecoderState P) (hs : s.errorRate ≤ 0.096)
    {rs : List (List Bool)} (h : ∀ r ∈ rs, ¬ IsInvalid (deinterleave r) ∧
      errors₀ (deinterleave r) + errors₁ (deinterleave r) ≤ 4) :
    (s.run decode rs).params = rs.foldl decode s.params := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have hx : (s.next decode r).errorRate ≤ 0.096 :=
      errorRate_run_le_of_le_four decode s hs [r] (by simpa using hr.2)
    refine (ih _ hx fun r' h' => h r' (by simp [h'])).trans ?_
    rw [List.foldl_cons]
    congr 1
    exact ite_eq_right (not_or.2 ⟨hr.1, not_lt.2 hx⟩)

/-- **Nine valid frames without errors end the muting**, from an estimate of at most `0.14896`. By
`errorRate_run_lt` the decoder reaches no larger one from zero. -/
theorem not_isMuted_run_of_clean (s : DecoderState P) (h : s.errorRate ≤ 0.14896)
    (rs : List (List Bool)) (hlen : 9 ≤ rs.length) (hrs : ∀ r ∈ rs, ¬ IsInvalid (deinterleave r) ∧
      errors₀ (deinterleave r) + errors₁ (deinterleave r) = 0) :
    ¬ (s.run decode rs).IsMuted := by
  rintro (hm | hm)
  · have := errorRate_run_le decode s (t := 0) rs fun r hr => (hrs r hr).2.le
    have hp : (0.95 : ℝ) ^ rs.length ≤ 0.95 ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    have hp0 : (0 : ℝ) < 0.95 ^ rs.length := by positivity
    norm_num at this hp hm h
    nlinarith
  · rcases List.eq_nil_or_concat rs with rfl | ⟨l, r, rfl⟩
    · simp at hlen
    · have hv := (hrs r (by simp)).1
      simp [run, next, hv] at hm

end DecoderState

end Cslib.HalfRate
