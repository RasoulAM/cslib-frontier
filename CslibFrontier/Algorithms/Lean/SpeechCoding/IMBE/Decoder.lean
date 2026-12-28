/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Coder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.FrameRepeat
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Prediction

/-!
# The decoder of the full-rate vocoder of Project 25, from bits to amplitudes

This file joins the parts of the decoder of the spectral amplitudes. A received frame has 144 bits.
The decoder corrects its errors, tests whether the frame is repeated or muted, looks up the codes
and adds the prediction from the previous frame. The prediction uses the last amplitudes that the
decoder kept, so a wrong frame has an effect on the frames after it.

The standard does not say what the decoder does in the worst case. Here the logarithms of the
amplitudes are shown to be bounded for all received bits. Two decoders that received different
frames converge as soon as they receive the same frames with few errors, also if each of these has a
burst of errors.

## Main definitions

* `Cslib.IMBE.receivedCode`: the codes of the amplitudes in a received frame.
* `Cslib.IMBE.AmplitudeState`: what the decoder keeps for the prediction, with the start
  `AmplitudeState.init` and the step `AmplitudeState.next`.

## Main results

* `Cslib.IMBE.abs_logs_run_le`: the decoder is bounded for all received bits.
* `Cslib.IMBE.abs_logs_run_sub_le`: two decoders converge, whatever they received before.
* `Cslib.IMBE.abs_logs_run_sub_le_of_burst`: this holds if each of the new frames is a sent frame
  with a burst of errors in three consecutive symbols, or without errors.

## Implementation notes

* `DecoderState.run` has the rules of Sections 7.6 to 7.8 for the estimate of the error rate, the
  repeated frames and the muting. A repeated frame does not change `AmplitudeState`. Section 7.8
  recommends that the decoder repeat the parameters when it mutes too, so a muted frame does not
  change it either. The bounds and the convergence would hold with the other choice too.
* `AmplitudeState` has the logarithms before the enhancement of the amplitudes in Section 8, because
  the prediction uses these.
* `AmplitudeState.next` is the step of `logAmplitudes`, equation (77), with the residuals of a
  received frame. `logAmplitudes` has the frames as a sequence and all of them are decoded. Here
  they are a list, so that some can be repeated.
* The bounds are not sharp. They add up the largest values of the quantizers, which no single frame
  has.

## References

* [Telecommunications Industry Association, *Project 25 Vocoder Description*][TIA102BABA], Section
  6.4, pp. 32-35; Sections 7.6 to 7.8, pp. 45-47.
-/

@[expose] public section

namespace Cslib.IMBE

open Finset Cslib.DiscreteTime

/-- The codes of the spectral amplitudes in a received frame, from the decoded values `b 2` to
`b (L + 1)`, where `L` is the received number of harmonics, or `none` if the decoded pitch code
lies in the reserved range `208..255`. -/
def receivedCode (r : List Bool) : Option (Σ L, Code L) :=
  (receivedCount r).map fun L =>
    let b := unpackBits L ((decodeVectors (deinterleave r)).toList payloadOrder)
    ⟨L,
      { first := ⟨b 2, (unpackBits_lt L _ 2).trans_le (by unfold valueBits; split_ifs <;> simp)⟩
        gain m := b (m + 2)
        higher i k := b (8 + (∑ n with n < i, (blockLength L n - 1) + (k - 1))) }⟩

/-- What the decoder keeps of the previous frame for the prediction. -/
structure AmplitudeState where
  /-- The number of harmonics. -/
  harmonics : ℕ
  /-- The binary logarithms of the spectral amplitudes. -/
  logs : ℕ → ℝ

namespace AmplitudeState

/-- The state at the start, Section 6.4.2: 30 harmonics with the amplitude one. -/
def init : AmplitudeState := ⟨30, fun _ => 0⟩

/-- The state after the frame `r`, if it has a valid pitch code and is not repeated, equation (77);
otherwise `s` is kept unchanged. -/
noncomputable def next (s : AmplitudeState) (r : List Bool) : AmplitudeState :=
  match receivedCode r with
  | none => s
  | some ⟨L, c⟩ =>
    { harmonics := L
      logs := extendByZero (decode c) + predict s.harmonics L s.logs }

end AmplitudeState

/-! ### The bound on the residuals -/

/-- The largest absolute value of the uniform quantizer. -/
private def maxValue (B : ℕ) (Δ : ℚ) : ℚ := if B = 0 then 0 else Δ * (2 ^ (B - 1) - 1 / 2)

private theorem abs_dequantize_le {B b : ℕ} {Δ : ℚ} (hΔ : 0 ≤ Δ) (hb : b < 2 ^ B) :
    |dequantize B Δ b| ≤ maxValue B Δ := by
  unfold dequantize maxValue
  split_ifs with h
  · simp
  · have hΔ' : (0 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    have h2 : (2 : ℝ) ^ B = 2 * 2 ^ (B - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h)]
    have hb' : (b : ℝ) + 1 ≤ 2 ^ B := by exact_mod_cast hb
    push_cast
    rw [abs_mul, abs_of_nonneg hΔ']
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hΔ' <;>
      linarith [b.cast_nonneg (α := ℝ)]

private theorem sum_maxValue_le {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) (i : Fin 6) :
    8.695827 + 2 * ∑ m with m ≠ 0, maxValue (gainBit L m) (gainStep L m) +
      2 * ∑ k ∈ higherIndices L i, maxValue (higherBit L i k) (higherStep L i k) ≤ 22.15 := by
  have : ∀ L ∈ List.range' 9 48, ∀ i,
      8.695827 + 2 * ∑ m with m ≠ 0, maxValue (gainBit L m) (gainStep L m) +
        2 * ∑ k ∈ higherIndices L i, maxValue (higherBit L i k) (higherStep L i k) ≤ 22.15 := by
    decide +kernel
  exact this L (List.mem_range'_1.2 ⟨h9, by omega⟩) i

private theorem abs_gainLevel_le (b : Fin 64) : |gainLevel b| ≤ 8.695827 := by
  have h : ∀ b : Fin 64, |gainLevels.getD b 0| ≤ 8.695827 := by decide +kernel
  have h' : ((|gainLevels.getD b 0| : ℚ) : ℝ) ≤ (8.695827 : ℚ) := Rat.cast_le.2 (h b)
  rw [Rat.cast_abs] at h'
  norm_num at h' ⊢
  exact h'

/-- The decoded residuals of a frame with 9 to 56 harmonics are at most 22.15 in absolute value, if
the codes have their numbers of bits. -/
private theorem abs_decode_le {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) (c : Code L)
    (hg : ∀ m ≠ 0, c.gain m < 2 ^ gainBit L m)
    (hh : ∀ i, ∀ k ∈ higherIndices L i, c.higher i k < 2 ^ higherBit L i k) (l : Fin L) :
    |decode c l| ≤ 22.15 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv L).surjective l
  have h1 : |idct c.gainValue i| ≤
      8.695827 + 2 * ∑ m with m ≠ 0, (maxValue (gainBit L m) (gainStep L m) : ℝ) := by
    refine (abs_idct_le_add _ _).trans (add_le_add ?_ ?_)
    · exact abs_gainLevel_le c.first
    · have hf : (univ.filter fun m : Fin 6 => (m : ℕ) ≠ 0) = univ.filter (· ≠ 0) := by decide
      rw [hf]
      gcongr with m hm
      have hm : m ≠ 0 := (mem_filter.1 hm).2
      rw [Code.gainValue, ite_eq_right hm]
      exact abs_dequantize_le (gainStep_nonneg L m) (hg m hm)
  have h2 : |decode c (blockEquiv L ⟨i, j⟩)| ≤ |idct c.gainValue i| +
      2 * ∑ k ∈ higherIndices L i, (maxValue (higherBit L i k) (higherStep L i k) : ℝ) := by
    rw [decode, reconstruct_blockEquiv]
    refine (abs_idct_le_add _ _).trans ?_
    change |idct c.gainValue i| + 2 * ∑ k ∈ higherIndices L i, _ ≤ _
    gcongr with k hk
    rw [ite_eq_right (mem_filter.1 hk).2]
    exact abs_dequantize_le (higherStep_nonneg L i k) (hh i k hk)
  have h3 : ((8.695827 + 2 * ∑ m with m ≠ 0, maxValue (gainBit L m) (gainStep L m) +
      2 * ∑ k ∈ higherIndices L i, maxValue (higherBit L i k) (higherStep L i k) : ℚ) : ℝ) ≤
        (22.15 : ℚ) := by exact_mod_cast sum_maxValue_le h9 h56 i
  push_cast at h3
  norm_num at h1 h2 h3 ⊢
  linarith

/-! ### The received codes -/

private theorem valueBits_gain {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {m : Fin 6} (hm : m ≠ 0) :
    valueBits L (m + 2) = gainBit L m := by
  have : ∀ L ∈ List.range' 9 48, ∀ m : Fin 6, m ≠ 0 → valueBits L (m + 2) = gainBit L m := by
    decide +kernel
  exact this L (List.mem_range'_1.2 ⟨h9, by omega⟩) m hm

private theorem valueBits_higher {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {i : Fin 6}
    {k : Fin (blockLength L i)} (hk : k ∈ higherIndices L i) :
    valueBits L (8 + (∑ n with n < i, (blockLength L n - 1) + (k - 1))) = higherBit L i k := by
  have : ∀ L ∈ List.range' 9 48, ∀ i, ∀ k ∈ higherIndices L i,
      valueBits L (8 + (∑ n with n < i, (blockLength L n - 1) + (k - 1))) = higherBit L i k := by
    decide +kernel
  exact this L (List.mem_range'_1.2 ⟨h9, by omega⟩) i k hk

/-- The residuals of a received frame with a valid pitch code are at most 22.15 in absolute value,
whatever its other bits are. -/
private theorem abs_decode_receivedCode_le {r : List Bool} {L : ℕ} {c : Code L}
    (hrc : receivedCount r = some L) (hc : receivedCode r = some ⟨L, c⟩) (l : Fin L) :
    |decode c l| ≤ 22.15 := by
  obtain ⟨h9, h56⟩ := receivedCount_mem_Icc hrc
  simp only [receivedCode, hrc, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff,
    heq_eq_eq, true_and] at hc
  subst hc
  exact abs_decode_le h9 h56 _ (fun _ hm => valueBits_gain h9 h56 hm ▸ unpackBits_lt _ _ _)
    (fun _ _ hk => valueBits_higher h9 h56 hk ▸ unpackBits_lt _ _ _) l

/-! ### The decoder -/

namespace AmplitudeState

/-- What holds for every state that the decoder reaches. -/
private def Bounded (s : AmplitudeState) : Prop :=
  s.harmonics ∈ Set.Icc 9 56 ∧ SpreadLE s.harmonics s.logs 148

private theorem spreadLE_predict {s : AmplitudeState} (hs : s.Bounded) {L : ℕ} (hL : 1 ≤ L) :
    SpreadLE L (predict s.harmonics L s.logs) 103.6 := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := hs.2.predict_mul (by have := hs.1.1; omega) hL
  exact ⟨a, b, ha, hb, hw.trans (by linarith [predictionCoeff_le L]), h⟩

private theorem Bounded.next {s : AmplitudeState} (hs : s.Bounded) (r : List Bool) :
    (s.next r).Bounded := by
  rcases hrc : receivedCount r with _ | L
  · simp [AmplitudeState.next, receivedCode, hrc, hs]
  · obtain ⟨c, hc⟩ : ∃ c, receivedCode r = some ⟨L, c⟩ := by simp [receivedCode, hrc]
    have hL := receivedCount_mem_Icc hrc
    have h1 : SpreadLE L (extendByZero (decode c)) (2 * 22.15) :=
      .of_abs_le (by norm_num) fun l _ => by
        unfold extendByZero
        split_ifs
        · exact abs_decode_receivedCode_le hrc hc _
        · norm_num
    obtain ⟨a, b, ha, hb, hw, h⟩ := h1.add (spreadLE_predict hs (by have := hL.1; omega))
    exact ⟨by simpa [AmplitudeState.next, hc] using hL, a, b, ha, hb, hw.trans (by norm_num),
      by simpa [AmplitudeState.next, hc] using h⟩

private theorem bounded_init : init.Bounded :=
  ⟨by simp [init], 0, 0, le_rfl, le_rfl, by norm_num, by simp [init]⟩

private theorem Bounded.run {s : DecoderState AmplitudeState} (hs : s.params.Bounded)
    (rs : List (List Bool)) : (s.run AmplitudeState.next rs).params.Bounded := by
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    refine ih ?_
    simp only [DecoderState.next]
    split_ifs
    · exact hs
    · exact hs.next r

/-- From two states with equal numbers of harmonics, the difference of the logarithms shrinks by the
factor 0.7 in every frame that both decoders use. -/
private theorem spreadLE_foldl_next {rs : List (List Bool)}
    (h : ∀ r ∈ rs, (receivedCount r).isSome)
    {s s' : AmplitudeState} {w : ℝ} (hw : 0 ≤ w) (h1 : 1 ≤ s.harmonics)
    (he : s.harmonics = s'.harmonics) (hd : SpreadLE s.harmonics (s.logs - s'.logs) w) :
    let p := rs.foldl AmplitudeState.next s
    let p' := rs.foldl AmplitudeState.next s'
    p.harmonics = p'.harmonics ∧
      SpreadLE p.harmonics (p.logs - p'.logs) (w * 0.7 ^ rs.length) := by
  induction rs generalizing s s' w with
  | nil => exact ⟨he, by simpa using hd⟩
  | cons r rs ih =>
    obtain ⟨L, hrc⟩ := Option.isSome_iff_exists.1 (h r (by simp))
    have hL : 1 ≤ L := by have := (receivedCount_mem_Icc hrc).1; omega
    rw [List.length_cons, pow_succ', ← mul_assoc, mul_comm w]
    refine ih (fun r' h' => h r' (by simp [h'])) (by positivity)
      (by simp [AmplitudeState.next, receivedCode, hrc, hL])
      (by simp [AmplitudeState.next, receivedCode, hrc]) ?_
    obtain ⟨a, b, ha, hb, hab, hm⟩ := hd.predict_mul h1 hL
    refine ⟨a, b, ha, hb, hab.trans (mul_le_mul_of_nonneg_right (predictionCoeff_le _) hw),
      fun l hl => ?_⟩
    have := hm l (by simpa [AmplitudeState.next, receivedCode, hrc] using hl)
    rw [← predict_sub] at this
    simpa [AmplitudeState.next, receivedCode, hrc, he] using this

end AmplitudeState

open AmplitudeState

/-- **The decoder is bounded for all received bits.** From the start and after any frames, also
wrong ones, the state has 9 to 56 harmonics, and the binary logarithms of the amplitudes are at most
148 in absolute value. The estimate of the error rate at the start is arbitrary. -/
theorem abs_logs_run_le {s : DecoderState AmplitudeState} (hs : s.params = init)
    (rs : List (List Bool)) :
    let p := (s.run AmplitudeState.next rs).params
    p.harmonics ∈ Set.Icc 9 56 ∧ ∀ l ∈ Icc 1 p.harmonics, |p.logs l| ≤ 148 := by
  have h := Bounded.run (hs ▸ bounded_init) rs
  exact ⟨h.1, fun l hl => h.2.abs_le hl⟩

/-- **Two decoders converge, whatever they received before.** Two decoders receive any frames `qs`
and `qs'` from the start, and after them neither has an estimate of the error rate above 0.0875.
Then both receive the same frames, each with a valid pitch code, at most one error in the first
vector and at most 11 errors in all. After the first of them the numbers of harmonics are equal, and
after `n` more frames the binary logarithms of the amplitudes differ by at most
`207.2 * 0.7 ^ n`. -/
theorem abs_logs_run_sub_le {s s' : DecoderState AmplitudeState} (hs : s.params = init)
    (hs' : s'.params = init) (qs qs' : List (List Bool))
    (hq : (s.run AmplitudeState.next qs).errorRate ≤ 0.0875)
    (hq' : (s'.run AmplitudeState.next qs').errorRate ≤ 0.0875) (r : List Bool)
    (rs : List (List Bool)) (h : ∀ r' ∈ r :: rs, (receivedCount r').isSome ∧
      golayErrors (deinterleave r') 0 ≤ 1 ∧ totalErrors (deinterleave r') ≤ 11) :
    let p := (s.run AmplitudeState.next (qs ++ r :: rs)).params
    let p' := (s'.run AmplitudeState.next (qs' ++ r :: rs)).params
    p.harmonics = p'.harmonics ∧
      ∀ l ∈ Icc 1 p.harmonics, |p.logs l - p'.logs l| ≤ 207.2 * 0.7 ^ rs.length := by
  obtain ⟨L, hrc⟩ := Option.isSome_iff_exists.1 (h r (by simp)).1
  have hL : 1 ≤ L := by have := (receivedCount_mem_Icc hrc).1; omega
  have hd := (spreadLE_predict (Bounded.run (hs ▸ bounded_init) qs) hL).sub
    (spreadLE_predict (Bounded.run (hs' ▸ bounded_init) qs') hL)
  simp only [DecoderState.run_append, params_run_of_le_eleven _ _ hq h,
    params_run_of_le_eleven _ _ hq' h, List.foldl_cons]
  have := spreadLE_foldl_next (rs := rs) (fun r' h' => (h r' (by simp [h'])).1) (w := 207.2)
    (by norm_num)
    (s := (s.run AmplitudeState.next qs).params.next r)
    (s' := (s'.run AmplitudeState.next qs').params.next r)
    (by simp [AmplitudeState.next, receivedCode, hrc, hL])
    (by simp [AmplitudeState.next, receivedCode, hrc])
    (by
      norm_num at hd ⊢
      simpa [AmplitudeState.next, receivedCode, hrc] using hd)
  exact ⟨this.1, fun l hl => this.2.abs_le hl⟩

/-- **The decoders converge although each new frame has a burst of errors.** After any frames, two
decoders whose estimates of the error rate are at most 0.0875 receive the same frames. Each is a
sent frame with a valid pitch code whose wrong bits, if there are any, are in three consecutive
symbols. The bound is that of `abs_logs_run_sub_le`. -/
theorem abs_logs_run_sub_le_of_burst {s s' : DecoderState AmplitudeState} (hs : s.params = init)
    (hs' : s'.params = init) (qs qs' : List (List Bool))
    (hq : (s.run AmplitudeState.next qs).errorRate ≤ 0.0875)
    (hq' : (s'.run AmplitudeState.next qs').errorRate ≤ 0.0875) (r : List Bool)
    (rs : List (List Bool)) (h : ∀ r' ∈ r :: rs, ∃ (L : ℕ) (b : ℕ → ℕ) (f : List Bool) (t : ℕ),
      encodeFrame L b = some f ∧
      ∀ p < 144, r'.getD p false ≠ f.getD p false → t ≤ p / 2 ∧ p / 2 < t + 3) :
    let p := (s.run AmplitudeState.next (qs ++ r :: rs)).params
    let p' := (s'.run AmplitudeState.next (qs' ++ r :: rs)).params
    p.harmonics = p'.harmonics ∧
      ∀ l ∈ Icc 1 p.harmonics, |p.logs l - p'.logs l| ≤ 207.2 * 0.7 ^ rs.length := by
  refine abs_logs_run_sub_le hs hs' qs qs' hq hq' r rs fun r' h' => ?_
  obtain ⟨L, b, f, t, hf, hr⟩ := h r' h'
  have hrc : receivedCount r' = some L := receivedCount_of_burst hf hr
  obtain ⟨_, _, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  obtain ⟨hg, hh⟩ := errors_le_one_of_burst _ r' t hr
  refine ⟨by simp [hrc], hg 0, ?_⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => hg j
  have h2 := sum_le_sum fun j (_ : j ∈ univ) => hh j
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
  unfold totalErrors
  omega

end Cslib.IMBE
