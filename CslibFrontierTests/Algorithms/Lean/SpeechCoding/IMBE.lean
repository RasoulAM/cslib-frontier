/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ToneConversion
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Decoder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.PitchRefinement

/-!
# Regression and boundary tests for Project 25 IMBE pitch, frame, and harmonic-fit modules

Covers:
* signed DFT bin assignment (`harmonic`) and Hermitian conjugate symmetry (`synthetic_neg`) at
  negative frequencies, non-positive fundamental frequencies `ω ≤ 0`, and hypothesis boundaries;
* pitch clamping to `0..207` (`encodePitch`), period-error bounds, and `decodeVoicing` bounds;
* fail-closed bit ordering outside `9 ≤ L ≤ 56`, rejection of reserved pitch codes `208..255` and
  uncoupled `(L, b 0)` pairs in `encodeFrame`, `receivedCount`, `decodeFrame`, `receivedCode`,
  `IsRepeat`, and `AmplitudeState.next`, plus sync-bit preservation and burst recovery.
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.SpeechCoding.IMBE

open Finset ComplexConjugate Real Cslib.IMBE

/-! ### Signed harmonic assignment and Hermitian conjugate symmetry -/

/-- Rectangular 221-sample analysis window supported on `[-110, 110]`. -/
def rectWin221 (n : ℤ) : ℝ :=
  if |n| ≤ 110 then 1 else 0

/-- Unit impulse analysis window at `n = 0`. -/
def impulseWin (n : ℤ) : ℝ :=
  if n = 0 then 1 else 0

private theorem shape_impulseWin (ω : ℝ) (l : ℕ) (m : ℤ) : shape impulseWin ω l m = 1 := by
  rw [shape, windowTransform, Cslib.DiscreteTime.dtft_eq_sum (s := {0}) fun n hn => by
    simp [impulseWin, notMem_singleton.1 hn]]
  norm_num [impulseWin]

/-- Non-positive frequencies return `none` in `harmonic` and `0` in `synthetic`. -/
theorem harmonic_and_synthetic_nonpos (m : ℤ) (a : ℕ → ℂ) :
    harmonic 0 m = none ∧ harmonic (-1) m = none ∧
    synthetic rectWin221 0 a m = 0 ∧ synthetic rectWin221 (-1) a m = 0 := by
  have h0 : harmonic 0 m = none := by simp [harmonic]
  have hn : harmonic (-1) m = none := by rw [harmonic, ite_eq_right (by norm_num)]
  exact ⟨h0, hn, by simp [synthetic, h0], by simp [synthetic, hn]⟩

/-- At standard pitch `ω₀ = 2π / 64` (4-bin spacing), bin `4` maps to `some 1`, every negative DFT
bin below `-2` maps to a strictly negative harmonic index, and `synthetic` satisfies Hermitian
conjugate symmetry `synthetic rectWin221 ω₀ a₁ (-4) = conj (synthetic rectWin221 ω₀ a₁ 4) ≠ 0`. -/
theorem pitch64_signed_bins_and_hermitian_symmetry :
    let ω₀ : ℝ := 2 * π / 64
    let a₁ : ℕ → ℂ := fun l => if l = 1 then 1 else 0
    harmonic ω₀ 4 = some 1 ∧
    harmonic ω₀ (-4) = some (-1) ∧
    (∀ m ∈ Finset.Icc (-128 : ℤ) (-3), ∃ k : ℤ, k < 0 ∧ harmonic ω₀ m = some k) ∧
    synthetic rectWin221 ω₀ a₁ 4 ≠ 0 ∧
    synthetic rectWin221 ω₀ a₁ (-4) = conj (synthetic rectWin221 ω₀ a₁ 4) := by
  intro ω₀ a₁
  have hπ : 0 < π := pi_pos
  have hω : 0 < ω₀ := by dsimp [ω₀]; positivity
  have hscale : 256 / (2 * π) * ω₀ = 4 := by dsimp [ω₀]; field_simp [hπ.ne']; ring
  have hmem4 : (4 : ℤ) ∈ bins ω₀ 1 2 := by
    rw [bins, mem_Ico]
    have h1 : bandEdge ω₀ 1 = 2 := by
      unfold bandEdge
      have : 256 / (2 * π) * ((1 : ℕ) - 1 / 2) * ω₀ = (256 / (2 * π) * ω₀) * (1 / 2) := by
        push_cast; ring
      rw [this, hscale]; norm_num
    have h2 : bandEdge ω₀ 2 = 6 := by
      unfold bandEdge
      have : 256 / (2 * π) * ((2 : ℕ) - 1 / 2) * ω₀ = (256 / (2 * π) * ω₀) * (3 / 2) := by
        push_cast; ring
      rw [this, hscale]; norm_num
    rw [h1, h2]; norm_num
  have hh4 : harmonic ω₀ 4 = some 1 := harmonic_eq_some_natCast_iff.2 hmem4
  have hhneg4 : harmonic ω₀ (-4) = some (-1) := by
    rw [harmonic, ite_eq_left hω, hscale]
    congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> norm_num
  have hneg_all : ∀ m ∈ Finset.Icc (-128 : ℤ) (-3), ∃ k : ℤ, k < 0 ∧ harmonic ω₀ m = some k := by
    intro m hm
    rw [mem_Icc] at hm
    have hm' : (m : ℝ) ≤ -3 := by exact_mod_cast hm.2
    refine ⟨⌊(m : ℝ) / 4 + 1 / 2⌋, Int.floor_lt.2 (by push_cast; linarith), ?_⟩
    rw [harmonic, ite_eq_left hω, hscale]
  have hsyn4 : synthetic rectWin221 ω₀ a₁ 4 ≠ 0 := by
    simp only [synthetic, hh4, a₁, ↓reduceIte, one_mul, shape]
    have hidx : ⌊64 * ((4 : ℤ) : ℝ) - 16384 / (2 * π) * (1 : ℕ) * ω₀ + 1 / 2⌋ = 0 := by
      have : 16384 / (2 * π) * (1 : ℕ) * ω₀ = 256 := by
        dsimp [ω₀]; push_cast; field_simp [hπ.ne']; ring
      rw [this]; norm_num
    rw [hidx]
    exact windowTransform_ne_zero
      (fun n => by dsimp [rectWin221]; split_ifs <;> norm_num)
      (fun h => by have h0 := congrFun h 0; norm_num [rectWin221] at h0)
      (fun n hn => by dsimp [rectWin221]; rw [ite_eq_right_iff]; exact fun h => absurd h hn.not_ge)
      (by norm_num)
  have hherm : synthetic rectWin221 ω₀ a₁ (-4) = conj (synthetic rectWin221 ω₀ a₁ 4) := by
    refine synthetic_neg (by simp [a₁]) fun _ k hk => ?_
    have : 256 / (2 * π) * ((k : ℝ) - 1 / 2) * ω₀ = 4 * (k : ℝ) - 2 := by
      have : 256 / (2 * π) * ((k : ℝ) - 1 / 2) * ω₀ =
          (256 / (2 * π) * ω₀) * ((k : ℝ) - 1 / 2) := by ring
      rw [this, hscale]; ring
    rw [this] at hk
    have hint : (4 : ℤ) = 4 * k - 2 := by exact_mod_cast hk
    omega
  exact ⟨hh4, hhneg4, hneg_all, hsyn4, hherm⟩

/-- Boundary witnesses: neither `conj (a 0) = a 0` nor the non-band-edge condition can be dropped
from `synthetic_neg`. -/
theorem synthetic_neg_hypothesis_boundaries :
    let ω₀ : ℝ := 2 * π / 64
    let aI : ℕ → ℂ := fun _ => Complex.I
    let a₁ : ℕ → ℂ := fun l => if l = 1 then 1 else 0
    synthetic impulseWin ω₀ aI (-0) ≠ conj (synthetic impulseWin ω₀ aI 0) ∧
    synthetic impulseWin ω₀ a₁ (-2) ≠ conj (synthetic impulseWin ω₀ a₁ 2) := by
  intro ω₀ aI a₁
  have hπ : 0 < π := pi_pos
  have hω : 0 < ω₀ := by dsimp [ω₀]; positivity
  have hscale : 256 / (2 * π) * ω₀ = 4 := by dsimp [ω₀]; field_simp [hπ.ne']; ring
  have hh0 : harmonic ω₀ 0 = some 0 := by
    rw [harmonic, ite_eq_left hω]
    congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> norm_num
  have hh2 : harmonic ω₀ 2 = some 1 := by
    rw [harmonic, ite_eq_left hω, hscale]
    congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> norm_num
  have hhn2 : harmonic ω₀ (-2) = some 0 := by
    rw [harmonic, ite_eq_left hω, hscale]
    congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> norm_num
  constructor
  · simp only [neg_zero, synthetic, hh0, shape_impulseWin, mul_one, aI, Complex.conj_I]
    intro h
    have := congrArg Complex.im h
    norm_num at this
  · simp [synthetic, hh2, hhn2, shape_impulseWin, a₁]

/-! ### Pitch clamping, period bounds, and voicing bounds -/

/-- Low frequencies clamp cleanly to `207` (`L = 56`) without overflowing into `208..255` or
wrapping modulo `256`, and `b ≤ 207` is non-droppable in `encodePitch_decodePitch`. -/
theorem pitch_clamping_and_roundtrip_boundary :
    encodePitch (2 * π / 130) = 207 ∧
    encodePitch (2 * π / 200) = 207 ∧
    encodePitch (4 * π / 295) = 207 ∧
    encodePitch 0 = 0 ∧
    (∀ ω : ℝ, encodePitch ω ≤ 207 ∧
      harmonicCount (decodePitch (encodePitch ω)) ∈ Set.Icc 9 56) ∧
    encodePitch (decodePitch 207) = 207 ∧
    encodePitch (decodePitch 208) = 207 ∧
    encodePitch (decodePitch 208) ≠ 208 := by
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have hcl {ω : ℝ} (h : (207 : ℝ) ≤ 4 * π / ω - 39) : encodePitch ω = 207 :=
    min_eq_left (Nat.le_floor h)
  have h130 : encodePitch (2 * π / 130) = 207 := hcl (by field_simp; norm_num)
  have h200 : encodePitch (2 * π / 200) = 207 := hcl (by field_simp; norm_num)
  have h295 : encodePitch (4 * π / 295) = 207 := hcl (by field_simp; norm_num)
  have h0 : encodePitch 0 = 0 := by norm_num [encodePitch]
  have hd207 : encodePitch (decodePitch 207) = 207 := encodePitch_decodePitch le_rfl
  have hd208 : encodePitch (decodePitch 208) = 207 :=
    hcl (by rw [decodePitch]; field_simp; norm_num)
  exact ⟨h130, h200, h295, h0,
    fun ω => ⟨min_le_left 207 _, harmonicCount_decodePitch_mem_Icc (min_le_left 207 _)⟩,
    hd207, hd208, by rw [hd208]; decide⟩

/-- Non-clipping and hypothesis-boundary witnesses for `encodePitch_eq_floor`,
`encodePitch_refinedPitch_eq_floor`, and `Cslib.HalfRate.encodePitch_toneOmega_eq_floor`: valid
initial estimates (`p ∈ periods`) and valid tones (`HasFrequency I`) agree with the unclamped
equation (45) floor, while out-of-range inputs (`2 * π / ω = 123.5`, `p = 300 ∉ periods`, and
`I = 1` with `¬ HasFrequency 1`) saturate at `207`. -/
theorem encodePitch_nonclipping_and_boundaries :
    let ω₂₄₇ : ℝ := 4 * π / 247
    let ωr300 : ℝ := refinedPitch impulseWin (fun _ => 0) 300
    encodePitch (refinedPitch impulseWin (fun _ => 0) 42) =
      ⌊4 * π / refinedPitch impulseWin (fun _ => 0) 42 - 39⌋₊ ∧
    encodePitch (Cslib.HalfRate.toneOmega 5) =
      ⌊4 * π / Cslib.HalfRate.toneOmega 5 - 39⌋₊ ∧
    encodePitch ω₂₄₇ ≠ ⌊4 * π / ω₂₄₇ - 39⌋₊ ∧
    encodePitch ωr300 ≠ ⌊4 * π / ωr300 - 39⌋₊ ∧
    encodePitch (Cslib.HalfRate.toneOmega 1) ≠
      ⌊4 * π / Cslib.HalfRate.toneOmega 1 - 39⌋₊ := by
  intro ω₂₄₇ ωr300
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have h247 : encodePitch ω₂₄₇ ≠ ⌊4 * π / ω₂₄₇ - 39⌋₊ := by
    have hf : ⌊4 * π / ω₂₄₇ - 39⌋₊ = 208 := by
      rw [Nat.floor_eq_iff (by dsimp [ω₂₄₇]; field_simp; norm_num)]
      dsimp [ω₂₄₇]; field_simp; constructor <;> norm_num
    rw [encodePitch, hf]; decide
  have hr300 : encodePitch ωr300 ≠ ⌊4 * π / ωr300 - 39⌋₊ := by
    obtain ⟨j, hj, -⟩ := exists_refinedPitch_eq impulseWin (fun _ => 0) 300
    have hj0 : (0 : ℝ) ≤ j := j.val.cast_nonneg
    have hper : 2 * π / ωr300 = (300 : ℕ) / 2 + (2 * (j : ℝ) - 9) / 8 := by
      rw [show ωr300 = refinementCandidate 300 j from hj, refinementCandidate,
        div_div_cancel₀ (by positivity)]
    have hge : 208 ≤ ⌊4 * π / ωr300 - 39⌋₊ := Nat.le_floor (by
      push_cast; linarith [show 4 * π / ωr300 = 2 * (2 * π / ωr300) by ring])
    rw [encodePitch, min_eq_left (by omega : 207 ≤ ⌊4 * π / ωr300 - 39⌋₊)]
    omega
  have ht1 : encodePitch (Cslib.HalfRate.toneOmega 1) ≠
      ⌊4 * π / Cslib.HalfRate.toneOmega 1 - 39⌋₊ := by
    have ht : (Cslib.HalfRate.toneParams 1).fundamental = 31.25 := by decide +kernel
    have hf : ⌊4 * π / Cslib.HalfRate.toneOmega 1 - 39⌋₊ = 473 := by
      rw [Cslib.HalfRate.toneOmega, ht, Nat.floor_eq_iff (by field_simp; norm_num)]
      field_simp; constructor <;> norm_num
    rw [encodePitch, hf]; decide
  exact ⟨encodePitch_refinedPitch_eq_floor (by simp [mem_periods]),
    Cslib.HalfRate.encodePitch_toneOmega_eq_floor (by decide), h247, hr300, ht1⟩

/-- Hypothesis-boundary witnesses for `harmonicCount_decodePitch_of_div_eq` (`[19.5, 123.5)`) and
`abs_period_sub_le` (`[19.5, 123.5]`). -/
theorem pitch_period_hypothesis_boundaries :
    let ω₁₉ : ℝ := 2 * π / 19
    let ω₂₄₇ : ℝ := 4 * π / 247
    let ω₁₂₄ : ℝ := 2 * π / 124
    harmonicCount (decodePitch (encodePitch ω₁₉)) ≠ harmonicCount ω₁₉ ∧
    harmonicCount (decodePitch (encodePitch ω₂₄₇)) ≠ harmonicCount ω₂₄₇ ∧
    |2 * π / decodePitch (encodePitch ω₂₄₇) - 2 * π / ω₂₄₇| ≤ 1 / 4 ∧
    ¬ (|2 * π / decodePitch (encodePitch ω₁₉) - 2 * π / ω₁₉| ≤ 1 / 4) ∧
    ¬ (|2 * π / decodePitch (encodePitch ω₁₂₄) - 2 * π / ω₁₂₄| ≤ 1 / 4) := by
  intro ω₁₉ ω₂₄₇ ω₁₂₄
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  have he19 : encodePitch ω₁₉ = 0 := by
    rw [encodePitch]
    have : ⌊4 * π / ω₁₉ - 39⌋₊ = 0 :=
      Nat.floor_eq_zero.2 (by dsimp [ω₁₉]; field_simp; norm_num)
    rw [this]; decide
  have he247 : encodePitch ω₂₄₇ = 207 :=
    min_eq_left (Nat.le_floor (by dsimp [ω₂₄₇]; field_simp; norm_num))
  have he124 : encodePitch ω₁₂₄ = 207 :=
    min_eq_left (Nat.le_floor (by dsimp [ω₁₂₄]; field_simp; norm_num))
  have hhc19 : harmonicCount ω₁₉ = 8 := by
    rw [harmonicCount]
    have h1 : ⌊π / ω₁₉ + 0.25⌋₊ = 9 := by
      rw [Nat.floor_eq_iff (by dsimp [ω₁₉]; positivity)]
      dsimp [ω₁₉]; field_simp; constructor <;> norm_num
    rw [h1, Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  have hhc247 : harmonicCount ω₂₄₇ = 57 := by
    rw [harmonicCount]
    have h1 : ⌊π / ω₂₄₇ + 0.25⌋₊ = 62 := by
      rw [Nat.floor_eq_iff (by dsimp [ω₂₄₇]; positivity)]
      dsimp [ω₂₄₇]; field_simp; constructor <;> norm_num
    rw [h1, Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  have h19_ne : harmonicCount (decodePitch (encodePitch ω₁₉)) ≠ harmonicCount ω₁₉ := by
    rw [he19, harmonicCount_decodePitch, hhc19]; decide
  have h247_ne : harmonicCount (decodePitch (encodePitch ω₂₄₇)) ≠ harmonicCount ω₂₄₇ := by
    rw [he247, harmonicCount_decodePitch, hhc247]; decide
  have h247_le : |2 * π / decodePitch (encodePitch ω₂₄₇) - 2 * π / ω₂₄₇| ≤ 1 / 4 :=
    abs_period_sub_le (by dsimp [ω₂₄₇]; field_simp; norm_num)
      (by dsimp [ω₂₄₇]; field_simp; norm_num)
  have h19_gt : ¬ (|2 * π / decodePitch (encodePitch ω₁₉) - 2 * π / ω₁₉| ≤ 1 / 4) := by
    rw [he19, decodePitch]
    have : 2 * π / (4 * π / (↑(0 : ℕ) + 39.5)) - 2 * π / ω₁₉ = 3 / 4 := by
      dsimp [ω₁₉]; push_cast; field_simp; norm_num
    rw [this]; norm_num
  have h124_gt : ¬ (|2 * π / decodePitch (encodePitch ω₁₂₄) - 2 * π / ω₁₂₄| ≤ 1 / 4) := by
    rw [he124, decodePitch]
    have : 2 * π / (4 * π / (↑(207 : ℕ) + 39.5)) - 2 * π / ω₁₂₄ = -(3 / 4) := by
      dsimp [ω₁₂₄]; field_simp; norm_num
    rw [this]; norm_num
  exact ⟨h19_ne, h247_ne, h247_le, h19_gt, h124_gt⟩

/-- Out-of-bounds harmonics (`K < bandCount l` or `l = 0`) decode to `false` without `Nat.sub`
aliasing, verified directly by kernel reduction (`decide +kernel`). -/
theorem decodeVoicing_bounds_and_roundtrip :
    let v : ℕ → Bool := fun k => k == 3
    decodeVoicing (bandCount 9) (encodeVoicing (bandCount 9) v) 9 = true ∧
    decodeVoicing (bandCount 9) (encodeVoicing (bandCount 9) v) 1 = false ∧
    decodeVoicing (bandCount 9) (encodeVoicing (bandCount 9) v) 10 = false ∧
    decodeVoicing 0 1 0 = false ∧
    (decodeVoicing 0 1 0).toNat ≠
      1 / 2 ^ (0 - bandCount 0) - 2 * (1 / 2 ^ (0 + 1 - bandCount 0)) := by
  decide +kernel

/-! ### BitOrder, Frame, FrameRepeat, and Decoder guards -/

/-- Kernel-checked negative and boundary witnesses for `bitOrder`, `valueBits`, `packBits`, and
`encodeFrame`, killing each individual guard mutant (`9 ≤ L`, `L ≤ 56`, `b 0 ≤ 207`, and
`L = harmonicCount (decodePitch (b 0))`). -/
theorem bitOrder_and_encodeFrame_kernel_witnesses :
    bitOrder 8 = [] ∧
    bitOrder 57 = [] ∧
    valueBits 8 0 = 0 ∧
    valueBits 57 0 = 0 ∧
    (bitOrder 8).length ≠ 88 ∧
    (bitOrder 57).length ≠ 88 ∧
    packBits 8 (unpackBits 8 (List.replicate 88 false)) ≠ List.replicate 88 false ∧
    packBits 57 (unpackBits 57 (List.replicate 88 false)) ≠ List.replicate 88 false ∧
    encodeFrame 57 (fun i => if i = 0 then 208 else 0) = none ∧
    encodeFrame 16 (fun i => if i = 1 then 1 else 0) = none ∧
    (encodeFrame 9 (fun i => if i = 11 then 1 else 0)).isSome = true ∧
    (encodeFrame 56 (fun i => if i = 0 then 207 else if i = 58 then 1 else 0)).isSome = true := by
  decide +kernel

/-- All 48 reserved 8-bit pitch codes `208..255` fail closed in `bitOrder`, `valueBits`, and
`encodeFrame`. -/
theorem reserved_pitch_codes_fail_closed :
    ∀ b₀ ∈ Finset.Icc 208 255,
      let L := harmonicCount (decodePitch b₀)
      bitOrder L = [] ∧
      (∀ i, valueBits L i = 0) ∧
      ∀ b, encodeFrame L b = none := by
  intro b₀ hb₀
  rw [mem_Icc] at hb₀
  have hL : 56 < harmonicCount (decodePitch b₀) := by
    rw [harmonicCount_decodePitch]; omega
  refine ⟨by rw [bitOrder, ite_eq_right (by omega)],
    fun i => by rw [valueBits, ite_eq_right (by omega)], fun b => ?_⟩
  rw [encodeFrame]
  refine ite_eq_right fun h => ?_
  have h56 := (harmonicCount_decodePitch_mem_Icc h.1).2
  rw [harmonicCount_decodePitch] at h56
  omega

/-- Raw 144-bit channel codewords carrying reserved pitch code `208` (`u 0` top six bits `52 > 51`)
are rejected by `receivedCount`, `decodeFrame`, and `receivedCode`, trigger `IsRepeat`, and leave
`AmplitudeState.next` unchanged. -/
theorem reserved_channel_codewords_rejected :
    let u₀ : Payload :=
      { golay := fun j => if j = 0 then 0b110100000000#12 else 0
        hamming := fun _ => 0
        rest := 0 }
    let u₁ : Payload :=
      { golay := fun j => if j = 0 then 0b110100000000#12 else 0
        hamming := fun _ => 0b11111111111#11
        rest := 0b1111111#7 }
    let r₀ := interleave (encodeVectors u₀)
    let r₁ := interleave (encodeVectors u₁)
    receivedCount r₀ = none ∧
    (decodeFrame r₀).isNone = true ∧
    (decodeFrame r₁).isNone = true ∧
    (receivedCode r₀).isNone = true ∧
    IsRepeat ((decodeFrame r₀).map (· 0)) 0 0 0 ∧
    AmplitudeState.next AmplitudeState.init r₀ = AmplitudeState.init := by
  intro u₀ u₁ r₀ r₁
  have hrc0 : receivedCount r₀ = none := by
    simp only [r₀, receivedCount, decodeVectors_deinterleave_interleave]
    decide +kernel
  have hrc1 : receivedCount r₁ = none := by
    simp only [r₁, receivedCount, decodeVectors_deinterleave_interleave]
    decide +kernel
  have hd0 : decodeFrame r₀ = none := by rw [decodeFrame, hrc0]; rfl
  have hd1 : decodeFrame r₁ = none := by rw [decodeFrame, hrc1]; rfl
  have hc0 : receivedCode r₀ = none := by rw [receivedCode, hrc0]; rfl
  refine ⟨hrc0, by rw [hd0]; rfl, by rw [hd1]; rfl, by rw [hc0]; rfl, ?_, ?_⟩
  · simp [hd0, IsRepeat]
  · simp [AmplitudeState.next, hc0]

/-- Valid boundary pitch codes `0` (`L = 9`) and `207` (`L = 56`) encode to 144-bit frames,
preserve all parameters including the sync bit `b (L + 2) = 1`, and recover protected bits across a
3-symbol burst. -/
theorem valid_boundary_frames_preserve_sync_and_recover_burst :
    let bmin : ℕ → ℕ := fun i => if i = 11 then 1 else 0
    let bmax : ℕ → ℕ := fun i => if i = 0 then 207 else if i = 58 then 1 else 0
    (∃ f, encodeFrame 9 bmin = some f ∧ f.length = 144 ∧
      receivedCount f = some 9 ∧
      (decodeFrame f).map (· 11) = some 1 ∧
      let r := f.mapIdx fun p x => if p < 6 then !x else x
      receivedCount r = some 9 ∧
      (decodeFrame r).map (fun d => (d 2).testBit 5) = some false) ∧
    (∃ f, encodeFrame 56 bmax = some f ∧ f.length = 144 ∧
      receivedCount f = some 56 ∧
      (decodeFrame f).map (· 58) = some 1) := by
  intro bmin bmax
  let fmin := interleave (encodeVectors (.ofList payloadOrder (packBits 9 bmin)))
  let fmax := interleave (encodeVectors (.ofList payloadOrder (packBits 56 bmax)))
  have hemin : encodeFrame 9 bmin = some fmin :=
    encodeFrame_eq_some_iff.2 ⟨by decide, by rw [harmonicCount_decodePitch]; decide, rfl⟩
  have hemax : encodeFrame 56 bmax = some fmax :=
    encodeFrame_eq_some_iff.2 ⟨by decide, by rw [harmonicCount_decodePitch]; decide, rfl⟩
  have hrc_min : receivedCount fmin = some 9 :=
    receivedCount_of_burst hemin (s := 0) fun _ _ h => absurd rfl h
  have hrc_max : receivedCount fmax = some 56 :=
    receivedCount_of_burst hemax (s := 0) fun _ _ h => absurd rfl h
  let r := fmin.mapIdx fun p x => if p < 6 then !x else x
  have hburst : ∀ p < 144, r.getD p false ≠ fmin.getD p false → 0 ≤ p / 2 ∧ p / 2 < 0 + 3 := by
    intro p hp hne
    have hlen : fmin.length = 144 := length_encodeFrame hemin
    have hp_lt : p < fmin.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      show r[p]? = some (if p < 6 then !fmin[p] else fmin[p]) by simp [r, hp_lt],
      List.getElem?_eq_getElem hp_lt] at hne
    dsimp only [Option.getD_some] at hne
    by_cases h6 : p < 6
    · omega
    · simp [h6] at hne
  refine ⟨⟨fmin, hemin, length_encodeFrame hemin, hrc_min,
    decodeFrame_encodeFrame hemin (by decide),
    receivedCount_of_burst hemin hburst,
    by rw [testBit_decodeFrame_of_burst hemin hburst (i := 2) (j := 5) (by decide)]; decide⟩,
    ⟨fmax, hemax, length_encodeFrame hemax, hrc_max,
    decodeFrame_encodeFrame hemax (by decide)⟩⟩

end CslibFrontierTests.Algorithms.Lean.SpeechCoding.IMBE
