/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.LocalInversion
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.SmallBias.Code
public import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel

/-!
# Starters, modular alignment, and TrinomialField Cayley inner expanders for Ta-Shma's construction

This module builds the small-bias building blocks feeding into expander-walk amplification and the
`s`-wide replacement product of [Ta-Shma, ECCC TR17-041][TaShma2017]:

1. **Zero-padded linear-code sample spaces (`Cslib.BitString.zeroPadSample`):**
   A binary linear code with minimum relative distance `δ` bounds nonzero codeword weights from
   below by `δ n`, not from above (weights near `n` yield bias near `-1`, a subtlety in
   [Ta-Shma, Lemma 7, p. 10][TaShma2017]). Mixing `G : σ → ι → Bool` with an equal-sized copy of
   `0 : ι → Bool` shifts the bias at every `S` to `(1 + bias G S) / 2 = 1 - wt(sampleCode G 1_S) /
   |σ| ≥ 0` (`bias_zeroPadSample`, `bias_zeroPadSample_eq_one_sub_hammingNorm`), turning any linear
   code of relative distance at least `δ` into a `(1 - δ)`-biased sample space of size `2 |σ|`
   (`isSmallBias_zeroPadSample_of_le_hammingNorm`, `isSmallBias_zeroPadSample_of_le_minDist`).
2. **Linear-size constant-bias Justesen starter (`Cslib.BitString.justesenStarter`):**
   Instantiates `Cslib.Code.justesenCode` over `Cslib.BinaryField (16 * (s + 1))` at the smallest
   scale `s = justesenScale k` covering `k` bits and applies `zeroPadSample`, giving a
   `(127 / 128)`-biased sample space (`isSmallBias_justesenStarter`) of size `≤ 2 ^ 22 * k` for
   `k ≥ 1` (`card_justesenStarter_le`), matching the bias and support-size bounds of
   [Ta-Shma, Lemma 7, p. 10 and Section 8.2, p. 30][TaShma2017].
3. **Modular domain alignment (`Cslib.BitString.modPadSample`,
   `Cslib.BitString.modPadGridSample`):**
   Wrapping `Z : Fin n → ι → Bool` around `Fin N₁` by `i ↦ Z (i % n)` adds at most
   `(N₁ % n) / N₁ ≤ 1 / q` to the bias whenever `q * n ≤ N₁` (`isSmallBias_modPadSample`,
   `isSmallBias_modPadSample_of_mul_le`). Pairing with `modPadGridSide q n` (`q * n ≤ m² ≤ 2 q n`)
   aligns any starter onto the `ZMod m × ZMod m` torus of `Cslib.RotationMap.gabberGalil m`
   without prime-density gaps.
4. **`TrinomialField` AGHP Cayley inner expander (`Cslib.BitString.trinomialInnerCayley`):**
   Instantiates `Cslib.BitString.poweringBits` over `Cslib.TrinomialField u` (`d_T = 2 * 3 ^ u`)
   and reindexes `Cslib.RotationMap.cubeCayley` along `Cslib.BitString.blocksEquiv` onto
   `Fin s → BitString m`, yielding degree `2 ^ (2 * d_T)`, spectral expansion at most
   `(s * m - 1) / 2 ^ d_T` (`spectralExpansion_trinomialInnerCayley_le`), local inversion `id`,
   and coordinatewise bijective step transitions (`neighbor_trinomialInnerCayley`,
   `exists_coordPerm_trinomialInnerCayley`).

The sample spaces `justesenStarter` and `trinomialPowering` and the inner expander
`trinomialInnerCayley` are `noncomputable` mathematical constructions over `Cslib.BinaryField` and
`Cslib.TrinomialField`. This module proves only their bias, support-size, and spectral-expansion
bounds; deterministic polynomial-time constructibility (`ComputableInPolyTime`,
[Ta-Shma, Definition 5, p. 9][TaShma2017]) is not certified here.

## Main definitions

* `Cslib.BitString.zeroPadSample`: zero-padded sample space on `Bool × σ`.
* `Cslib.BitString.justesenDeg`, `Cslib.BitString.justesenDim`, `Cslib.BitString.justesenScale`,
  `Cslib.BitString.justesenStarterSize`, `Cslib.BitString.justesenStarter`: linear-size
  constant-bias Justesen starter on `BitString k` (`noncomputable`).
* `Cslib.BitString.modPadSample`, `Cslib.BitString.modPadGridSide`,
  `Cslib.BitString.zmodProdEquivFin`, `Cslib.BitString.modPadGridSample`: modular repetition
  padding onto `Fin N₁` and onto the `ZMod m × ZMod m` grid.
* `Cslib.BitString.trinomialPowering`, `Cslib.BitString.trinomialInnerCayley`: `TrinomialField`
  AGHP powering space and inner Cayley expander on `Fin s → BitString m` (`noncomputable`).

## Main results

* `Cslib.BitString.bias_zeroPadSample`,
  `Cslib.BitString.isSmallBias_zeroPadSample_of_le_hammingNorm`,
  `Cslib.BitString.isSmallBias_zeroPadSample_of_le_minDist`: zero-padding converts lower distance
  bounds into two-sided small-bias bounds.
* `Cslib.BitString.card_justesenStarter_le`, `Cslib.BitString.isSmallBias_justesenStarter`:
  `(≤ 2 ^ 22 * k, k, 127 / 128)`-biased starter for all `k ≥ 1`.
* `Cslib.BitString.isSmallBias_modPadSample`, `Cslib.BitString.isSmallBias_modPadSample_of_mul_le`,
  `Cslib.BitString.isSmallBias_modPadGridSample`: bias preservation under modular alignment.
* `Cslib.BitString.spectralExpansion_trinomialInnerCayley_le`,
  `Cslib.BitString.exists_coordPerm_trinomialInnerCayley`: spectral expansion and coordinatewise
  step transitions of `trinomialInnerCayley`.

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 2 (Lemmas 6-7, p. 10) and Section 8.2 (pp. 29-30).
* [J. Justesen, *Class of constructive asymptotically good algebraic codes*][Justesen1972].
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* Builds on `CslibFrontier.Probability.SmallBias.Code` (Christian Reitwiessner),
  `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial` (Renfei Zhou),
  `CslibFrontier.Foundations.Data.Code.Basic`,
  `CslibFrontier.Foundations.Data.Code.Justesen`,
  `CslibFrontier.Foundations.Data.BitString.Block`,
  `CslibFrontier.Probability.SmallBias.Powering`,
  `CslibFrontier.Foundations.FieldTheory.Finite.BinaryField`,
  `CslibFrontier.Foundations.Combinatorics.Expander.Cayley`, and
  `CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.LocalInversion`
  (Samuel Schlesinger, building on Bolton Bailey's `RotationMap` foundations).
-/

public section

namespace Cslib.BitString

open Finset Probability Cslib.Code Cslib.RotationMap
open scoped BigOperators

section ZeroPadding

variable {σ ι : Type*}

/-- Mixing `G : σ → ι → Bool` with an equal-sized copy of `0 : ι → Bool`, indexed by `Bool × σ`. -/
@[expose]
def zeroPadSample (G : σ → ι → Bool) (p : Bool × σ) : ι → Bool :=
  if p.1 then 0 else G p.2

/-- On the `false` half, `zeroPadSample G` outputs `G s`. -/
@[simp, scoped grind =]
theorem zeroPadSample_false (G : σ → ι → Bool) (s : σ) :
    zeroPadSample G (false, s) = G s :=
  rfl

/-- On the `true` half, `zeroPadSample G` outputs the all-zero string `0`. -/
@[simp, scoped grind =]
theorem zeroPadSample_true (G : σ → ι → Bool) (s : σ) :
    zeroPadSample G (true, s) = 0 :=
  rfl

variable [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]

/-- Zero-padding shifts the bias of `G` at every set `S` to `(1 + bias G S) / 2`. -/
theorem bias_zeroPadSample (G : σ → ι → Bool) (S : Finset ι) :
    bias ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) S =
      (1 + bias ((PMF.uniformOfFintype σ).map G) S) / 2 := by
  rw [bias_uniformOfFintype_map, bias_uniformOfFintype_map, Fintype.expect_prod_type,
    Fintype.expect_bool]
  simp only [zeroPadSample_false, zeroPadSample_true, chi_zero, Fintype.expect_const]
  ring

/-- The bias of a zero-padded sample space is always nonnegative. -/
theorem bias_zeroPadSample_nonneg (G : σ → ι → Bool) (S : Finset ι) :
    0 ≤ bias ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) S := by
  rw [bias_zeroPadSample]
  linarith [neg_abs_le (bias ((PMF.uniformOfFintype σ).map G) S),
    abs_bias_le_one ((PMF.uniformOfFintype σ).map G) S]

scoped grind_pattern bias_zeroPadSample_nonneg =>
  bias ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) S

/-- The bias of `zeroPadSample G` at `S` equals `1 - wt(sampleCode G 1_S) / |σ|`. -/
theorem bias_zeroPadSample_eq_one_sub_hammingNorm (G : σ → ι → Bool) (S : Finset ι) :
    bias ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) S =
      1 - (hammingNorm (sampleCode G fun i => decide (i ∈ S)) : ℝ) / Fintype.card σ := by
  set w : ι → Bool := fun i => decide (i ∈ S)
  have hS : ({i | w i} : Finset ι) = S := by
    ext i
    simp [w]
  have hcard : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
  have hsign (s : σ) :
      chi ℝ S (G s) = 1 - 2 * (if sampleCode G w s = true then 1 else 0 : ℝ) := by
    rw [← hS, ← signVal_dotProduct, ← sampleCode_apply]
    cases sampleCode G w s <;> norm_num [signVal]
  have hnorm : (#{s : σ | sampleCode G w s = true} : ℝ) = hammingNorm (sampleCode G w) := by
    exact_mod_cast (by
      simp only [hammingNorm, Bool.zero_eq_false, ne_eq, Bool.not_eq_false] :
        #{s : σ | sampleCode G w s = true} = hammingNorm (sampleCode G w))
  rw [bias_zeroPadSample, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
    sum_congr rfl fun s _ => hsign s, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
    card_univ, nsmul_eq_mul, mul_one, hnorm]
  field_simp [hcard.ne']
  ring

/-- If every nonzero codeword of `sampleCode G` has Hamming weight at least `δ * |σ|`, then
`zeroPadSample G` is `(1 - δ)`-biased (of size `2 * |σ|`), resolving the upper-weight balance
subtlety of [Ta-Shma, Lemma 7, p. 10][TaShma2017]. -/
theorem isSmallBias_zeroPadSample_of_le_hammingNorm {G : σ → ι → Bool} {δ : ℝ}
    (hG : ∀ v : ι → Bool, v ≠ 0 → δ * Fintype.card σ ≤ hammingNorm (sampleCode G v)) :
    IsSmallBias (1 - δ) ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) := by
  intro S hS
  obtain ⟨i₀, hi₀⟩ := hS
  have hw0 : (fun i => decide (i ∈ S)) ≠ 0 := fun h => by
    simpa [hi₀] using congrFun h i₀
  have hcard : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_of_nonneg (bias_zeroPadSample_nonneg G S), bias_zeroPadSample_eq_one_sub_hammingNorm]
  have hdiv : δ ≤ (hammingNorm (sampleCode G fun i => decide (i ∈ S)) : ℝ) / Fintype.card σ :=
    (le_div_iff₀ hcard).mpr (hG _ hw0)
  linarith

/-- Minimum-distance form of `isSmallBias_zeroPadSample_of_le_hammingNorm`: an injective linear
code `sampleCode G` of minimum distance at least `d` zero-pads to a `(1 - d / |σ|)`-biased
sample space. -/
theorem isSmallBias_zeroPadSample_of_le_minDist {G : σ → ι → Bool} {d : ℕ}
    (hinj : Function.Injective (sampleCode G))
    (hd : (d : ℕ∞) ≤ Cslib.Code.minDist (Set.range (sampleCode G))) :
    IsSmallBias (1 - (d : ℝ) / Fintype.card σ)
      ((PMF.uniformOfFintype (Bool × σ)).map (zeroPadSample G)) := by
  refine isSmallBias_zeroPadSample_of_le_hammingNorm fun v hv => ?_
  have hcard : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
  have hdist := Nat.cast_le.mp <|
    le_minDist_iff.mp hd _ (Set.mem_range_self v) _ (Set.mem_range_self 0) fun h => hv (hinj h)
  rw [map_zero, hammingDist_zero_right] at hdist
  rw [div_mul_cancel₀ _ hcard.ne']
  exact_mod_cast hdist

end ZeroPadding

section JustesenStarter

/-- Field extension degree `b = 16 * (s + 1)` at Justesen scale `s`. -/
@[expose] def justesenDeg (s : ℕ) : ℕ := 16 * (s + 1)

/-- Outer Reed-Solomon dimension `K = 2 ^ (16 * (s + 1) - 1)` at Justesen scale `s`. -/
@[expose] def justesenOuterDim (s : ℕ) : ℕ := 2 ^ (justesenDeg s - 1)

/-- Total message bit-length `K * b` of the Justesen code at scale `s`. -/
@[expose] def justesenDim (s : ℕ) : ℕ := justesenOuterDim s * justesenDeg s

/-- Number of samples `2 * ((2 ^ b - 1) * (2 * b))` in the zero-padded Justesen starter at
scale `s`. -/
@[expose] def justesenBlockSize (s : ℕ) : ℕ :=
  2 * ((2 ^ justesenDeg s - 1) * (2 * justesenDeg s))

/-- Structurally recursive search helper for the smallest Justesen scale covering `k` bits. -/
@[expose] def justesenScaleAux (k : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | fuel + 1, s => if k ≤ justesenDim s then s else justesenScaleAux k fuel (s + 1)

/-- Smallest Justesen scale `s` such that `k ≤ justesenDim s`. -/
@[expose] def justesenScale (k : ℕ) : ℕ := justesenScaleAux k (Nat.log 2 k / 16) 0

/-- Support size of `justesenStarter k`. -/
@[expose] def justesenStarterSize (k : ℕ) : ℕ := justesenBlockSize (justesenScale k)

/-- `justesenDeg s` is always nonzero. -/
theorem justesenDeg_ne_zero (s : ℕ) : justesenDeg s ≠ 0 :=
  Nat.mul_ne_zero (by decide) (Nat.succ_ne_zero s)

/-- `justesenDeg s` is always nonzero as a typeclass instance. -/
instance (s : ℕ) : NeZero (justesenDeg s) :=
  ⟨justesenDeg_ne_zero s⟩

private theorem two_pow_justesenDeg_eq (s : ℕ) :
    2 ^ justesenDeg s = 2 * justesenOuterDim s := by
  rw [justesenOuterDim, ← pow_succ']
  refine congrArg (2 ^ ·) ?_
  simp only [justesenDeg]
  omega

private theorem justesenBlockSize_pos (s : ℕ) : 0 < justesenBlockSize s :=
  Nat.mul_pos two_pos
    (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (justesenDeg_ne_zero s) one_lt_two))
      (Nat.mul_pos two_pos (NeZero.pos (justesenDeg s))))

/-- `justesenBlockSize s` is always nonzero as a typeclass instance. -/
instance (s : ℕ) : NeZero (justesenBlockSize s) :=
  ⟨(justesenBlockSize_pos s).ne'⟩

/-- `justesenStarterSize k` is always positive. -/
theorem justesenStarterSize_pos (k : ℕ) : 0 < justesenStarterSize k :=
  justesenBlockSize_pos (justesenScale k)

scoped grind_pattern justesenStarterSize_pos => justesenStarterSize k

/-- `justesenStarterSize k` is always nonzero as a typeclass instance. -/
instance (k : ℕ) : NeZero (justesenStarterSize k) :=
  ⟨(justesenStarterSize_pos k).ne'⟩

/-- At scale `s = Nat.log 2 k / 16`, `k ≤ justesenDim s`. -/
private theorem le_justesenDim_log_div (k : ℕ) : k ≤ justesenDim (Nat.log 2 k / 16) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Nat.zero_le _
  have hlog : Nat.log 2 k + 1 ≤ justesenDeg (Nat.log 2 k / 16) := by
    simp only [justesenDeg]
    omega
  have hlt : k < 2 ^ justesenDeg (Nat.log 2 k / 16) :=
    (Nat.lt_pow_succ_log_self one_lt_two k).trans_le (Nat.pow_le_pow_right two_pos hlog)
  have hdeg : 2 ≤ justesenDeg (Nat.log 2 k / 16) := by
    simp only [justesenDeg]
    omega
  rw [justesenDim]
  calc k ≤ 2 ^ justesenDeg (Nat.log 2 k / 16) := hlt.le
    _ = justesenOuterDim (Nat.log 2 k / 16) * 2 := by
        rw [two_pow_justesenDeg_eq, mul_comm]
    _ ≤ justesenOuterDim (Nat.log 2 k / 16) * justesenDeg (Nat.log 2 k / 16) :=
        Nat.mul_le_mul_left _ hdeg

/-- Specification of `justesenScaleAux`. -/
private theorem justesenScaleAux_spec (k fuel s : ℕ) (hbound : k ≤ justesenDim (s + fuel)) :
    let t := justesenScaleAux k fuel s
    s ≤ t ∧ k ≤ justesenDim t ∧ ∀ s', s ≤ s' → s' < t → justesenDim s' < k := by
  induction fuel generalizing s with
  | zero =>
    simpa only [justesenScaleAux, add_zero] using ⟨le_rfl, hbound, fun _ hs hlt => by omega⟩
  | succ fuel ih =>
    dsimp only [justesenScaleAux]
    split_ifs with hks
    · exact ⟨le_rfl, hks, fun _ hs hlt => by omega⟩
    · have hrec := ih (s + 1) (by rwa [show s + 1 + fuel = s + (fuel + 1) by omega])
      refine ⟨Nat.le_trans (Nat.le_succ s) hrec.1, hrec.2.1, fun s' hs hlt => ?_⟩
      rcases eq_or_lt_of_le hs with rfl | hgt
      · exact Nat.lt_of_not_ge hks
      · exact hrec.2.2 s' hgt hlt

/-- `justesenScale k` covers `k` bits: `k ≤ justesenDim (justesenScale k)`. -/
theorem le_justesenDim_justesenScale (k : ℕ) : k ≤ justesenDim (justesenScale k) :=
  (justesenScaleAux_spec k (Nat.log 2 k / 16) 0
    (by simpa only [zero_add] using le_justesenDim_log_div k)).2.1

/-- Every strictly smaller scale `s < justesenScale k` has `justesenDim s < k`. -/
theorem justesenDim_lt_of_lt_justesenScale {k s : ℕ} (hs : s < justesenScale k) :
    justesenDim s < k :=
  (justesenScaleAux_spec k (Nat.log 2 k / 16) 0
    (by simpa only [zero_add] using le_justesenDim_log_div k)).2.2 s (Nat.zero_le s) hs

/-- Linear size bound for `justesenStarter`: for every `k ≥ 1`,
`justesenStarterSize k ≤ 2 ^ 22 * k`. -/
theorem card_justesenStarter_le {k : ℕ} (hk : 1 ≤ k) :
    justesenStarterSize k ≤ 2 ^ 22 * k := by
  rw [justesenStarterSize]
  cases hs : justesenScale k with
  | zero =>
    exact (show justesenBlockSize 0 ≤ 2 ^ 22 by decide).trans (Nat.le_mul_of_pos_right _ hk)
  | succ s' =>
    have hlt : justesenDim s' < k :=
      justesenDim_lt_of_lt_justesenScale (hs ▸ Nat.lt_succ_self s')
    have hblock : justesenBlockSize (s' + 1) ≤ 8 * justesenDim (s' + 1) := by
      have hsub : 2 ^ justesenDeg (s' + 1) - 1 ≤ 2 * justesenOuterDim (s' + 1) := by
        rw [two_pow_justesenDeg_eq]
        omega
      simp only [justesenBlockSize, justesenDim]
      nlinarith
    have hpow : justesenOuterDim (s' + 1) = 2 ^ 16 * justesenOuterDim s' := by
      simp only [justesenOuterDim, justesenDeg, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    have hdeg : justesenDeg (s' + 1) ≤ 2 * justesenDeg s' := by
      simp only [justesenDeg]
      omega
    have hstep : justesenDim (s' + 1) ≤ 2 ^ 17 * justesenDim s' := by
      simp only [justesenDim, hpow]
      have h17 : 2 ^ 17 = 2 ^ 16 * 2 := by decide
      nlinarith [Nat.mul_le_mul_left (2 ^ 16 * justesenOuterDim s') hdeg]
    nlinarith

scoped grind_pattern card_justesenStarter_le => justesenStarterSize k

/-- The field size `2 ^ justesenDeg (justesenScale k)` is at most `2 ^ 16 * k` for `k ≥ 1`,
bounding the ambient field cardinality linearly in `k`. -/
theorem two_pow_justesenDeg_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ justesenDeg (justesenScale k) ≤ 2 ^ 16 * k := by
  cases hs : justesenScale k with
  | zero =>
    simpa only [justesenDeg, zero_add, mul_one] using Nat.le_mul_of_pos_right (2 ^ 16) hk
  | succ s' =>
    have hlt : justesenDim s' < k :=
      justesenDim_lt_of_lt_justesenScale (hs ▸ Nat.lt_succ_self s')
    have hdeg : 2 ≤ justesenDeg s' := by
      simp only [justesenDeg]
      omega
    have hle : 2 ^ justesenDeg s' ≤ justesenDim s' := by
      rw [justesenDim, two_pow_justesenDeg_eq, mul_comm]
      exact Nat.mul_le_mul_left _ hdeg
    have hstep : 2 ^ justesenDeg (s' + 1) = 2 ^ 16 * 2 ^ justesenDeg s' := by
      simp only [justesenDeg, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    rw [hstep]
    exact Nat.mul_le_mul_left _ (hle.trans hlt.le)

/-- Seed equivalence between `Fin (justesenBlockSize s)` and the zero-padded Justesen
coordinate space `Bool × ((BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s)))`. -/
noncomputable def justesenSeedEquiv (s : ℕ) :
    Fin (justesenBlockSize s) ≃
      Bool × ((BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s))) :=
  finProdFinEquiv.symm.trans <|
    Equiv.prodCongr finTwoEquiv <|
      finProdFinEquiv.symm.trans <|
        Equiv.prodCongr (BinaryField.unitsEquivFin (justesenDeg_ne_zero s)).symm
          finProdFinEquiv.symm

/-- Coordinate specification of `justesenSeedEquiv s idx`: determines the zero-padding flag,
`BinaryField.equivFin` code of the nonzero field element, half index, and bit index from
`idx.val`. -/
theorem justesenSeedEquiv_eq_iff (s : ℕ) (idx : Fin (justesenBlockSize s))
    (padBit : Bool) (u : (BinaryField (justesenDeg s))ˣ)
    (half : Fin 2) (bit : Fin (justesenDeg s)) :
    justesenSeedEquiv s idx = (padBit, u, half, bit) ↔
      padBit = decide (idx.val / ((2 ^ justesenDeg s - 1) * (2 * justesenDeg s)) = 1) ∧
      (BinaryField.equivFin (justesenDeg_ne_zero s)
        (u : BinaryField (justesenDeg s))).val =
        (idx.val % ((2 ^ justesenDeg s - 1) * (2 * justesenDeg s))) / (2 * justesenDeg s) + 1 ∧
      half.val = (idx.val % (2 * justesenDeg s)) / justesenDeg s ∧
      bit.val = idx.val % justesenDeg s := by
  have hb := justesenDeg_ne_zero s
  set b := justesenDeg s
  set M := 2 ^ b - 1
  set B := 2 * b
  have hfin2 (x : Fin 2) : finTwoEquiv x = decide (x.val = 1) := by
    fin_cases x <;> rfl
  let idx' : Fin (2 * (M * B)) := idx
  have hseed : justesenSeedEquiv s idx =
      (finTwoEquiv idx'.divNat, (BinaryField.unitsEquivFin hb).symm idx'.modNat.divNat,
        idx'.modNat.modNat.divNat, idx'.modNat.modNat.modNat) := by rfl
  have hr₂ : idx'.modNat.modNat.val = idx.val % B :=
    Nat.mod_mod_of_dvd idx.val (dvd_mul_left B M)
  have ha₄ : idx'.modNat.modNat.modNat.val = idx.val % b := by
    change idx'.modNat.modNat.val % b = idx.val % b
    rw [hr₂]
    exact Nat.mod_mod_of_dvd idx.val (dvd_mul_left b 2)
  have ha₃ : idx'.modNat.modNat.divNat.val = (idx.val % B) / b := by
    change idx'.modNat.modNat.val / b = (idx.val % B) / b
    rw [hr₂]
  have hu₀ : (BinaryField.equivFin hb
      ((BinaryField.unitsEquivFin hb).symm idx'.modNat.divNat : BinaryField b)).val =
      (idx.val % (M * B)) / B + 1 := by
    rw [BinaryField.val_equivFin_unitsEquivFin_symm]
    rfl
  rw [hseed, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hfin2 _, hu₀, ha₃, ha₄⟩
  · rintro ⟨hpad, hu, hhalf, hbit⟩
    refine ⟨(hfin2 _).trans hpad.symm, ?_, Fin.ext (ha₃.trans hhalf.symm),
      Fin.ext (ha₄.trans hbit.symm)⟩
    exact Units.ext <| (BinaryField.equivFin hb).injective <| Fin.ext (hu₀.trans hu.symm)

/-- Raw (unpadded) Justesen sample space at scale `s`: at coordinate `(u, half, bit)` and message
index `i = (j, t)`, outputs bit `bit` of `basis t * u ^ (j + half)` in `BinaryField b`. -/
noncomputable def justesenRawSample (s : ℕ) :
    (BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s)) →
      Fin (justesenDim s) → Bool
  | (u, half, bit), i =>
    let hb := justesenDeg_ne_zero s
    let (j, t) := finProdFinEquiv.symm i
    BinaryField.equivBits hb
      (BinaryField.basis hb t * (u : BinaryField (justesenDeg s)) ^ ((j : ℕ) + (half : ℕ))) bit

/-- Evaluation formula for `justesenRawSample`. -/
@[simp, scoped grind =]
theorem justesenRawSample_apply (s : ℕ)
    (u : (BinaryField (justesenDeg s))ˣ) (half : Fin 2) (bit : Fin (justesenDeg s))
    (i : Fin (justesenDim s)) :
    justesenRawSample s (u, half, bit) i =
      BinaryField.equivBits (justesenDeg_ne_zero s)
        (BinaryField.basis (justesenDeg_ne_zero s)
          ⟨i.val % justesenDeg s, Nat.mod_lt i.val (NeZero.pos (justesenDeg s))⟩ *
          (u : BinaryField (justesenDeg s)) ^ (i.val / justesenDeg s + half.val)) bit := by
  rfl

/-- `sampleCode (justesenRawSample s)` equals the Justesen encoding of the Reed-Solomon codeword
formed by grouping `v` into `b`-bit field elements. -/
private theorem sampleCode_justesenRawSample (s : ℕ) (v : BitString (justesenDim s)) :
    sampleCode (justesenRawSample s) v =
      justesen (BinaryField.equivBits (justesenDeg_ne_zero s))
        (reedSolomonEncode (fun u : (BinaryField (justesenDeg s))ˣ => (u : BinaryField _))
          (justesenOuterDim s)
          (fun j => (BinaryField.equivBits (justesenDeg_ne_zero s)).symm
            fun t => v (finProdFinEquiv (j, t)))) := by
  have hb := justesenDeg_ne_zero s
  funext ⟨u, half, bit⟩
  have hterm (j : Fin (justesenOuterDim s)) (t : Fin (justesenDeg s)) :
      v (finProdFinEquiv (j, t)) *
        BinaryField.equivBits hb
          (BinaryField.basis hb t * (u : BinaryField (justesenDeg s)) ^ ((j : ℕ) + (half : ℕ)))
          bit =
      BinaryField.equivBits hb
        ((bitEquiv.symm (v (finProdFinEquiv (j, t))) • BinaryField.basis hb t) *
          (u : BinaryField (justesenDeg s)) ^ ((j : ℕ) + (half : ℕ))) bit := by
    cases v (finProdFinEquiv (j, t))
    · simp only [bitEquiv_symm_false, zero_smul, zero_mul, map_zero, Pi.zero_apply]
      rfl
    · simp only [bitEquiv_symm_true, one_smul]
      rfl
  have hdot :
      sampleCode (justesenRawSample s) v (u, half, bit) =
        BinaryField.equivBits hb (∑ j : Fin (justesenOuterDim s),
          ((BinaryField.equivBits hb).symm fun t => v (finProdFinEquiv (j, t))) *
            (u : BinaryField (justesenDeg s)) ^ ((j : ℕ) + (half : ℕ))) bit := by
    rw [sampleCode_apply, dotProduct]
    change ∑ i : Fin (justesenOuterDim s * justesenDeg s),
        v i * justesenRawSample s (u, half, bit) i = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [justesenRawSample, Equiv.symm_apply_apply]
    simp_rw [hterm, ← Finset.sum_apply bit, ← map_sum, ← Finset.sum_mul,
      ← BinaryField.equivBits_symm_apply]
  have hhalf :
      (∑ j : Fin (justesenOuterDim s),
          ((BinaryField.equivBits hb).symm fun t => v (finProdFinEquiv (j, t))) *
            (u : BinaryField (justesenDeg s)) ^ ((j : ℕ) + (half : ℕ))) =
        if half = 0 then
          ∑ j : Fin (justesenOuterDim s),
            ((BinaryField.equivBits hb).symm fun t => v (finProdFinEquiv (j, t))) *
              (u : BinaryField (justesenDeg s)) ^ (j : ℕ)
        else
          (u : BinaryField (justesenDeg s)) * ∑ j : Fin (justesenOuterDim s),
            ((BinaryField.equivBits hb).symm fun t => v (finProdFinEquiv (j, t))) *
              (u : BinaryField (justesenDeg s)) ^ (j : ℕ) := by
    fin_cases half
    · simp only [Fin.zero_eta, add_zero, ↓reduceIte]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, pow_succ, mul_sum]
      exact sum_congr rfl fun j _ => by ring
  rw [hdot, hhalf, justesen, concat_apply, wozencraft, reedSolomonEncode_eval_eq_sum]

/-- `sampleCode (justesenRawSample s)` is injective. -/
private theorem sampleCode_justesenRawSample_injective (s : ℕ) :
    Function.Injective (sampleCode (justesenRawSample s)) := by
  have hb := justesenDeg_ne_zero s
  have hK : justesenOuterDim s ≤ Fintype.card (BinaryField (justesenDeg s))ˣ := by
    rw [Fintype.card_units, BinaryField.card hb, two_pow_justesenDeg_eq]
    have := Nat.two_pow_pos (justesenDeg s - 1)
    change justesenOuterDim s ≤ 2 * justesenOuterDim s - 1
    omega
  have hrs : Function.Injective
      (reedSolomonEncode (fun u : (BinaryField (justesenDeg s))ˣ =>
        (u : BinaryField (justesenDeg s))) (justesenOuterDim s)) :=
    Function.HasLeftInverse.injective
      ⟨fun w => reedSolomonErasureDecode
        (fun u : (BinaryField (justesenDeg s))ˣ => (u : BinaryField (justesenDeg s)))
        (justesenOuterDim s) univ fun i => w i.val,
        reedSolomonErasureDecode_reedSolomonEncode_eq
          (α := fun u : (BinaryField (justesenDeg s))ˣ => (u : BinaryField (justesenDeg s)))
          Units.val_injective.injOn (by simpa only [card_univ] using hK)⟩
  intro v₁ v₂ h
  rw [sampleCode_justesenRawSample, sampleCode_justesenRawSample] at h
  have hmsg := hrs (justesen_injective (BinaryField.equivBits hb) h)
  funext i
  have hi := Equiv.apply_symm_apply finProdFinEquiv i
  have hj := congrFun
    (congrArg (BinaryField.equivBits hb) (congrFun hmsg (finProdFinEquiv.symm i).1))
    (finProdFinEquiv.symm i).2
  simpa only [AddEquiv.apply_symm_apply, Prod.mk.eta, hi] using hj

/-- The zero-padded Justesen sample space at scale `s` is `(127 / 128)`-biased. -/
private theorem isSmallBias_zeroPadSample_justesenRawSample (s : ℕ) :
    IsSmallBias (127 / 128 : ℝ)
      ((PMF.uniformOfFintype _).map (zeroPadSample (justesenRawSample s))) := by
  have hb := justesenDeg_ne_zero s
  have hmin :
      (Fintype.card ((BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s))) : ℕ∞) ≤
        128 * minDist (justesenCode (BinaryField.equivBits hb) (justesenOuterDim s)) :=
    card_le_mul_minDist_justesenCode (Nat.succ_pos s) (BinaryField.equivBits hb)
  have hdist : ∀ v : BitString (justesenDim s), v ≠ 0 →
      (1 / 128 : ℝ) *
        Fintype.card ((BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s))) ≤
        hammingNorm (sampleCode (justesenRawSample s) v) := by
    intro v hv
    have hmem (w : BitString (justesenDim s)) : sampleCode (justesenRawSample s) w ∈
        justesenCode (BinaryField.equivBits hb) (justesenOuterDim s) :=
      sampleCode_justesenRawSample s w ▸ ⟨_, reedSolomonEncode_mem _ _ _, rfl⟩
    have hle : minDist (justesenCode (BinaryField.equivBits hb) (justesenOuterDim s)) ≤
        hammingNorm (sampleCode (justesenRawSample s) v) := by
      simpa only [map_zero, hammingDist_zero_right] using
        minDist_le_hammingDist (hmem v) (hmem 0) fun h =>
          hv (sampleCode_justesenRawSample_injective s h)
    have hnat : Fintype.card ((BinaryField (justesenDeg s))ˣ × (Fin 2 × Fin (justesenDeg s))) ≤
        128 * hammingNorm (sampleCode (justesenRawSample s) v) := by
      have hmul := hmin.trans (mul_le_mul_right hle 128)
      rwa [← Nat.cast_ofNat (n := 128), ← Nat.cast_mul, Nat.cast_le] at hmul
    cast_linarith [hnat]
  simpa only [show (1 - (1 / 128 : ℝ)) = 127 / 128 by norm_num] using
    isSmallBias_zeroPadSample_of_le_hammingNorm hdist

/-- **Linear-size constant-bias Justesen starter** (bias and support-size construction matching
[Ta-Shma, Lemma 7, p. 10 and Section 8.2, p. 30][TaShma2017]): for every `k : ℕ`, produces a
`noncomputable` mathematical sample space of size `justesenStarterSize k` (`≤ 2 ^ 22 * k` for
`k ≥ 1`) over `BitString k` with bias at most `127 / 128`. Polynomial-time constructibility
([Ta-Shma, Definition 5, p. 9][TaShma2017]) is not certified here. -/
noncomputable def justesenStarter (k : ℕ) (idx : Fin (justesenStarterSize k)) : BitString k :=
  fun i =>
    zeroPadSample (justesenRawSample (justesenScale k)) (justesenSeedEquiv (justesenScale k) idx)
      (Fin.castLE (le_justesenDim_justesenScale k) i)

/-- Unfolding formula for `justesenStarter`. -/
@[simp, scoped grind =]
theorem justesenStarter_apply (k : ℕ) (idx : Fin (justesenStarterSize k)) (i : Fin k) :
    justesenStarter k idx i =
      zeroPadSample (justesenRawSample (justesenScale k))
        (justesenSeedEquiv (justesenScale k) idx)
        (Fin.castLE (le_justesenDim_justesenScale k) i) := by rfl

/-- **`justesenStarter k` is `(127 / 128)`-biased** for every `k : ℕ`. -/
theorem isSmallBias_justesenStarter (k : ℕ) :
    IsSmallBias (127 / 128 : ℝ)
      ((PMF.uniformOfFintype (Fin (justesenStarterSize k))).map (justesenStarter k)) := by
  have hlaw :
      (PMF.uniformOfFintype (Fin (justesenStarterSize k))).map (justesenStarter k) =
        ((PMF.uniformOfFintype _).map (zeroPadSample (justesenRawSample (justesenScale k)))).map
          fun x => x ∘ (Fin.castLEEmb (le_justesenDim_justesenScale k)) := by
    rw [PMF.map_comp]
    relabel_uniform (justesenSeedEquiv (justesenScale k))
  rw [hlaw]
  exact (isSmallBias_zeroPadSample_justesenRawSample (justesenScale k)).map_comp_embedding
    (Fin.castLEEmb (le_justesenDim_justesenScale k))

end JustesenStarter

section ModularPadding

variable {ι : Type*}

/-- Modular repetition alignment: wraps `Z : Fin n → ι → Bool` around `Fin N₁` by
`i ↦ Z (i % n)`. Eliminates prime-density vertex matching for all `n ≥ 1`. -/
@[expose]
def modPadSample {n : ℕ} [NeZero n] (N₁ : ℕ) (Z : Fin n → ι → Bool) (i : Fin N₁) : ι → Bool :=
  Z ⟨i.val % n, Nat.mod_lt i.val (NeZero.pos n)⟩

/-- Evaluation formula for `modPadSample`. -/
@[simp, scoped grind =]
theorem modPadSample_apply {n : ℕ} [NeZero n] (N₁ : ℕ) (Z : Fin n → ι → Bool) (i : Fin N₁) :
    modPadSample N₁ Z i = Z ⟨i.val % n, Nat.mod_lt i.val (NeZero.pos n)⟩ :=
  rfl

/-- Splitting `∑ i : Fin N₁, f (i % n)` into `N₁ / n` complete cycles plus `N₁ % n` tail terms. -/
private theorem sum_comp_mod_eq {n : ℕ} [NeZero n] (N₁ : ℕ) (f : Fin n → ℝ) :
    ∑ i : Fin N₁, f ⟨i.val % n, Nat.mod_lt i.val (NeZero.pos n)⟩ =
      ((N₁ / n : ℕ) : ℝ) * (∑ j : Fin n, f j) +
        ∑ j : Fin (N₁ % n), f ⟨j.val, j.isLt.trans (Nat.mod_lt N₁ (NeZero.pos n))⟩ := by
  have hdiv : (N₁ / n) * n + N₁ % n = N₁ := by
    simpa only [mul_comm] using Nat.div_add_mod N₁ n
  let e : Fin ((N₁ / n) * n) ⊕ Fin (N₁ % n) ≃ Fin N₁ := finSumFinEquiv.trans (finCongr hdiv)
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hleft (a : Fin (N₁ / n)) (b : Fin n) :
        f ⟨(e (Sum.inl (finProdFinEquiv (a, b)))).val % n,
          Nat.mod_lt _ (NeZero.pos n)⟩ = f b := by
      congr 1
      apply Fin.ext
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    simp only [hleft, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    apply Fin.ext
    have hj : j.val < n := j.isLt.trans (Nat.mod_lt N₁ (NeZero.pos n))
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Exact remainder bound on the bias of `modPadSample N₁ Z`: wrapping `Z` onto `Fin N₁`
perturbs the magnitude of the bias at every `S` by at most `(N₁ % n) / N₁`. -/
theorem abs_bias_modPadSample_le [Fintype ι] [DecidableEq ι] {n N₁ : ℕ} [NeZero n] [NeZero N₁]
    (Z : Fin n → ι → Bool) (S : Finset ι) :
    |bias ((PMF.uniformOfFintype (Fin N₁)).map (modPadSample N₁ Z)) S| ≤
      |bias ((PMF.uniformOfFintype (Fin n)).map Z) S| + ((N₁ % n : ℕ) : ℝ) / N₁ := by
  have hN₁ : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hqn : ((N₁ / n : ℕ) : ℝ) * n ≤ N₁ := by exact_mod_cast Nat.div_mul_le_self N₁ n
  have hZ :
      ∑ j : Fin n, chi ℝ S (Z j) = (n : ℝ) * bias ((PMF.uniformOfFintype (Fin n)).map Z) S := by
    rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  have hrem :
      |∑ j : Fin (N₁ % n), chi ℝ S (Z ⟨j.val, j.isLt.trans (Nat.mod_lt N₁ (NeZero.pos n))⟩)| ≤
        ((N₁ % n : ℕ) : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_chi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, le_rfl]
  rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [modPadSample_apply]
  rw [sum_comp_mod_eq N₁ (fun j => chi ℝ S (Z j)), hZ, abs_div, abs_of_pos hN₁, div_le_iff₀ hN₁]
  have hmul :
      |((N₁ / n : ℕ) : ℝ) * ((n : ℝ) * bias ((PMF.uniformOfFintype (Fin n)).map Z) S)| ≤
        N₁ * |bias ((PMF.uniformOfFintype (Fin n)).map Z) S| := by
    rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hqn (abs_nonneg _)
  have htri := abs_add_le
    (((N₁ / n : ℕ) : ℝ) * ((n : ℝ) * bias ((PMF.uniformOfFintype (Fin n)).map Z) S))
    (∑ j : Fin (N₁ % n), chi ℝ S (Z ⟨j.val, j.isLt.trans (Nat.mod_lt N₁ (NeZero.pos n))⟩))
  rw [add_mul, div_mul_cancel₀ _ hN₁.ne']
  linarith

/-- Modular alignment onto `Fin N₁` adds at most `(N₁ % n) / N₁` to the bias. -/
theorem isSmallBias_modPadSample [Fintype ι] [DecidableEq ι] {n N₁ : ℕ} [NeZero n] [NeZero N₁]
    {Z : Fin n → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype (Fin n)).map Z)) :
    IsSmallBias (ε₀ + ((N₁ % n : ℕ) : ℝ) / N₁)
      ((PMF.uniformOfFintype (Fin N₁)).map (modPadSample N₁ Z)) := fun S hS =>
  (abs_bias_modPadSample_le Z S).trans (add_le_add_left (hZ S hS) _)

/-- Whenever `q * n ≤ N₁` with `0 < q`, modular alignment `modPadSample N₁ Z` is
`(ε₀ + 1 / q)`-biased. -/
theorem isSmallBias_modPadSample_of_mul_le [Fintype ι] [DecidableEq ι] {n N₁ q : ℕ} [NeZero n]
    (hq : 0 < q) (hN₁ : q * n ≤ N₁) [NeZero N₁] {Z : Fin n → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype (Fin n)).map Z)) :
    IsSmallBias (ε₀ + 1 / (q : ℝ))
      ((PMF.uniformOfFintype (Fin N₁)).map (modPadSample N₁ Z)) := by
  refine (isSmallBias_modPadSample hZ).mono ?_
  have hN₁pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdiv : ((N₁ % n : ℕ) : ℝ) / N₁ ≤ 1 / (q : ℝ) := by
    rw [div_le_div_iff₀ hN₁pos hqpos, one_mul]
    cast_nlinarith [Nat.mod_lt N₁ (NeZero.pos n), hN₁]
  linarith

/-- Grid side `⌈√(q * n)⌉ = Nat.sqrt (q * n - 1) + 1` for aligning a size-`n` starter onto a
square torus `ZMod m × ZMod m` with at least `q` full repetitions. -/
@[expose] def modPadGridSide (q n : ℕ) : ℕ := Nat.sqrt (q * n - 1) + 1

/-- `modPadGridSide q n` is always positive. -/
theorem modPadGridSide_pos (q n : ℕ) : 0 < modPadGridSide q n :=
  Nat.succ_pos _

scoped grind_pattern modPadGridSide_pos => modPadGridSide q n

/-- `modPadGridSide q n` is always nonzero as a typeclass instance. -/
instance (q n : ℕ) : NeZero (modPadGridSide q n) :=
  ⟨(modPadGridSide_pos q n).ne'⟩

/-- `modPadGridSide q n ^ 2` covers at least `q * n` vertices. -/
theorem mul_le_modPadGridSide_sq (q n : ℕ) :
    q * n ≤ modPadGridSide q n * modPadGridSide q n := by
  have hlt : q * n - 1 < (Nat.sqrt (q * n - 1) + 1) * (Nat.sqrt (q * n - 1) + 1) := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (q * n - 1)
  simp only [modPadGridSide]
  omega

/-- `modPadGridSide q n ^ 2` is at most `2 * q * n` whenever `q, n > 0`. -/
theorem modPadGridSide_sq_le_two_mul {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    modPadGridSide q n * modPadGridSide q n ≤ 2 * q * n := by
  have hsub : q * n - 1 + 1 = q * n := Nat.sub_add_cancel (Nat.mul_pos hq hn)
  set a := Nat.sqrt (q * n - 1)
  have ha : a * a ≤ q * n - 1 := Nat.sqrt_le (q * n - 1)
  have h2a : 2 * a ≤ a * a + 1 := by
    cases a with
    | zero => omega
    | succ b => nlinarith
  simp only [modPadGridSide]
  nlinarith

/-- Bijection between `ZMod m × ZMod m` and `Fin (m * m)` for `m ≠ 0`. -/
@[expose]
def zmodProdEquivFin (m : ℕ) [NeZero m] : ZMod m × ZMod m ≃ Fin (m * m) :=
  (Equiv.prodCongr (ZMod.finEquiv m).toEquiv.symm (ZMod.finEquiv m).toEquiv.symm).trans
    finProdFinEquiv

/-- Value formula for `zmodProdEquivFin`. -/
@[simp, scoped grind =]
theorem val_zmodProdEquivFin (m : ℕ) [NeZero m] (v : ZMod m × ZMod m) :
    (zmodProdEquivFin m v).val = v.1.val * m + v.2.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change (finProdFinEquiv (v.1, v.2)).val = _
    rw [finProdFinEquiv_apply_val]
    simp only [ZMod.val]
    ring

/-- Modular alignment of `Z : Fin n → ι → Bool` onto the square torus
`ZMod (modPadGridSide q n) × ZMod (modPadGridSide q n)` of `gabberGalil`. -/
@[expose]
def modPadGridSample {n : ℕ} [NeZero n] (q : ℕ) (Z : Fin n → ι → Bool)
    (v : ZMod (modPadGridSide q n) × ZMod (modPadGridSide q n)) : ι → Bool :=
  modPadSample (modPadGridSide q n * modPadGridSide q n) Z
    (zmodProdEquivFin (modPadGridSide q n) v)

/-- Evaluation formula for `modPadGridSample`. -/
@[simp, scoped grind =]
theorem modPadGridSample_apply {n : ℕ} [NeZero n] (q : ℕ) (Z : Fin n → ι → Bool)
    (v : ZMod (modPadGridSide q n) × ZMod (modPadGridSide q n)) :
    modPadGridSample q Z v =
      Z ⟨(v.1.val * modPadGridSide q n + v.2.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  simp only [modPadGridSample, modPadSample_apply, val_zmodProdEquivFin]

/-- `modPadGridSample q Z` is `(ε₀ + 1 / q)`-biased for every `q > 0` and `n ≠ 0`. -/
theorem isSmallBias_modPadGridSample [Fintype ι] [DecidableEq ι] {n q : ℕ} [NeZero n]
    (hq : 0 < q) {Z : Fin n → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype (Fin n)).map Z)) :
    IsSmallBias (ε₀ + 1 / (q : ℝ))
      ((PMF.uniformOfFintype (ZMod (modPadGridSide q n) × ZMod (modPadGridSide q n))).map
        (modPadGridSample q Z)) := by
  have hlaw :
      (PMF.uniformOfFintype (ZMod (modPadGridSide q n) × ZMod (modPadGridSide q n))).map
          (modPadGridSample q Z) =
        (PMF.uniformOfFintype (Fin (modPadGridSide q n * modPadGridSide q n))).map
          (modPadSample (modPadGridSide q n * modPadGridSide q n) Z) := by
    relabel_uniform (zmodProdEquivFin (modPadGridSide q n))
  rw [hlaw]
  exact isSmallBias_modPadSample_of_mul_le hq (mul_le_modPadGridSide_sq q n) hZ

end ModularPadding

section TrinomialInnerCayley

/-- `noncomputable` AGHP powering sample space over `TrinomialField u` of degree
`d_T = 2 * 3 ^ u`: stretches `2 * d_T` uniform bits to `n` bits with bias at most
`(n - 1) / 2 ^ d_T` (polynomial-time computability is not certified here). -/
noncomputable def trinomialPowering (u n : ℕ) (seed : BitString (2 * (2 * 3 ^ u))) :
    BitString n :=
  poweringBits (TrinomialField.equivBits u) n seed

/-- Unfolding formula for `trinomialPowering`. -/
@[simp, scoped grind =]
theorem trinomialPowering_eq (u n : ℕ) (seed : BitString (2 * (2 * 3 ^ u))) :
    trinomialPowering u n seed = poweringBits (TrinomialField.equivBits u) n seed := by rfl

/-- `trinomialPowering u n` is `((n - 1) / 2 ^ (2 * 3 ^ u))`-biased. -/
theorem isSmallBias_trinomialPowering (u n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ (2 * 3 ^ u))
      ((PMF.uniformOfFintype (BitString (2 * (2 * 3 ^ u)))).map (trinomialPowering u n)) :=
  isSmallBias_poweringBits (TrinomialField.equivBits u) n

/-- **`TrinomialField` AGHP inner Cayley expander** on `Fin s → BitString m` of degree
`2 ^ (2 * (2 * 3 ^ u))`, obtained by reindexing `cubeCayley` along `BitString.blocksEquiv`
(`noncomputable` mathematical construction; polynomial-time computability is not certified
here). -/
noncomputable def trinomialInnerCayley (u s m : ℕ) :
    RotationMap (Fin s → BitString m) (Fin (2 ^ (2 * (2 * 3 ^ u)))) :=
  (cubeCayley fun d =>
    trinomialPowering u (s * m) ((BitString.equivFin (2 * (2 * 3 ^ u))).symm d)).reindex
    blocksEquiv

/-- Each step `d` of `trinomialInnerCayley u s m` shifts coordinate `r` of `a` by the `r`-th
`m`-bit block of `trinomialPowering u (s * m)`, independently of all other coordinates. -/
@[simp, scoped grind =]
theorem neighbor_trinomialInnerCayley (u s m : ℕ) (a : Fin s → BitString m)
    (d : Fin (2 ^ (2 * (2 * 3 ^ u)))) (r : Fin s) :
    (trinomialInnerCayley u s m).neighbor a d r =
      a r + block (trinomialPowering u (s * m)
        ((BitString.equivFin (2 * (2 * 3 ^ u))).symm d)) r := by
  funext j
  change (blocksEquiv.symm a +
    trinomialPowering u (s * m) ((BitString.equivFin (2 * (2 * 3 ^ u))).symm d))
      (finProdFinEquiv (r, j)) = _
  simp only [Pi.add_apply, blocksEquiv_symm_apply, Equiv.symm_apply_apply, block_apply]

/-- `trinomialInnerCayley u s m` is locally invertible with trivial inversion `id`. -/
theorem hasLocalInversion_trinomialInnerCayley (u s m : ℕ) :
    (trinomialInnerCayley u s m).HasLocalInversion id :=
  HasLocalInversion.reindex ((hasLocalInversion_iff _ _).mpr ⟨fun _ => rfl, fun _ _ => rfl⟩) _

/-- **Spectral expansion of `trinomialInnerCayley u s m`**: bounded by
`(s * m - 1) / 2 ^ (2 * 3 ^ u)`. -/
theorem spectralExpansion_trinomialInnerCayley_le (u s m : ℕ) :
    (trinomialInnerCayley u s m).spectralExpansion ≤
      ((s * m - 1 : ℕ) : ℝ) / 2 ^ (2 * 3 ^ u) := by
  rw [trinomialInnerCayley, spectralExpansion_reindex]
  refine spectralExpansion_cubeCayley_le _ (by positivity) ?_
  have hlaw :
      (PMF.uniformOfFintype (Fin (2 ^ (2 * (2 * 3 ^ u))))).map
          (fun d => trinomialPowering u (s * m) ((BitString.equivFin (2 * (2 * 3 ^ u))).symm d)) =
        (PMF.uniformOfFintype (BitString (2 * (2 * 3 ^ u)))).map
          (trinomialPowering u (s * m)) := by
    relabel_uniform (BitString.equivFin (2 * (2 * 3 ^ u))).symm
  rw [hlaw]
  exact isSmallBias_trinomialPowering u (s * m)

/-- Every step of `trinomialInnerCayley u s m` acts coordinatewise by a bijection on `BitString m`,
matching `HasCoordwiseSteps` for `ζ = 0` subinterval pseudorandomness in `SWideReplacement`. -/
theorem exists_coordPerm_trinomialInnerCayley (u s m : ℕ) :
    ∀ (d : Fin (2 ^ (2 * (2 * 3 ^ u)))) (r : Fin s),
      ∃ σ : Equiv.Perm (BitString m),
        ∀ a : Fin s → BitString m, (trinomialInnerCayley u s m).neighbor a d r = σ (a r) :=
  fun d r =>
    ⟨Equiv.addRight (block (trinomialPowering u (s * m)
        ((BitString.equivFin (2 * (2 * 3 ^ u))).symm d)) r),
      fun a => neighbor_trinomialInnerCayley u s m a d r⟩

end TrinomialInnerCayley

section Witnesses

/-- Boundary witness for zero-padding: the constant all-`true` sample space on `Unit → BitString 1`
has bias `-1`, whereas `zeroPadSample` restores exact bias `0`. -/
private example :
    bias ((PMF.uniformOfFintype Unit).map fun _ : Unit => fun _ : Fin 1 => true) {0} = -1 ∧
    IsSmallBias 0 ((PMF.uniformOfFintype (Bool × Unit)).map
      (zeroPadSample fun _ : Unit => fun _ : Fin 1 => true)) := by
  have hraw :
      bias ((PMF.uniformOfFintype Unit).map fun _ : Unit => fun _ : Fin 1 => true) {0} = -1 := by
    rw [bias_uniformOfFintype_map, Fintype.expect_unique]
    simp only [chi, prod_singleton, Bool.toNat_true, pow_one]
  refine ⟨hraw, fun S hS => ?_⟩
  have hSeq : S = {0} := by
    ext i
    rw [Fin.eq_zero i]
    obtain ⟨j, hj⟩ := hS
    rw [Fin.eq_zero j] at hj
    simp only [mem_singleton, hj]
  rw [hSeq, bias_zeroPadSample, hraw]
  norm_num

/-- Non-vacuity witness for `justesenStarter`, `modPadGridSide`, and `trinomialInnerCayley`. -/
private example :
    justesenScale 1 = 0 ∧
    justesenStarterSize 1 ≤ 2 ^ 22 ∧
    modPadGridSide 4 3 = 4 ∧
    (trinomialInnerCayley 1 2 2).spectralExpansion < 1 := by
  refine ⟨by decide, by simpa only [mul_one] using card_justesenStarter_le (k := 1) le_rfl, ?_,
    (spectralExpansion_trinomialInnerCayley_le 1 2 2).trans_lt (by norm_num)⟩
  simp only [modPadGridSide]
  have hsq : Nat.sqrt (4 * 3 - 1) = 3 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega))) (Nat.le_sqrt.mpr (by omega))
  omega

end Witnesses

end Cslib.BitString
