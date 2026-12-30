/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.SpectralLp
import CslibFrontier.Foundations.BooleanAnalysis.SpectrumObstructions
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.FinSucc
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable influences, juntas, and pseudorandomness separations

This module formalizes O'Donnell's Chapter 6 results relating Fourier regularity, small influences,
and small stable influences [O'Donnell, Fact 6.8, Exercises 6.3 and 6.5(a–h)][ODonnell2014]:

* **Expected stable influence of a uniformly random Boolean function** (Fact 6.8): for any
  coordinate `i` and any `δ ≠ 2` (in particular `δ ∈ [0, 1]`),
  `𝔼_{f : (ι → Bool) → Bool} Infᵢ^{(1 - δ)}[f] = (1 - δ / 2) ^ n / (2 - δ)`
  (`BitString.expect_stableInfluence_signVal`), derived from `𝔼_f f̂(S)² = 2⁻ⁿ`
  (`BitString.expect_fourierCoeff_signVal_sq`).
* **Nonconstant `k`-juntas have a notable coordinate** (Exercise 6.3): for every nonconstant
  Boolean function depending on a set `J` of at most `k` coordinates and every `δ ∈ [0, 1]`,
  there is some `i ∈ J` with `Infᵢ^{(1 - δ)}[f] ≥ (1 / 2 - δ / 2) ^ (k - 1) / k`
  (`BitString.exists_stableInfluence_ge_of_dependsOn`).
* **Pseudorandomness comparisons and separations** (Exercise 6.5(a–h)):
  - (a) `ε`-small influences imply `√ε`-regularity
    (`BitString.isFourierRegular_sqrt_of_influence_le`).
  - (b) For every positive even `n = 2 m`, the inner product `IP_{2m}` is `2⁻ᵐ`-regular yet has
    coordinate `0` with influence `1 / 2`, so it fails to have `ε`-small influences for any
    `ε < 1 / 2` (`BitString.exists_isFourierRegular_two_pow_neg_not_influence_le`).
  - (c) On any nonempty cube, the full parity `χ_univ` has `((1 - δ) ^ (n - 1), δ)`-small stable
    influences yet is not `ε`-regular for any `ε < 1`
    (`BitString.exists_stableInfluence_le_not_isFourierRegular`).
  - (d–e) For `f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})`, `Inf₀^{(1 - δ)}[f] = Stab_{1 - δ}[Maj]`
    (`BitString.stableInfluence_zero_xor_majority`), which is at least `1 - √δ` for `δ ∈ [0, 1]`
    (`BitString.one_sub_sqrt_le_stableInfluence_zero_xor_majority`), while `f` is
    `1 / √(2 m + 1)`-regular (`BitString.isFourierRegular_xor_majority`).
  - (f) `(ε, δ)`-small stable influences (`0 ≤ δ < 1`) imply `(√(ε / (1 - δ) ^ (k - 1)), k)`-
    regularity (`BitString.isKWiseFourierRegular_sqrt_div_of_stableInfluence_le`).
  - (g) `(ε, 1)`-small stable influences are equivalent to `(√ε, 1)`-regularity for `0 ≤ ε`
    (`BitString.forall_stableInfluence_zero_le_iff_isKWiseFourierRegular_sqrt`).
  - (h) A monotone Boolean function that is `(ε, 1)`-regular is both `ε`-regular and has `ε`-small
    influences (`BitString.isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le`,
    `BitString.influence_le_of_monotone_of_abs_fourierCoeff_singleton_le`).

## Main results

* `Cslib.BitString.expect_stableInfluence_signVal`: Fact 6.8.
* `Cslib.BitString.exists_stableInfluence_ge_of_dependsOn`: Exercise 6.3.
* `Cslib.BitString.isFourierRegular_sqrt_of_influence_le`: Exercise 6.5(a).
* `Cslib.BitString.exists_isFourierRegular_two_pow_neg_not_influence_le`: Exercise 6.5(b).
* `Cslib.BitString.exists_stableInfluence_le_not_isFourierRegular`: Exercise 6.5(c).
* `Cslib.BitString.stableInfluence_zero_xor_majority`,
  `Cslib.BitString.one_sub_sqrt_le_stableInfluence_zero_xor_majority`: Exercise 6.5(d).
* `Cslib.BitString.isFourierRegular_xor_majority`: Exercise 6.5(e).
* `Cslib.BitString.isKWiseFourierRegular_sqrt_div_of_stableInfluence_le`: Exercise 6.5(f).
* `Cslib.BitString.forall_stableInfluence_zero_le_iff_isKWiseFourierRegular_sqrt`: Exercise 6.5(g).
* `Cslib.BitString.isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le`,
  `Cslib.BitString.influence_le_of_monotone_of_abs_fourierCoeff_singleton_le`: Exercise 6.5(h).

## Usage

Open `Cslib.BitString`. In Exercise 6.3, a `k`-junta is expressed with Mathlib's
`Function.DependsOn f (J : Set ι)` and `#J ≤ k`, matching `FriedgutJunta`. In Exercise 6.5(b) and
6.5(c), positivity of the dimension (`0 < m`, `Nonempty ι`) is required because on the empty cube
every function has vacuously `ε`-small influences and is `0`-regular. In Exercise 6.5(d–e),
`x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` is realized as the Boolean function
`fun x => x 0 ^^ majority (2 * m + 1) (Fin.tail x)` on `Fin (2 * m + 2) → Bool`, whose sign value
is `signVal (x 0) * signVal (majority (2 * m + 1) (Fin.tail x))`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.1 and §6.6, pp. 145–146,
  163–164.
-/

public section

namespace Cslib.BitString

open Finset Function Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fact 6.8: Expected stable influence of a random Boolean function -/

/-- The subsets of `ι` avoiding `i` are the subsets of `univ.erase i`. -/
private theorem filter_notMem_eq_powerset_erase (i : ι) :
    (univ.filter fun T : Finset ι => i ∉ T) = (univ.erase i).powerset := by
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_erase, subset_univ]

/-- **Expected stable influence of a random Boolean function**
[O'Donnell, Fact 6.8][ODonnell2014]: for a uniformly random Boolean function
`f : (ι → Bool) → Bool`, any coordinate `i : ι`, and any `δ ≠ 2` (in particular `δ ∈ [0, 1]`),
`𝔼_f Infᵢ^{(1 - δ)}[f] = (1 - δ / 2) ^ n / (2 - δ)`. -/
theorem expect_stableInfluence_signVal {δ : ℝ} (hδ : δ ≠ 2) (i : ι) :
    𝔼 f : (ι → Bool) → Bool, stableInfluence (1 - δ) i (fun x => signVal (f x)) =
      (1 - δ / 2) ^ Fintype.card ι / (2 - δ) := by
  simp_rw [stableInfluence_eq_sum]
  rw [expect_sum_comm]
  simp_rw [← mul_expect, expect_fourierCoeff_signVal_sq, inv_pow, ← one_div]
  have hbij : ∑ S with i ∈ S, (1 - δ) ^ (#S - 1) * (1 / (2 : ℝ) ^ Fintype.card ι) =
      (∑ T ∈ (univ.erase i).powerset, (1 - δ) ^ #T) * (1 / (2 : ℝ) ^ Fintype.card ι) := by
    rw [← sum_mul, sum_filter_mem_eq_sum_filter_notMem i]
    congr 1
    rw [sum_congr rfl fun T hT => by
      rw [card_insert_of_notMem (mem_filter.mp hT).right, Nat.add_sub_cancel],
      filter_notMem_eq_powerset_erase i]
  rw [hbij]
  have hpow : ∑ T ∈ (univ.erase i).powerset, (1 - δ) ^ #T = (2 - δ) ^ (Fintype.card ι - 1) := by
    have hprod := prod_one_add (s := univ.erase i) (f := fun _ : ι => (1 - δ))
    simp only [prod_const, card_erase_of_mem (mem_univ i), card_univ] at hprod
    rw [← hprod, show (1 : ℝ) + (1 - δ) = 2 - δ by ring]
  rw [hpow]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hsub : 2 - δ ≠ 0 := sub_ne_zero.2 hδ.symm
  have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hpow_card : (2 - δ) ^ Fintype.card ι = (2 - δ) ^ (Fintype.card ι - 1) * (2 - δ) := by
    rw [← pow_succ, show Fintype.card ι - 1 + 1 = Fintype.card ι by omega]
  rw [show (1 - δ / 2 : ℝ) = (2 - δ) / 2 by ring, div_pow, hpow_card]
  field_simp

/-! ### Exercise 6.3: Nonconstant `k`-juntas have a notable coordinate -/

/-- A nonconstant Boolean function on a finite cube `α` has variance at least
`(1 / 2) ^ (card α - 1)`. -/
private theorem variance_ge_of_nonconst {α : Type*} [Fintype α] [DecidableEq α]
    {g : (α → Bool) → Bool} (hnc : ∃ a b, g a ≠ g b) :
    (1 / 2 : ℝ) ^ (Fintype.card α - 1) ≤ 1 - (𝔼 a : α → Bool, signVal (g a)) ^ 2 := by
  obtain ⟨a₀, b₀, hab⟩ := hnc
  have hpos_card : 1 ≤ Fintype.card α := by
    by_contra h
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 (by omega)
    exact hab (congrArg g (Subsingleton.elim a₀ b₀))
  have hdist (c : Bool) : (1 : ℝ) ≤ hammingDist g (fun _ => c) := by
    exact_mod_cast Nat.succ_le_of_lt (hammingDist_pos.2 fun h => by
      have ha : g a₀ = c := congrFun h a₀
      have hb : g b₀ = c := congrFun h b₀
      exact hab (ha.trans hb.symm))
  have hmin : (1 : ℝ) / (2 : ℝ) ^ Fintype.card α ≤
      min ((hammingDist g (fun _ => false) : ℝ) / 2 ^ Fintype.card α)
        (hammingDist g (fun _ => true) / 2 ^ Fintype.card α) :=
    le_min (div_le_div_of_nonneg_right (hdist false) (by positivity))
      (div_le_div_of_nonneg_right (hdist true) (by positivity))
  have hlhs : (1 / 2 : ℝ) ^ (Fintype.card α - 1) = 2 * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card α) := by
    have h2pow : (2 : ℝ) ^ Fintype.card α = 2 * (2 : ℝ) ^ (Fintype.card α - 1) := by
      conv_lhs => rw [show Fintype.card α = (Fintype.card α - 1) + 1 by omega, pow_succ']
    rw [one_div_pow, h2pow]
    field_simp
  rw [hlhs, ← expect_sub_expect_sq_signVal]
  exact (mul_le_mul_of_nonneg_left hmin (by norm_num)).trans
    (two_mul_min_le_expect_sub_expect_sq_signVal g)

/-- **Nonconstant `k`-juntas have a notable coordinate**
[O'Donnell, Exercise 6.3][ODonnell2014]: if `f : (ι → Bool) → Bool` is nonconstant and depends on
a set `J` of at most `k` coordinates, then for every `δ ∈ [0, 1]` there exists `i ∈ J` with
`Infᵢ^{(1 - δ)}[f] ≥ (1 / 2 - δ / 2) ^ (k - 1) / k`. -/
theorem exists_stableInfluence_ge_of_dependsOn {f : (ι → Bool) → Bool} {J : Finset ι} {k : ℕ}
    (hdep : DependsOn f (J : Set ι)) (hJk : #J ≤ k) (hnc : ∃ x y, f x ≠ f y)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∃ i ∈ J,
      (1 / 2 - δ / 2) ^ (k - 1) / k ≤ stableInfluence (1 - δ) i (fun x => signVal (f x)) := by
  let F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hdepF : DependsOn F (J : Set ι) := fun x y hxy => congrArg signVal (hdep hxy)
  have hJne : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (hdep fun i hi => by simp [h] at hi)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (card_pos.2 hJne).trans_le hJk
  have hsumJ : ∑ i ∈ J, stableInfluence (1 - δ) i F =
      ∑ S, (#S : ℝ) * (1 - δ) ^ (#S - 1) * fourierCoeff F S ^ 2 := by
    rw [sum_subset (subset_univ J) fun i _ hi => by
      rw [stableInfluence_eq_sum]
      refine sum_eq_zero fun S hS => ?_
      rw [fourierCoeff_eq_zero_of_dependsOn hdepF fun hsub => hi (hsub (mem_filter.1 hS).right)]
      ring, ← totalStableInfluence_eq_sum_stableInfluence, totalStableInfluence_eq_sum]
  have hvar : (1 / 2 : ℝ) ^ (k - 1) ≤ 𝔼 x, (F x - 𝔼 y, F y) ^ 2 := by
    let g : (J → Bool) → Bool := fun a => f fun i => if hi : i ∈ J then a ⟨i, hi⟩ else false
    have hfg (x : ι → Bool) : f x = g fun i => x i.val := hdep fun i hi => by
      have hiJ : i ∈ J := hi
      simp [hiJ]
    rw [show 𝔼 x, (F x - 𝔼 y, F y) ^ 2 = 1 - (𝔼 x, signVal (f x)) ^ 2 from
      expect_sub_expect_sq_signVal f]
    simp_rw [hfg]
    rw [Fintype.expect_restrict_coordinates (p := fun i => i ∈ J) (fun a => signVal (g a))]
    obtain ⟨x, y, hxy⟩ := hnc
    have hncJ : ∃ a b : J → Bool, g a ≠ g b :=
      ⟨fun i => x i.val, fun i => y i.val, fun h => hxy ((hfg x).trans (h.trans (hfg y).symm))⟩
    have h1 := variance_ge_of_nonconst hncJ
    rw [Fintype.card_coe] at h1
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show #J - 1 ≤ k - 1 by omega)).trans ?_
    convert h1
  have htotal : (1 / 2 - δ / 2) ^ (k - 1) ≤ ∑ i ∈ J, stableInfluence (1 - δ) i F := by
    rw [hsumJ]
    calc (1 / 2 - δ / 2) ^ (k - 1)
        = (1 - δ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k - 1) := by
          rw [show (1 / 2 - δ / 2 : ℝ) = (1 - δ) * (1 / 2) by ring, mul_pow]
      _ ≤ (1 - δ) ^ (k - 1) * 𝔼 x, (F x - 𝔼 y, F y) ^ 2 :=
          mul_le_mul_of_nonneg_left hvar (pow_nonneg (by linarith) _)
      _ ≤ ∑ S, (#S : ℝ) * (1 - δ) ^ (#S - 1) * fourierCoeff F S ^ 2 := by
          rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, mul_sum, sum_filter]
          refine sum_le_sum fun S _ => ?_
          by_cases hS : S = ∅
          · simp [hS]
          · simp only [hS, ne_eq, not_false_eq_true, ↓reduceIte]
            by_cases hsub : S ⊆ J
            · have hS1 : (1 : ℝ) ≤ (#S : ℝ) := by
                exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hS)
              have hSk : #S ≤ k := (card_le_card hsub).trans hJk
              have hpow : (1 - δ) ^ (k - 1) ≤ (1 - δ) ^ (#S - 1) :=
                pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
              exact mul_le_mul_of_nonneg_right
                (hpow.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hS1)) (sq_nonneg _)
            · rw [fourierCoeff_eq_zero_of_dependsOn hdepF hsub]
              simp
  by_contra! hlt
  have hsum_lt := sum_lt_sum_of_nonempty hJne hlt
  rw [sum_const, nsmul_eq_mul] at hsum_lt
  have hbound : (#J : ℝ) * ((1 / 2 - δ / 2) ^ (k - 1) / k) ≤ (1 / 2 - δ / 2) ^ (k - 1) := by
    rw [mul_div_assoc', div_le_iff₀ hk_pos, mul_comm _ (k : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJk)
      (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ / 2) _)
  linarith

/-! ### Exercise 6.5: Regularity, small influences, and small stable influences -/

/-- **Exercise 6.5(a)** [O'Donnell, Exercise 6.5(a)][ODonnell2014]: if `f : (ι → Bool) → ℝ` has
`ε`-small influences, then `f` is `√ε`-regular. -/
theorem isFourierRegular_sqrt_of_influence_le {ε : ℝ} {f : (ι → Bool) → ℝ}
    (hinf : ∀ i, influence i f ≤ ε) : IsFourierRegular (√ε) f := by
  intro S hS
  obtain ⟨i, hi⟩ := hS
  have hsq : fourierCoeff f S ^ 2 ≤ ε := by
    have h1 := pow_mul_fourierCoeff_sq_le_stableInfluence (ρ := 1) zero_le_one hi f
    rw [one_pow, one_mul, stableInfluence_one] at h1
    exact h1.trans (hinf i)
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq

/-- **Exercise 6.5(b)** [O'Donnell, Exercise 6.5(b)][ODonnell2014]: for every positive even
dimension `2 * m`, the inner product `IP_{2m}` is `2⁻ᵐ`-regular yet does not have `ε`-small
influences for any `ε < 1 / 2` (witnessed by coordinate `0`, which has influence `1 / 2`). -/
theorem exists_isFourierRegular_two_pow_neg_not_influence_le {m : ℕ} (hm : 0 < m) :
    ∃ f : BitString (m + m) → Bool,
      IsFourierRegular (1 / (2 : ℝ) ^ m) (fun x => signVal (f x)) ∧
        ∀ ε < 1 / 2, ¬∀ i, influence i (fun x => signVal (f x)) ≤ ε := by
  let f : BitString (m + m) → Bool := fun z => fstBits z ⬝ᵥ sndBits z
  refine ⟨f, ?_, ?_⟩
  · intro S _
    rw [abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
  · intro ε hε hall
    let i0 : Fin (m + m) := ⟨0, by omega⟩
    have hinf : influence i0 (fun z => signVal (f z)) = 1 / 2 := by
      rw [influence_eq_sum_fourierCoeff_sq]
      have hterm : ∀ S : Finset (Fin (m + m)),
          fourierCoeff (fun z => signVal (f z)) S ^ 2 = (1 / (2 : ℝ) ^ m) ^ 2 := fun S => by
        rw [← sq_abs, abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits]
      simp_rw [hterm]
      rw [sum_filter_mem_eq_sum_filter_notMem i0, filter_notMem_eq_powerset_erase i0, sum_const,
        nsmul_eq_mul, card_powerset, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
      have hpow2 : (2 : ℝ) ^ (m + m) = (2 : ℝ) ^ (m + m - 1) * 2 := by
        rw [← pow_succ, show m + m - 1 + 1 = m + m by omega]
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← pow_mul, mul_two, hpow2]
      have h2 : (2 : ℝ) ^ (m + m - 1) ≠ 0 := by positivity
      field_simp
    linarith [hall i0]

/-- **Exercise 6.5(c)** [O'Donnell, Exercise 6.5(c)][ODonnell2014]: on any nonempty cube, the full
parity has `((1 - δ) ^ (n - 1), δ)`-small stable influences yet is not `ε`-regular for any `ε < 1`.
-/
theorem exists_stableInfluence_le_not_isFourierRegular [Nonempty ι] (δ : ℝ) :
    ∃ f : (ι → Bool) → Bool,
      (∀ i, stableInfluence (1 - δ) i (fun x => signVal (f x)) ≤
        (1 - δ) ^ (Fintype.card ι - 1)) ∧
        ∀ ε < 1, ¬IsFourierRegular ε (fun x => signVal (f x)) := by
  refine ⟨parityOn univ, ?_, ?_⟩
  · intro i
    have heq : (fun x : ι → Bool => signVal (parityOn univ x)) = chi ℝ univ :=
      funext fun x => (chi_eq_signVal_parityOn univ x).symm
    rw [heq, stableInfluence_eq_sum, sum_eq_single univ]
    · simp [fourierCoeff_chi]
    · intro S _ hSu
      rw [fourierCoeff_chi, ite_eq_right (Ne.symm hSu)]
      ring
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ (univ : Finset ι), mem_univ i⟩) h
  · intro ε hε
    have heq : (fun x : ι → Bool => signVal (parityOn univ x)) = chi ℝ univ :=
      funext fun x => (chi_eq_signVal_parityOn univ x).symm
    rw [heq]
    exact not_isFourierRegular_chi univ_nonempty hε

/-- On `[0, 1]`, `cos (π / 2 * t) ≤ 1 - t ^ 2`. -/
private theorem cos_pi_div_two_mul_le_one_sub_sq {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cos (π / 2 * t) ≤ 1 - t ^ 2 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀'
  · simp
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
  · simp
  let h : ℝ → ℝ := fun u => 1 - u ^ 2 - cos (π / 2 * u)
  let h' : ℝ → ℝ := fun u => π / 2 * sin (π / 2 * u) - 2 * u
  have hderiv (u : ℝ) : HasDerivAt h (h' u) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * u ^ 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 u)
    have h2 : HasDerivAt (fun x : ℝ => cos (π / 2 * x)) (-sin (π / 2 * u) * (π / 2)) u := by
      have hm : HasDerivAt (fun x : ℝ => π / 2 * x) (π / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (π / 2)
      exact (hasDerivAt_cos (π / 2 * u)).comp u hm
    convert h1.sub h2 using 1
    simp only [h', pow_one]
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    fun u _ => (hderiv u).continuousAt.continuousWithinAt
  by_contra! hlt
  have hht : h t < 0 := by simp [h]; linarith
  obtain ⟨a, ⟨ha₀, hat⟩, ha⟩ := exists_hasDerivAt_eq_slope h h' ht₀'
    (hcont.mono (Set.Icc_subset_Icc_right ht₁)) (fun u _ => hderiv u)
  obtain ⟨b, ⟨htb, hb₁⟩, hb⟩ := exists_hasDerivAt_eq_slope h h' ht₁'
    (hcont.mono (Set.Icc_subset_Icc_left ht₀)) (fun u _ => hderiv u)
  have ha_neg : h' a < 0 := by
    have h0 : h 0 = 0 := by simp [h]
    rw [ha, h0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hht ht₀'
  have hb_pos : 0 < h' b := by
    have h1 : h 1 = 0 := by simp [h]
    rw [hb, h1, zero_sub]
    exact div_pos (neg_pos.2 hht) (sub_pos.2 ht₁')
  have hab : a < b := hat.trans htb
  have hb_pos' : 0 < b := ha₀.trans hab
  have hsin_conc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 2 * b ∈ Set.Icc 0 π from ⟨by positivity, by nlinarith [pi_pos]⟩)
    (show (0 : ℝ) ≤ 1 - a / b by rw [sub_nonneg, div_le_one hb_pos']; exact hab.le)
    (show (0 : ℝ) ≤ a / b by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hsin_conc
  have harg : a / b * (π / 2 * b) = π / 2 * a := by field_simp
  rw [harg] at hsin_conc
  have hconc : a / b * h' b ≤ h' a := by
    simp only [h']
    have hmul : a / b * (π / 2 * sin (π / 2 * b)) ≤ π / 2 * sin (π / 2 * a) := by
      have := mul_le_mul_of_nonneg_left hsin_conc (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    have hlin : a / b * (2 * b) = 2 * a := by field_simp
    linarith
  have hpos_rhs : 0 < a / b * h' b := mul_pos (div_pos ha₀ hb_pos') hb_pos
  linarith

/-- On `[0, 1]`, `1 - √δ ≤ (2 / π) * arcsin (1 - δ)`. -/
private theorem one_sub_sqrt_le_two_div_pi_mul_arcsin {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    1 - √δ ≤ 2 / π * arcsin (1 - δ) := by
  have hsq : √δ ^ 2 = δ := sq_sqrt hδ₀
  have ht₀ : 0 ≤ √δ := sqrt_nonneg δ
  have ht₁ : √δ ≤ 1 := by rw [sqrt_le_one]; exact hδ₁
  have hcos : cos (π / 2 * √δ) ≤ 1 - δ := by
    simpa only [hsq] using cos_pi_div_two_mul_le_one_sub_sq ht₀ ht₁
  have hsin : sin (π / 2 * (1 - √δ)) ≤ 1 - δ := by
    have heq : π / 2 * (1 - √δ) = π / 2 - π / 2 * √δ := by ring
    rw [heq, sin_pi_div_two_sub]
    exact hcos
  have harcsin : π / 2 * (1 - √δ) ≤ arcsin (1 - δ) := by
    have h1 := arcsin_le_arcsin hsin
    rw [arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos])] at h1
    exact h1
  have hpi : 0 < π := pi_pos
  rw [show 2 / π * arcsin (1 - δ) = arcsin (1 - δ) / (π / 2) by field_simp]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < π / 2)]
  linarith

/-- The Fourier coefficient of `x₀ · g(x₁, …, xₙ)` vanishes if `0 ∉ S` and equals the Fourier
coefficient of `g` on `S.preimage Fin.succ` if `0 ∈ S`. -/
private theorem fourierCoeff_xor_tail {n : ℕ} (g : (Fin n → Bool) → Bool)
    (S : Finset (Fin (n + 1))) :
    fourierCoeff (fun x : Fin (n + 1) → Bool => signVal (x 0 ^^ g (Fin.tail x))) S =
      if 0 ∈ S then
        fourierCoeff (fun y => signVal (g y))
          (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      else 0 := by
  let f : (Fin (n + 1) → Bool) → ℝ := fun x => signVal (x 0 ^^ g (Fin.tail x))
  let T : Finset (Fin n) := S.preimage Fin.succ (Fin.succ_injective n).injOn
  obtain ⟨h0, h1⟩ := fourierCoeff_cons_split f
  have hf_even : (fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2) = fun _ => 0 :=
    funext fun y => by simp [f, signVal_xor]
  have hf_odd : (fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2) =
      fun y => signVal (g y) :=
    funext fun y => by
      simp only [f, Fin.cons_zero, Fin.tail_cons, signVal_xor, signVal_false, signVal_true]
      ring
  by_cases hmem : 0 ∈ S
  · have hS : S = insert 0 (T.map (Fin.succEmb n)) := by
      ext i
      cases i using Fin.cases with
      | zero => simp [hmem]
      | succ j => simp [T]
    rw [ite_eq_left hmem]
    conv_lhs => rw [hS]
    rw [h1 T, hf_odd]
  · have hS : S = T.map (Fin.succEmb n) := by
      ext i
      cases i using Fin.cases with
      | zero => simp [hmem]
      | succ j => simp [T]
    rw [ite_eq_right hmem]
    conv_lhs => rw [hS]
    rw [h0 T, hf_even]
    simp [fourierCoeff]

/-- **Exercise 6.5(d), exact identity** [O'Donnell, Exercise 6.5(d)][ODonnell2014]: for
`f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})`, the `(1 - δ)`-stable influence of coordinate `0` equals
`Stab_{1 - δ}[Maj_{2m+1}]` for every `δ : ℝ`. -/
theorem stableInfluence_zero_xor_majority (m : ℕ) (δ : ℝ) :
    stableInfluence (1 - δ) 0
        (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) =
      noiseStability (1 - δ) (fun y => signVal (majority (2 * m + 1) y)) := by
  rw [stableInfluence_eq_sum, noiseStability_eq_sum,
    sum_filter_mem_eq_sum_filter_notMem (0 : Fin (2 * m + 2)),
    Cslib.ForMathlib.Finset.filter_notMem_zero_eq_image_map_succEmb (2 * m + 1),
    sum_image (fun _ _ _ _ h => map_injective _ h)]
  refine sum_congr rfl fun T _ => ?_
  have hpre : (insert (0 : Fin (2 * m + 2)) (T.map (Fin.succEmb (2 * m + 1)))).preimage
      Fin.succ (Fin.succ_injective (2 * m + 1)).injOn = T := by
    ext j
    simp
  rw [fourierCoeff_xor_tail, ite_eq_left (mem_insert_self _ _), hpre,
    card_insert_of_notMem (by simp), card_map, Nat.add_sub_cancel]

/-- **Exercise 6.5(d), lower bound** [O'Donnell, Exercise 6.5(d)][ODonnell2014]: for `δ ∈ [0, 1]`
(in particular `δ ∈ (0, 1)`), `f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` satisfies
`Inf₀^{(1 - δ)}[f] ≥ 1 - √δ`, so `f` does not have `(ε, δ)`-small stable influences unless
`ε ≥ 1 - √δ`. -/
theorem one_sub_sqrt_le_stableInfluence_zero_xor_majority (m : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) :
    1 - √δ ≤ stableInfluence (1 - δ) 0
      (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) := by
  rw [stableInfluence_zero_xor_majority]
  exact (one_sub_sqrt_le_two_div_pi_mul_arcsin hδ₀ hδ₁).trans
    (le_noiseStability_signVal_majority (by linarith) (by linarith) m)

/-- **Exercise 6.5(e)** [O'Donnell, Exercise 6.5(e)][ODonnell2014]:
`f(x) = x₀ · Maj_{2m+1}(x₁, …, x_{2m+1})` on `Fin (2 * m + 2) → Bool` is `(1 / √(2 * m + 1))`-
regular. -/
theorem isFourierRegular_xor_majority (m : ℕ) :
    IsFourierRegular (1 / √(2 * m + 1 : ℝ))
      (fun x : Fin (2 * m + 2) → Bool => signVal (x 0 ^^ majority (2 * m + 1) (Fin.tail x))) := by
  intro S _
  rw [fourierCoeff_xor_tail]
  split_ifs with h0
  · let T := S.preimage Fin.succ (Fin.succ_injective (2 * m + 1)).injOn
    have hle : |fourierCoeff (fun y => signVal (majority (2 * m + 1) y)) T| ≤
        (2 * m).choose m / (4 : ℝ) ^ m := by
      have h1 := abs_fourierCoeff_signVal_majority_le_singleton m T 0
      rwa [fourierCoeff_signVal_majority_singleton] at h1
    have hsq : ((2 * m).choose m / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (2 * m + 1 : ℝ) := by
      have hw1 : levelWeight 1 (fun y => signVal (majority (2 * m + 1) y)) =
          (2 * m + 1 : ℝ) * ((2 * m).choose m / (4 : ℝ) ^ m) ^ 2 := by
        have h := levelWeight_signVal_majority_of_odd m 0
        simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
          div_one, one_mul] at h
        rw [h]
        push_cast
        ring
      have hle1 : levelWeight 1 (fun y => signVal (majority (2 * m + 1) y)) ≤ 1 := by
        rw [levelWeight, ← sum_fourierCoeff_sq_signVal (majority (2 * m + 1))]
        exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      rw [hw1] at hle1
      rw [le_div_iff₀' (by positivity : (0 : ℝ) < 2 * m + 1)]
      exact hle1
    have hroot : (2 * m).choose m / (4 : ℝ) ^ m ≤ 1 / √(2 * m + 1 : ℝ) := by
      have h1 := sqrt_le_sqrt hsq
      rw [sqrt_sq (by positivity), sqrt_div zero_le_one, sqrt_one] at h1
      exact h1
    exact hle.trans hroot
  · rw [abs_zero]
    positivity

/-- **Exercise 6.5(f)** [O'Donnell, Exercise 6.5(f)][ODonnell2014]: if `f : (ι → Bool) → ℝ` has
`(ε, δ)`-small stable influences with `0 ≤ δ < 1`, then `f` is `(η, k)`-regular for
`η = √(ε / (1 - δ) ^ (k - 1))`. -/
theorem isKWiseFourierRegular_sqrt_div_of_stableInfluence_le {ε δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {k : ℕ} {f : (ι → Bool) → ℝ} (hinf : ∀ i, stableInfluence (1 - δ) i f ≤ ε) :
    IsKWiseFourierRegular (√(ε / (1 - δ) ^ (k - 1))) k f := by
  intro S hS hSk
  obtain ⟨i, hi⟩ := hS
  have h1 := pow_mul_fourierCoeff_sq_le_stableInfluence (ρ := 1 - δ) (by linarith) hi f
  have hpow : (1 - δ) ^ (k - 1) ≤ (1 - δ) ^ (#S - 1) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : (1 - δ) ^ (k - 1) * fourierCoeff f S ^ 2 ≤ ε :=
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans (h1.trans (hinf i))
  have hpos : 0 < (1 - δ) ^ (k - 1) := pow_pos (by linarith) _
  have hsq : fourierCoeff f S ^ 2 ≤ ε / (1 - δ) ^ (k - 1) :=
    (le_div_iff₀' hpos).2 h2
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq

/-- **Exercise 6.5(g)** [O'Donnell, Exercise 6.5(g)][ODonnell2014]: for `0 ≤ ε`, a function
`f : (ι → Bool) → ℝ` has `(ε, 1)`-small stable influences (`ρ = 0`) if and only if it is
`(√ε, 1)`-regular. -/
theorem forall_stableInfluence_zero_le_iff_isKWiseFourierRegular_sqrt {ε : ℝ} (hε : 0 ≤ ε)
    (f : (ι → Bool) → ℝ) :
    (∀ i, stableInfluence 0 i f ≤ ε) ↔ IsKWiseFourierRegular (√ε) 1 f := by
  simp only [stableInfluence_zero, IsKWiseFourierRegular]
  constructor
  · intro h S hSne hS1
    obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hS1 (card_pos.2 hSne))
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (h i)
  · intro h i
    have hi := h {i} (singleton_nonempty i) le_rfl
    have hsq : |fourierCoeff f {i}| ^ 2 ≤ √ε ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hi 2
    rwa [sq_abs, sq_sqrt hε] at hsq

/-- **Exercise 6.5(h), small influences** [O'Donnell, Exercise 6.5(h)][ODonnell2014]: a monotone
Boolean function that is `(ε, 1)`-regular has `ε`-small influences. -/
theorem influence_le_of_monotone_of_abs_fourierCoeff_singleton_le {ε : ℝ} {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hreg : ∀ i, |fourierCoeff (fun x => signVal (f x)) {i}| ≤ ε) (i : ι) :
    influence i (fun x => signVal (f x)) ≤ ε := by
  rw [influence_eq_fourierCoeff_singleton_of_monotone hf]
  exact (le_abs_self _).trans (hreg i)

/-- **Exercise 6.5(h), full regularity** [O'Donnell, Exercise 6.5(h)][ODonnell2014]: a monotone
Boolean function that is `(ε, 1)`-regular is `ε`-regular. -/
theorem isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le {ε : ℝ}
    {f : (ι → Bool) → Bool} (hf : Monotone f)
    (hreg : ∀ i, |fourierCoeff (fun x => signVal (f x)) {i}| ≤ ε) :
    IsFourierRegular ε (fun x => signVal (f x)) := fun _ ⟨i, hi⟩ =>
  (abs_fourierCoeff_le_singleton_of_monotone hf hi).trans ((le_abs_self _).trans (hreg i))

/-! ### Boundary witnesses -/

/-- The positivity hypothesis `0 < m` in Exercise 6.5(b) is necessary: on `Fin 0`, every Boolean
function vacuously has `0`-small influences (`0 < 1 / 2`). -/
private example (f : BitString 0 → Bool) :
    ∀ i : Fin 0, influence i (fun x => signVal (f x)) ≤ 0 := fun i => Fin.elim0 i

/-- The nonemptiness hypothesis in Exercise 6.5(c) is necessary: on `Fin 0`, every Boolean function
is `0`-regular (`0 < 1`). -/
private example (f : (Fin 0 → Bool) → Bool) :
    IsFourierRegular 0 (fun x => signVal (f x)) := fun S hS => by
  obtain ⟨i, _⟩ := hS
  exact Fin.elim0 i

/-- The hypothesis `0 ≤ ε` in Exercise 6.5(g) is necessary in Lean because `√(-1) = 0`: the zero
function on `Fin 1` is `(√(-1), 1)`-regular, yet `Inf₀^{(0)}[0] = 0 > -1`. -/
private example :
    IsKWiseFourierRegular (√(-1)) 1 (fun _ : Fin 1 → Bool => (0 : ℝ)) ∧
      ¬∀ i : Fin 1, stableInfluence 0 i (fun _ : Fin 1 → Bool => (0 : ℝ)) ≤ -1 := by
  refine ⟨fun S _ _ => by simp [fourierCoeff_const], fun h => ?_⟩
  have := h 0
  rw [stableInfluence_zero, fourierCoeff_const] at this
  simp at this
  linarith

end Cslib.BitString
