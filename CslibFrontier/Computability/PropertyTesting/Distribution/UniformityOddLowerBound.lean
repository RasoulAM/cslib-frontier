/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-domain uniformity lower bound and uniformity-to-closeness reduction

This module completes Paninski's `Ω(√n / δ²)` uniformity-testing lower bound
[Paninski2008, Canonne2020] to domains of odd size (and hence all finite domains of size `n ≥ 2`),
and reduces uniformity testing to closeness testing:

1. **Odd-domain and general-size Paninski lower bound:**
   * For proximity `δ ≤ 1 / 3` on `Option (Fin m × Bool)` (`2 m + 1` points), a randomized padding
     kernel `padOptionKernel m` reduces to the even-domain bound on `Fin m × Bool`
     (`Cslib.DistributionTesting.two_mul_le_of_isTester_uniform_prod`) via `IsTester.bind_pi`.
   * For `1 / 3 < δ ≤ 1 / 2`, embedding `paninskiMixture m (ε := 1) k` via `Option.some` gives a
     distribution at distance `(m + 1) / (2 m + 1) > 1 / 2` from uniform whose excess collision
     probability is bounded by `exp (k² / m) - 1`.
   * Combining both regimes with the even-domain theorem yields `n ≤ 810 k² δ⁴` for every domain
     of size `n ≥ 2` and every `δ ≤ 1 / 2` (`card_le_of_isTester_uniform_odd`,
     `card_le_of_isTester_uniform_of_two_le`).
2. **Uniformity-to-closeness reduction (`card_le_of_isClosenessTester`):**
   * Drawing `k` fresh uniform samples as the second argument turns any `k`-sample closeness
     tester into a `k`-sample uniformity tester (`closenessToUniformTester`), yielding the
     `Ω(√n / δ²)` closeness-testing lower bound on every domain of size `n ≥ 2`.

## Main definitions

* `Cslib.DistributionTesting.closenessToUniformTester`: reduction from closeness testing to
  uniformity testing.

## Main results

* `Cslib.DistributionTesting.card_le_of_isTester_uniform_odd`: Paninski's `Ω(√n / δ²)` uniformity
  lower bound on domains of odd size `n ≥ 3`.
* `Cslib.DistributionTesting.card_le_of_isTester_uniform_of_two_le`: unified `Ω(√n / δ²)`
  uniformity lower bound for all domains of size `n ≥ 2` (even and odd).
* `Cslib.DistributionTesting.acceptProb_closenessToUniformTester`: acceptance probability identity
  relating `closenessToUniformTester T` to `acceptProb₂ T`.
* `Cslib.DistributionTesting.isTester_closenessToUniformTester`: every closeness tester induces a
  uniformity tester at the same sample complexity and proximity.
* `Cslib.DistributionTesting.card_le_of_isClosenessTester`: `Ω(√n / δ²)` closeness-testing lower
  bound for all domains of size `n ≥ 2`.

## References

* [L. Paninski, *A coincidence-based test for uniformity given very sparsely sampled discrete
  data*][Paninski2008]
* [C. L. Canonne, *A Survey on Distribution Testing: Your Data is Big. But is it
  Blue?*][Canonne2020]
-/

public section

namespace Cslib.DistributionTesting

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

/-! ### Section 1: Paninski's uniformity lower bound on odd domains and all `n ≥ 2` -/

section OddUniformity

/-- Randomized padding kernel from `Fin m × Bool` to `Option (Fin m × Bool)`: emits `none` with
probability `1 / (2 m + 1)` and `some y` with probability `2 m / (2 m + 1)`. -/
private noncomputable def padOptionKernel (m : ℕ) (y : Fin m × Bool) :
    PMF (Option (Fin m × Bool)) :=
  PMF.ofFintype
    (fun z => match z with
      | none => ENNReal.ofReal ((2 * m + 1 : ℝ)⁻¹)
      | some y' => if y' = y then ENNReal.ofReal ((2 * m : ℝ) / (2 * m + 1 : ℝ)) else 0)
    (by
      have hm : (0 : ℝ) < 2 * m + 1 := by positivity
      rw [Fintype.sum_option, Finset.sum_ite_eq' Finset.univ y]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : (2 * m + 1 : ℝ)⁻¹ + (2 * m : ℝ) / (2 * m + 1 : ℝ) = 1 := by
        field_simp [hm.ne']
        ring
      rw [hsum, ENNReal.ofReal_one])

private theorem bind_padOptionKernel_apply_toReal {m : ℕ}
    (p : PMF (Fin m × Bool)) (z : Option (Fin m × Bool)) :
    (p.bind (padOptionKernel m) z).toReal = match z with
      | none => (2 * m + 1 : ℝ)⁻¹
      | some y => (2 * m : ℝ) / (2 * m + 1 : ℝ) * (p y).toReal := by
  classical
  have hinv_nn : (0 : ℝ) ≤ (2 * m + 1 : ℝ)⁻¹ := by positivity
  have hrat_nn : (0 : ℝ) ≤ (2 * m : ℝ) / (2 * m + 1 : ℝ) := by positivity
  cases z with
  | none =>
    rw [bind_apply_toReal]
    have hpt : ∀ x : Fin m × Bool,
        (p x).toReal * (padOptionKernel m x none).toReal = (p x).toReal * (2 * m + 1 : ℝ)⁻¹ :=
      fun x => by
        simp only [padOptionKernel, PMF.ofFintype_apply, ENNReal.toReal_ofReal hinv_nn]
    simp_rw [hpt, ← Finset.sum_mul, sum_toReal, one_mul]
  | some y =>
    rw [bind_apply_eq_of_unique p (a₀ := y) fun x _ hxy => by
      simp [padOptionKernel, PMF.ofFintype_apply, Ne.symm hxy],
      ENNReal.toReal_mul, padOptionKernel, PMF.ofFintype_apply]
    simp only [↓reduceIte, ENNReal.toReal_ofReal hrat_nn]
    ring

private theorem uniformOfFintype_bind_padOptionKernel (m : ℕ) [NeZero m] :
    (uniformOfFintype (Fin m × Bool)).bind (padOptionKernel m) =
      uniformOfFintype (Option (Fin m × Bool)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [bind_padOptionKernel_apply_toReal, uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  cases z with
  | none =>
    push_cast
    ring_nf
  | some y =>
    dsimp only
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    field_simp [hm0]

private theorem dist_bind_padOptionKernel_uniform {m : ℕ} [NeZero m] (p : PMF (Fin m × Bool)) :
    dist (p.bind (padOptionKernel m)) (uniformOfFintype (Option (Fin m × Bool))) =
      (2 * m : ℝ) / (2 * m + 1 : ℝ) * dist p (uniformOfFintype (Fin m × Bool)) := by
  rw [← uniformOfFintype_bind_padOptionKernel m, dist_eq, dist_eq, Fintype.sum_option]
  simp only [bind_padOptionKernel_apply_toReal, sub_self, abs_zero, zero_add]
  have hfac : ∀ y : Fin m × Bool,
      |(2 * m : ℝ) / (2 * m + 1 : ℝ) * (p y).toReal -
        (2 * m : ℝ) / (2 * m + 1 : ℝ) * (uniformOfFintype (Fin m × Bool) y).toReal| =
        (2 * m : ℝ) / (2 * m + 1 : ℝ) *
          |(p y).toReal - (uniformOfFintype (Fin m × Bool) y).toReal| := fun y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [hfac, ← Finset.mul_sum]
  ring

private theorem two_mul_add_one_le_of_isTester_uniform_option_le_third {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ)
    (hδ0 : 0 < δ) (hδ3 : δ ≤ 1 / 3) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  let δ' : ℝ := (2 * m + 1 : ℝ) / (2 * m : ℝ) * δ
  have hrat : (2 * m + 1 : ℝ) / (2 * m : ℝ) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ'_le : δ' ≤ 1 / 2 := by
    dsimp only [δ']
    nlinarith
  have hT' : IsTester (fun x => (pi fun i => padOptionKernel m (x i)).bind T)
      {uniformOfFintype (Fin m × Bool)} δ' := by
    refine hT.bind_pi (padOptionKernel m) ?_ ?_
    · intro q hq
      rw [Set.mem_singleton_iff.mp hq, uniformOfFintype_bind_padOptionKernel]
      exact Set.mem_singleton_self _
    · intro p hp q' hq'
      rw [Set.mem_singleton_iff.mp hq', dist_bind_padOptionKernel_uniform]
      have hp' := hp _ (Set.mem_singleton_self _)
      have hmul : (2 * m : ℝ) / (2 * m + 1 : ℝ) * δ' = δ := by
        dsimp only [δ']
        field_simp [hden_pos.ne']
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hp' (by positivity)
  have heven := two_mul_le_of_isTester_uniform_prod hT' hδ'_le
  have hrat4 : ((2 * m + 1 : ℝ) / (2 * m : ℝ)) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hrat 4
  have hδ'4 : δ' ^ 4 ≤ (81 / 16 : ℝ) * δ ^ 4 := by
    dsimp only [δ']
    rw [mul_pow]
    nlinarith [pow_nonneg hδ0.le 4]
  have h2m : (2 * m : ℝ) ≤ 52 * (81 / 16 : ℝ) * k ^ 2 * δ ^ 4 := by
    nlinarith [sq_nonneg (k : ℝ)]
  nlinarith

private theorem dist_paninski_le_dist_map_some {m : ℕ} [NeZero m] {h1 : |(1 : ℝ)| ≤ 1}
    (σ : Fin m → Bool) :
    dist (paninski h1 σ) (uniformOfFintype (Fin m × Bool)) ≤
      dist ((paninski h1 σ).map Option.some) (uniformOfFintype (Option (Fin m × Bool))) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hden_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [dist_eq, dist_eq, Fintype.sum_option]
  have hnone : (((paninski h1 σ).map Option.some) none).toReal = 0 := by simp [PMF.map_apply]
  have hsome : ∀ y : Fin m × Bool,
      (((paninski h1 σ).map Option.some) (some y)).toReal = (paninski h1 σ y).toReal :=
    fun y => by
      have hmap : ((paninski h1 σ).map Option.some) (some y) = paninski h1 σ y := by
        simp only [PMF.map_apply, Option.some.injEq, tsum_ite_eq']
      rw [hmap]
  have hu_odd : ∀ z : Option (Fin m × Bool),
      (uniformOfFintype (Option (Fin m × Bool)) z).toReal = (2 * m + 1 : ℝ)⁻¹ := fun z => by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring_nf
  have hu_even : ∀ y : Fin m × Bool,
      (uniformOfFintype (Fin m × Bool) y).toReal = (2 * m : ℝ)⁻¹ := fun y => by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring_nf
  rw [hnone, hu_odd none, zero_sub, abs_neg, abs_of_pos (inv_pos.2 hden_pos)]
  have hpt : ∀ y : Fin m × Bool,
      |(paninski h1 σ y).toReal - (uniformOfFintype (Fin m × Bool) y).toReal| ≤
        |(((paninski h1 σ).map Option.some) (some y)).toReal -
          (uniformOfFintype (Option (Fin m × Bool)) (some y)).toReal| +
          ((2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹) := fun y => by
    rw [hsome y, hu_even y, hu_odd (some y)]
    have hgap : 0 ≤ (2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ (by positivity) (by linarith)
    have htri := abs_add_le ((paninski h1 σ y).toReal - (2 * m + 1 : ℝ)⁻¹)
      ((2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹)
    have hrew : ((paninski h1 σ y).toReal - (2 * m + 1 : ℝ)⁻¹) +
        ((2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹) = (paninski h1 σ y).toReal - (2 * m : ℝ)⁻¹ := by
      ring
    rw [hrew, show |(2 * m + 1 : ℝ)⁻¹ - (2 * m : ℝ)⁻¹| =
        (2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹ by
      rw [← abs_neg, neg_sub, abs_of_nonneg hgap]] at htri
    exact htri
  have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hsum_le
  have hcorr : ((m * 2 : ℕ) : ℝ) * ((2 * m : ℝ)⁻¹ - (2 * m + 1 : ℝ)⁻¹) =
      (2 * m + 1 : ℝ)⁻¹ := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    push_cast
    field_simp [hm0, hden_pos.ne']
    ring
  rw [hcorr] at hsum_le
  linarith

private theorem bind_iid_paninski_map_some_eq {m k : ℕ} [NeZero m] {h1 : |(1 : ℝ)| ≤ 1} :
    ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid ((paninski h1 σ).map Option.some) k) =
      (paninskiMixture m h1 k).map (fun x : Fin k → Fin m × Bool => fun i => some (x i)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  by_cases hz : ∃ x : Fin k → Fin m × Bool, (fun i => some (x i)) = z
  · rcases hz with ⟨x, rfl⟩
    have hRHS : ((paninskiMixture m h1 k).map
        (fun x : Fin k → Fin m × Bool => fun i => some (x i))
        (fun i => some (x i))).toReal = (paninskiMixture m h1 k x).toReal := by
      rw [map_apply_eq_of_unique _ rfl fun _ _ h =>
        funext fun i => Option.some.inj (congrFun h i)]
    rw [hRHS, paninskiMixture_apply_toReal, bind_apply_toReal]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, iid_apply, ENNReal.toReal_prod]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hmap : ((paninski h1 σ).map Option.some) (some (x j)) = paninski h1 σ (x j) := by
      simp only [PMF.map_apply, Option.some.injEq, tsum_ite_eq']
    rw [hmap, paninski_apply_toReal]
  · have hnone_idx : ∃ j : Fin k, z j = none := by
      by_contra hall
      have hsome_all : ∀ i : Fin k, (z i).isSome := fun i =>
        Option.isSome_iff_ne_none.2 fun hi => hall ⟨i, hi⟩
      exact hz ⟨fun i => (z i).get (hsome_all i), funext fun i => Option.some_get (hsome_all i)⟩
    rcases hnone_idx with ⟨j₀, hj₀⟩
    have hLHS0 : (((uniformOfFintype (Fin m → Bool)).bind fun σ =>
        iid ((paninski h1 σ).map Option.some) k) z).toReal = 0 := by
      rw [bind_apply_toReal]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hiid0 : iid ((paninski h1 σ).map Option.some) k z = 0 := by
        rw [iid_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hj₀]
        simp [PMF.map_apply]
      simp [hiid0]
    have hRHS0 : ((paninskiMixture m h1 k).map
        (fun x : Fin k → Fin m × Bool => fun i => some (x i)) z).toReal = 0 := by
      rw [map_apply_eq_zero_of_forall_ne _ fun x _ h => hz ⟨x, h⟩, ENNReal.toReal_zero]
    rw [hLHS0, hRHS0]

private theorem odd_pow_mul_collisionProbability_paninskiMixture_le {m k : ℕ} [NeZero m]
    {h1 : |(1 : ℝ)| ≤ 1} :
    ((m : ℝ) * 2 + 1) ^ k * collisionProbability (paninskiMixture m h1 k) ≤
      Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcoll_pan := collisionProbability_paninskiMixture_le (m := m) h1 k
  have hrat_pow : (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k ≤
      Real.exp ((k : ℝ) / (2 * (m : ℝ))) := by
    have hstep : ((m : ℝ) * 2 + 1) / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
      have hrew : ((m : ℝ) * 2 + 1) / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) + 1 := by
        field_simp
        ring
      rw [hrew]
      exact Real.add_one_le_exp _
    calc (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k
        ≤ (Real.exp (1 / (2 * (m : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = Real.exp ((k : ℝ) * (1 / (2 * (m : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp ((k : ℝ) / (2 * (m : ℝ))) := by ring_nf
  have hpos2m : (0 : ℝ) < (2 * (m : ℝ)) ^ k := by positivity
  have hcoll_nn : 0 ≤ collisionProbability (paninskiMixture m h1 k) := by
    rw [collisionProbability_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : ((m : ℝ) * 2 + 1) ^ k * collisionProbability (paninskiMixture m h1 k) =
      (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k *
        ((2 * (m : ℝ)) ^ k * collisionProbability (paninskiMixture m h1 k)) := by
    rw [div_pow]
    field_simp [hpos2m.ne']
  rw [hsplit]
  calc (((m : ℝ) * 2 + 1) / (2 * (m : ℝ))) ^ k *
        ((2 * (m : ℝ)) ^ k * collisionProbability (paninskiMixture m h1 k))
      ≤ Real.exp ((k : ℝ) / (2 * (m : ℝ))) * Real.exp ((k : ℝ) ^ 2 * 1 ^ 4 / (2 * (m : ℝ))) :=
        mul_le_mul hrat_pow hcoll_pan (mul_nonneg hpos2m.le hcoll_nn) (by positivity)
    _ = Real.exp ((k : ℝ) / (2 * (m : ℝ)) + (k : ℝ) ^ 2 / (2 * (m : ℝ))) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) := by
        apply Real.exp_le_exp.2
        have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
          exact_mod_cast this
        rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem two_mul_add_one_le_of_isTester_uniform_option_gt_third {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ)
    (hδ3 : ¬ δ ≤ 1 / 3) (hδ : δ ≤ 1 / 2) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hfar : ∀ σ : Fin m → Bool, ∀ q ∈ ({uniformOfFintype (Option (Fin m × Bool))} : Set _),
      δ ≤ dist ((paninski h1 σ).map Option.some) q := by
    intro σ q hq
    rw [Set.mem_singleton_iff.mp hq]
    have hpan := dist_paninski_uniform (m := m) h1 σ
    norm_num at hpan
    linarith [dist_paninski_le_dist_map_some (h1 := h1) σ]
  have h3 : 1 / 3 ≤ dist (iid (uniformOfFintype (Option (Fin m × Bool))) k)
      ((uniformOfFintype (Fin m → Bool)).bind fun σ => iid ((paninski h1 σ).map Option.some) k) :=
    one_third_le_dist_iid_bind hT (Set.mem_singleton_self _)
      (uniformOfFintype (Fin m → Bool)) _ hfar
  rw [bind_iid_paninski_map_some_eq, iid_uniformOfFintype, dist_comm] at h3
  have hinj : Function.Injective (fun x : Fin k → Fin m × Bool => fun i => some (x i)) := by
    intro x₁ x₂ hx
    funext i
    exact Option.some.inj (congrFun hx i)
  have hsq := dist_uniform_sq_le
    ((paninskiMixture m h1 k).map (fun x : Fin k → Fin m × Bool => fun i => some (x i)))
  rw [collisionProbability_map_of_injective _ _ hinj] at hsq
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at hsq
  have hexp_bound :=
    odd_pow_mul_collisionProbability_paninskiMixture_le (m := m) (k := k) (h1 := h1)
  have hx4 : 4 / 13 ≤ (k : ℝ) ^ 2 / (m : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    have hexp_le : Real.exp ((k : ℝ) ^ 2 / (m : ℝ)) ≤ 1 / (1 - (k : ℝ) ^ 2 / (m : ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
    have hdiv_lt : 1 / (1 - (k : ℝ) ^ 2 / (m : ℝ)) < 13 / 9 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  rw [le_div_iff₀ (by positivity)] at hx4
  have hδ4 : (1 / 81 : ℝ) < δ ^ 4 := by
    have : (1 / 3 : ℝ) ^ 4 < δ ^ 4 :=
      pow_lt_pow_left₀ (lt_of_not_ge hδ3) (by norm_num) (by decide)
    norm_num at this
    exact this
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  nlinarith

private theorem two_mul_add_one_le_of_isTester_uniform_option {m : ℕ} [NeZero m] {k : ℕ}
    {T : (Fin k → Option (Fin m × Bool)) → PMF Bool} {δ : ℝ}
    (hT : IsTester T {uniformOfFintype (Option (Fin m × Bool))} δ) (hδ : δ ≤ 1 / 2) :
    (2 * m + 1 : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · linarith [hT.accept _ (Set.mem_singleton_self _),
      hT.reject (uniformOfFintype (Option (Fin m × Bool))) fun q hq => by
        simpa [Set.mem_singleton_iff.mp hq] using hδ0]
  by_cases hδ3 : δ ≤ 1 / 3
  · exact two_mul_add_one_le_of_isTester_uniform_option_le_third hT hδ0 hδ3
  · exact two_mul_add_one_le_of_isTester_uniform_option_gt_third hT hδ3 hδ

/-- **Paninski's lower bound for uniformity testing on odd domains** [Paninski2008, Canonne2020]:
on any finite domain `α` of odd size `n ≥ 3`, every `k`-sample uniformity tester with proximity
`δ ≤ 1 / 2` satisfies `n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isTester_uniform_odd {α : Type*} [Fintype α] [Nonempty α]
    (hodd : Odd (Fintype.card α)) (h3 : 3 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsTester T {uniformOfFintype α} δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  obtain ⟨m, hm⟩ := hodd
  have : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card α = Fintype.card (Option (Fin m × Bool)) := by
    rw [hm, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have h := two_mul_add_one_le_of_isTester_uniform_option
    (hT.comp_equiv_uniform (Fintype.equivOfCardEq hcard)) hδ
  rw [hm]
  cast_linarith

/-- **Unified Paninski uniformity-testing lower bound** [Paninski2008, Canonne2020]: on any finite
domain `α` of size `n ≥ 2` (even or odd), every `k`-sample uniformity tester with proximity
`δ ≤ 1 / 2` satisfies `n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isTester_uniform_of_two_le {α : Type*} [Fintype α] [Nonempty α]
    (h2 : 2 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsTester T {uniformOfFintype α} δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  rcases Nat.even_or_odd (Fintype.card α) with heven | hodd
  · have h := card_le_of_isTester_uniform heven hT hδ
    have hnn : 0 ≤ (k : ℝ) ^ 2 * δ ^ 4 := by positivity
    linarith
  · have h3 : 3 ≤ Fintype.card α := by
      obtain ⟨m, hm⟩ := hodd
      omega
    exact card_le_of_isTester_uniform_odd hodd h3 hT hδ

/-! ### Section 2: Uniformity-to-closeness reduction (`Ω(√n / δ²)`) -/

/-- Turn a `k`-sample closeness tester into a `k`-sample uniformity tester by drawing `k` fresh
uniform samples for the second distribution. -/
@[expose] noncomputable def closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (T : (Fin k → α) → (Fin k → α) → PMF Bool) : (Fin k → α) → PMF Bool :=
  fun x => (iid (uniformOfFintype α) k).bind fun y => T x y

/-- Acceptance probability of `closenessToUniformTester T` on `p` equals the two-sample acceptance
probability `acceptProb₂ T p (uniformOfFintype α)`. -/
theorem acceptProb_closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    (T : (Fin k → α) → (Fin k → α) → PMF Bool) (p : PMF α) :
    acceptProb (closenessToUniformTester T) p = acceptProb₂ T p (uniformOfFintype α) := by
  rw [acceptProb_eq, acceptProb₂_eq]
  rfl

/-- Every `k`-sample closeness tester induces a `k`-sample uniformity tester at the same proximity
parameter `δ`. -/
theorem isTester_closenessToUniformTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsClosenessTester T δ) :
    IsTester (closenessToUniformTester T) {uniformOfFintype α} δ where
  accept p hp := by
    rw [Set.mem_singleton_iff.mp hp, acceptProb_closenessToUniformTester]
    exact hT.accept _
  reject p hp := by
    rw [acceptProb_closenessToUniformTester]
    exact hT.reject p _ (hp _ (Set.mem_singleton_self _))

/-- **`Ω(√n / δ²)` closeness-testing lower bound** [Paninski2008, Canonne2020]: on any finite
domain `α` of size `n ≥ 2`, every `k`-sample closeness tester with proximity `δ ≤ 1 / 2` satisfies
`n ≤ 810 k² δ⁴`. -/
theorem card_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α) {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {δ : ℝ} (hT : IsClosenessTester T δ)
    (hδ : δ ≤ 1 / 2) : (Fintype.card α : ℝ) ≤ 810 * k ^ 2 * δ ^ 4 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact card_le_of_isTester_uniform_of_two_le h2 (isTester_closenessToUniformTester hT) hδ

end OddUniformity

end Cslib.DistributionTesting
