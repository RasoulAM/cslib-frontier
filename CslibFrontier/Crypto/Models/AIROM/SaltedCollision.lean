/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Collision Resistance in the `BF-ROM` and `AI-ROM`

A salted random oracle `H : K x X -> R` is queried on a uniformly random public salt `a <- K`;
the adversary must output distinct `x != x'` with `H (a, x) = H (a, x')`. Salting defeats offline
preprocessing: the advice can only prepare collisions for few salts.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCollision.collCheck`: run a pair-producing program for salt `a` and
  check for a collision under salt `a`.
* `Cslib.Crypto.AIROM.SaltedCollision.saltedRoCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedCollision.saltedRoCollisionGame`: the salted collision experiment and
  its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCollision.unsaltedCollisionAdversary`: zero-query preprocessing
  adversary demonstrating the unsalted separation.

## Main results

* `Cslib.Crypto.AIROM.SaltedCollision.isQueryBounded_saltedRoCollisionExp`: the experiment adds
  two oracle queries.
* `Cslib.Crypto.AIROM.SaltedCollision.bfrom_saltedRoCollision_le`: concrete `(P, T)`-`BF-ROM`
  bound `P / |K| + (T + 1)^2 / |R|`.
* `Cslib.Crypto.AIROM.SaltedCollision.airom_saltedRoCollision_le`: concrete `(S, T)`-`AI-ROM`
  bound via presampling.
* `Cslib.Crypto.AIROM.SaltedCollision.airom_saltedRoCollision_le_two`: the same bound in the
  regime `(S + slack) * (T + 2) <= P`, i.e. `O(S * T / |K| + T^2 / |R|)`.
* `Cslib.Crypto.AIROM.SaltedCollision.negligible_airom_saltedRoCollision`: asymptotic
  `Negligible` corollary for polynomially bounded `(S, T)`.
* `Cslib.Crypto.AIROM.SaltedCollision.isQueryBounded_unsaltedCollisionAdversary`: the unsalted
  separation adversary makes zero oracle queries.
* `Cslib.Crypto.AIROM.SaltedCollision.succProbability_unsaltedCollision_eq_one`: without salt, a
  zero-query adversary storing one collision succeeds with probability `1`.

## Implementation notes

The `BF-ROM` bound is proved at the level of `cylinderAcc` by induction over the query tree
(private lemma `cylinderAcc_collCheck_le`), tracking the invariant that no known salt-`a` points
collide; salts carrying a fixed point are charged `P / |K|`.

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (salted collision resistance)
-/

public section

namespace Cslib.Crypto.AIROM.SaltedCollision

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {K X R : Type}

/-- Collision check for salt `a`: run `p` to obtain `(x, x')`, query `H (a, x)` and `H (a, x')`,
and accept iff `x != x'` and both answers agree. -/
@[expose] noncomputable def collCheck [DecidableEq X] [DecidableEq R] (a : K)
    (p : ProbOracleComp (fun _ : K × X => R) (X × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let xs ← p
  let y ← ProbOracleComp.query (a, xs.1)
  let y' ← ProbOracleComp.query (a, xs.2)
  return decide (xs.1 ≠ xs.2 ∧ y = y')

/-- Salted collision experiment: sample a uniform salt `a <- K`, run `B a`, and check for a
collision under salt `a`. -/
@[expose] noncomputable def saltedRoCollisionExp [Fintype K] [Nonempty K] [DecidableEq X]
    [DecidableEq R] (B : K → ProbOracleComp (fun _ : K × X => R) (X × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  collCheck a (B a)

/-- The `AI-ROM` salted collision game. -/
@[expose] noncomputable def saltedRoCollisionGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × X) R S K (X × X)) : Game :=
  airomGame saltedRoCollisionExp A

/-- `saltedRoCollisionExp` turns a `T`-query adversary into a `(T + 2)`-query experiment. -/
theorem isQueryBounded_saltedRoCollisionExp [Fintype K] [Nonempty K] [DecidableEq X]
    [DecidableEq R] {T : ℕ} {B : K → ProbOracleComp (fun _ : K × X => R) (X × X)}
    (hB : ∀ a, (B a).IsQueryBounded T) : (saltedRoCollisionExp B).IsQueryBounded (T + 2) := by
  unfold saltedRoCollisionExp collCheck
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (hB a).bind fun xs => (IsQueryBounded.query _).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

section BFROM

variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
  [DecidableEq R]

omit [Fintype K] [DecidableEq K] [Fintype X] [Fintype R] [Nonempty R] in
private theorem collCheck_bind {α : Type} (a : K) (p : ProbOracleComp (fun _ : K × X => R) α)
    (cont : α → ProbOracleComp (fun _ : K × X => R) (X × X)) :
    collCheck a (p >>= cont) = p >>= fun b => collCheck a (cont b) := by
  simp [collCheck, bind_assoc]

/-- No two distinct salt-`a` points of the cylinder `J` share a value under `z`. -/
private def NoColl (a : K) (J : Finset (K × X)) (z : K × X → R) : Prop :=
  ∀ u ∈ J, ∀ v ∈ J, u.1 = a → v.1 = a → u ≠ v → z u ≠ z v

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] in
private theorem noColl_insert {a : K} {J : Finset (K × X)} {z : K × X → R} (hz : NoColl a J z)
    {q : K × X} (hqJ : q ∉ J) {r : R} (hr : r ∉ (J.filter fun u => u.1 = a).image z) :
    NoColl a (insert q J) (Function.update z q r) := by
  have hne {w} (hw : w ∈ J) : w ≠ q := fun h => hqJ (h ▸ hw)
  have hbad {w} (hw : w ∈ J) (ha : w.1 = a) (h : z w = r) :=
    hr (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, h⟩)
  intro u hu v hv hua hva huv
  rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact absurd rfl huv
  · simpa [Function.update_of_ne (hne hv')] using fun h => hbad hv' hva h.symm
  · simpa [Function.update_of_ne (hne hu')] using hbad hu' hua
  · simpa [Function.update_of_ne (hne hu'), Function.update_of_ne (hne hv')] using
      hz u hu' v hv' hua hva huv

private theorem cylinderAcc_query_noColl_le {P : ℕ} (O : BitFixingOracle (K × X) R P) {a : K}
    {m : ℕ} {J : Finset (K × X)} (hJI : Disjoint J O.fixed) {z : K × X → R} (hz : NoColl a J z)
    {q : K × X} (hqI : q ∉ O.fixed) (f : R → ProbOracleComp (fun _ : K × X => R) Bool)
    (ih : ∀ r, ∀ J' : Finset (K × X), Disjoint J' O.fixed → ∀ z', NoColl a J' z' →
      J ⊆ J' → q ∈ J' → z' q = r → (∀ u ∈ J, z' u = z u) →
      cylinderAcc O.toPMF J' z' (f r) ≤
        ((m : ℝ) * (2 * (J'.card : ℝ) + m - 1) / 2) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      (((m + 1 : ℕ) : ℝ) * (2 * (J.card : ℝ) + (m + 1 : ℕ) - 1) / 2) /
        (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hN : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    refine (ih (z q) J hJI z hz Finset.Subset.rfl hqJ rfl fun _ _ => rfl).trans
      (div_le_div_of_nonneg_right (by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) J.card])
        (by positivity))
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set Bad := (J.filter fun u => u.1 = a).image z
  have hBad : (Bad.card : ℝ) ≤ J.card := by
    exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
  set M : ℝ := (m : ℝ) * (2 * (J.card : ℝ) + m + 1) / 2
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (r : R) : cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r) ≤
      (if r ∈ Bad then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
        M / (Fintype.card R : ℝ) ^ (J.card + 1 + 1) := by
    by_cases hr : r ∈ Bad
    · have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q r) (f r)
      rw [O.toPMF_cylinder_toReal hJI', hcard] at h
      exact (ite_eq_left hr).symm ▸ le_add_of_le_of_nonneg h (by positivity)
    · rw [ite_eq_right hr, zero_add]
      have h := ih r (insert q J) hJI' _ (noColl_insert hz hqJ hr) (Finset.subset_insert _ _)
        (Finset.mem_insert_self _ _) (Function.update_self _ _ _)
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hqJ) _ _
      rwa [hcard, show (m : ℝ) * (2 * ((J.card + 1 : ℕ) : ℝ) + m - 1) / 2 = M by
        simp only [M]; push_cast; ring] at h
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    show (Bad.card : ℝ) * (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) +
      (Fintype.card R : ℝ) * (M / (Fintype.card R : ℝ) ^ (J.card + 1 + 1)) =
      ((Bad.card : ℝ) + M) / (Fintype.card R : ℝ) ^ (J.card + 1) by
        rw [pow_succ _ (J.card + 1)]; field_simp]
  gcongr
  linarith [show (J.card : ℝ) + M = (((m + 1 : ℕ) : ℝ) * (2 * (J.card : ℝ) + (m + 1 : ℕ) - 1) / 2)
    by simp only [M]; push_cast; ring]

/-- Cylinder-level salted collision bound for a `k`-query pair-producing program against a
bit-fixing oracle with no fixed point under salt `a`: at most `(k + 2) * (2|J| + k + 1) / (2|R|)`
relative to the cylinder `(J, z)`. -/
private theorem cylinderAcc_collCheck_le {P : ℕ} (O : BitFixingOracle (K × X) R P) {a : K}
    (hfa : ∀ u ∈ O.fixed, u.1 ≠ a) {p : ProbOracleComp (fun _ : K × X => R) (X × X)} {k : ℕ}
    (hp : p.IsQueryBounded k) :
    ∀ J : Finset (K × X), Disjoint J O.fixed → ∀ z : K × X → R, NoColl a J z →
      cylinderAcc O.toPMF J z (collCheck a p) ≤
        (((k + 2 : ℕ) : ℝ) * (2 * (J.card : ℝ) + (k + 2 : ℕ) - 1) / 2) /
          (Fintype.card R : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure xs n =>
    intro J hJI z hz
    rw [show collCheck a (pure xs) = OracleComp.query (Sum.inr (a, xs.1)) >>= fun y =>
        OracleComp.query (Sum.inr (a, xs.2)) >>= fun y' => pure (decide (xs.1 ≠ xs.2 ∧ y = y')) by
      simp [collCheck, ProbOracleComp.query]]
    refine (cylinderAcc_query_noColl_le (m := 1) O hJI hz (fun h => hfa _ h rfl) _
      fun y J₁ hJ₁ z₁ hz₁ _ h1m h1z _ => cylinderAcc_query_noColl_le (m := 0) O hJ₁ hz₁
        (fun h => hfa _ h rfl) _ fun y' J₂ _ z₂ hz₂ hsub h2m h2z hag => by
          rw [decide_eq_false fun ⟨hne, heq⟩ => hz₂ _ (hsub h1m) _ h2m rfl rfl
            (fun e => hne (congrArg Prod.snd e)) (by rw [hag _ h1m, h1z, h2z, heq]),
            cylinderAcc_pure_false]; simp).trans (div_le_div_of_nonneg_right (by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) J.card])
      (by positivity))
  | liftBind q cont n _ ih =>
    intro J hJI z hz; rw [collCheck_bind]
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl]; simp only [Sum.elim_inl, add_zero]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq (by simp; field_simp)
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        rw [cylinderAcc_query_inr_fixed O.toPMF J z hs hqI]
        exact (ih _ J hJI z hz).trans (div_le_div_of_nonneg_right (by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) J.card])
          (by positivity))
      · exact cylinderAcc_query_noColl_le O hJI hz hqI _ fun r J' hJ' z' hz' _ _ _ _ =>
          ih r J' hJ' z' hz'

private theorem bfrom_saltedRoCollision_eq_avg {P : ℕ} (O : BitFixingOracle (K × X) R P)
    [Nonempty K] (B : K → ProbOracleComp (fun _ : K × X => R) (X × X)) :
    (Game.succProbability (bfromGame O saltedRoCollisionExp B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, Pr[evalAgainstOracle O.toPMF (collCheck a (B a))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × X → R) :
      Pr[(saltedRoCollisionExp B).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ a : K, Pr[(collCheck a (B a)).run fun x => pure (H x)] := by
    unfold saltedRoCollisionExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring

/-- **BF-ROM Salted Collision Bound.** Against any `P`-bit-fixing oracle `O`, every `T`-query
algorithm given a uniform salt `a <- K` finds a salt-`a` collision with probability at most
`P / |K| + (T + 1)^2 / |R|`. -/
theorem bfrom_saltedRoCollision_le [Nonempty K] {P T : ℕ} (O : BitFixingOracle (K × X) R P)
    (B : K → ProbOracleComp (fun _ : K × X => R) (X × X)) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedRoCollisionExp B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [bfrom_saltedRoCollision_eq_avg]
  let img : Finset K := O.fixed.image Prod.fst
  calc (Fintype.card K : ℝ)⁻¹ * ∑ a : K, Pr[evalAgainstOracle O.toPMF (collCheck a (B a))]
      ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
          ((if a ∈ img then (1 : ℝ) else 0) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ)) := by
        gcongr with a
        by_cases ha : a ∈ img
        · rw [ite_eq_left ha]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right ha, zero_add]
          have hfa : ∀ u ∈ O.fixed, u.1 ≠ a := fun u hu h =>
            ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
          have h0 := cylinderAcc_collCheck_le O hfa (hB a) ∅ (Finset.disjoint_empty_left _) O.vals
            (fun u hu => absurd hu (Finset.notMem_empty _))
          rw [cylinderAcc_empty, Finset.card_empty, zero_add, pow_one] at h0
          exact h0.trans (div_le_div_of_nonneg_right (by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) T]) (by positivity))
    _ = (img.card : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul, inv_mul_eq_div]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

end BFROM

section AIROM

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] [DecidableEq R]

/-- **AI-ROM Salted Collision Bound.** Every `(S, T)`-`AI-ROM` adversary finds a collision under
a uniform salt with probability at most
`exp(log 2 * (S + slack) * (T + 2) / P) * (P / |K| + (T + 1)^2 / |R|) + 2 ^ (-slack)`. -/
theorem airom_saltedRoCollision_le {S T P : ℕ} (A : AIROMAdversary (K × X) R S K (X × X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedRoCollisionGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedRoCollisionGame
  exact airom_to_bfrom_search_of_le saltedRoCollisionExp
    (fun _ hB => isQueryBounded_saltedRoCollisionExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedRoCollision_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Collision Bound in the Standard Regime `(S + slack) * (T + 2) <= P`.** With
`P = (S + slack) * (T + 2)` this is the `O(S * T / |K| + T^2 / |R|)` salted bound. -/
theorem airom_saltedRoCollision_le_two {S T P : ℕ} (A : AIROMAdversary (K × X) R S K (X × X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedRoCollisionGame A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (K × X) R P T saltedRoCollisionExp : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℝ) ^ 2) / (Fintype.card R : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
      ((T + 1 : ℝ≥0) ^ 2) / (Fintype.card R : ℝ≥0)
    have hle : bfromMaxSucc (K × X) R P T saltedRoCollisionExp ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedRoCollision_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedRoCollisionGame
  exact (airom_to_bfrom_search_two saltedRoCollisionExp
    (fun _ hB => isQueryBounded_saltedRoCollisionExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

end AIROM

/-- **Asymptotic `AI-ROM` Salted Collision Resistance.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded advice and queries has negligible salted collision
probability whenever `2 ^ n <= |K n|` and `2 ^ n <= |R n|`. -/
theorem negligible_airom_saltedRoCollision {K X R : ℕ → Type} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardK : ∀ n, 2 ^ n ≤ Fintype.card (K n)) (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n) (X n × X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedRoCollisionGame (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 2)
  let Q : ℕ → ℕ := fun n => P n + (T n + 1) * (T n + 1)
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add (.const 2))).add
      ((hT.add (.const 1)).mul (hT.add (.const 1)))
  have hle : ∀ n, Game.succProbability (saltedRoCollisionGame (A n)) ≤
      (2 : ℝ≥0) * (((Q n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    have hb := airom_saltedRoCollision_le_two (A n) (hA n) (P := P n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (le_of_eq (by simp only [P]; push_cast; ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hcardK n
    have hR : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
    have hsum : (P n : ℝ) / (Fintype.card (K n) : ℝ) +
        ((T n + 1 : ℝ) ^ 2) / (Fintype.card (R n) : ℝ) ≤
        ((Q n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      calc _ ≤ (P n : ℝ) / (2 : ℝ) ^ n + ((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
            gcongr
        _ = _ := by rw [← add_div]; simp only [Q]; push_cast; ring
    rw [← NNReal.coe_le_coe]
    refine hb.trans ?_
    push_cast at hsum ⊢
    linarith
  negligible using hle

/-! ### Unsalted Separation -/

/-- Zero-query unsalted collision adversary (salt space `Unit`): the advice stores a colliding pair
of `H ((), _)` (when one exists), and the online stage outputs it without any oracle query. -/
@[expose] noncomputable def unsaltedCollisionAdversary [Fintype X] [Nonempty X] {S : ℕ}
    (hS : Fintype.card (X × X) ≤ 2 ^ S) : AIROMAdversary (Unit × X) R S Unit (X × X) :=
  open scoped Classical in
  let hcard : Fintype.card (X × X) ≤ Fintype.card (BitString S) := by simpa using hS
  let emb : (X × X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let coll (H : Unit × X → R) : X × X :=
    if h : ∃ p : X × X, p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) then Classical.choose h
    else Classical.arbitrary _
  { preprocess := fun H => emb (coll H)
    online := fun σ _ => pure (Function.invFun emb σ) }

/-- `unsaltedCollisionAdversary` makes zero oracle queries on every advice string and challenge. -/
theorem isQueryBounded_unsaltedCollisionAdversary [Fintype X] [Nonempty X] {S : ℕ}
    (hS : Fintype.card (X × X) ≤ 2 ^ S) :
    (unsaltedCollisionAdversary (R := R) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted separation.** Without salt (`K = Unit`), whenever `|R| < |X|` and the advice can
store one pair (`|X x X| <= 2 ^ S`), the zero-query `unsaltedCollisionAdversary` finds a collision
with probability `1`, in contrast to the salted bounds above. -/
theorem succProbability_unsaltedCollision_eq_one [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (hS : Fintype.card (X × X) ≤ 2 ^ S)
    (hXR : Fintype.card R < Fintype.card X) :
    Game.succProbability (saltedRoCollisionGame (unsaltedCollisionAdversary (R := R) hS)) = 1 := by
  classical
  have hcard : Fintype.card (X × X) ≤ Fintype.card (BitString S) := by simpa using hS
  let emb : (X × X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : saltedRoCollisionGame (unsaltedCollisionAdversary (R := R) hS) = PMF.pure true := by
    unfold saltedRoCollisionGame airomGame saltedRoCollisionExp collCheck unsaltedCollisionAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨x, y, hxy, hH⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => H ((), x)) hXR
    have hex : ∃ p : X × X, p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) := ⟨(x, y), hxy, hH⟩
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    rw [Function.leftInverse_invFun emb.injective, dite_eq_left hex]
    simp [h1, h2]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Non-vacuity witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 8 × Fin 2) (Fin 16) 2)
      saltedRoCollisionExp fun _ => pure (0, 1)) : ℝ) ≤ 1 / 2 :=
  (bfrom_saltedRoCollision_le _ _ fun _ => .pure _ 1).trans_eq (by simp; norm_num)

private example :
    Game.succProbability (saltedRoCollisionGame
      (unsaltedCollisionAdversary (X := Fin 3) (R := Fin 2) (S := 4) (by decide))) = 1 :=
  succProbability_unsaltedCollision_eq_one _ (by decide)

end Cslib.Crypto.AIROM.SaltedCollision
