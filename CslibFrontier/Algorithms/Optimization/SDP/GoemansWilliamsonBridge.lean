/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.BasicCSP
public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import CslibFrontier.Algorithms.Lean.MaxTwoSAT.GoemansWilliamson
public import CslibFrontier.Algorithms.Lean.MaxDicut.GoemansWilliamson
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.InnerProductSpace.GramMatrix -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specialization of the Basic CSP SDP to Goemans-Williamson relaxations

This module bridges Raghavendra's canonical Basic SDP (`LC`) relaxation from
`CslibFrontier.Algorithms.Optimization.SDP.BasicCSP` onto the three Goemans-Williamson SDP
modules in `CslibFrontier.Algorithms.Lean`:

1. **MAX-CUT (`MaxCut.GoemansWilliamson`):** exact equality of integral values and SDP values
   (`sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt`, [Raghavendra2009Thesis, Lemma 4.1.3, p. 63]) and
   `HasRoundingRatio α_GW`.
2. **MAX-2SAT (`MaxTwoSAT.GoemansWilliamson`):** exact integral equality, exact objective equality
   on every Basic SDP solution, exact SDP value equality with the clause-local triangle-inequality
   (`BS`) relaxation ([Raghavendra2009Thesis, Lemma 4.1.2 and Remark 4.6.1, pp. 61--62]),
   domination over triangle-free `(P')`, strict separation witness (`1 < 9 / 8`), and
   `HasRoundingRatio α_GW`.
3. **MAX-DICUT (`MaxDicut.GoemansWilliamson`):** exact integral equality, exact objective equality
   on every Basic SDP solution, exact SDP value equality with arc-local triangle-inequality (`BS`),
   exact equality with unconstrained `(P'')` on balanced (Eulerian) digraphs, domination on general
   digraphs, strict unbalanced separation witness (`2 < 9 / 4`), and `HasRoundingRatio β_GW`
   (upgrading to `α_GW` on balanced digraphs).

## Main definitions

* `Cslib.Algorithms.Optimization.SDP.boolSign`, `BooleanSdpSolution`, `BooleanTwoSdpSolution`:
  Boolean `{±1}` (`LC-BIN`) and constraint-local triangle-inequality 2-CSP (`BS`) relaxations
  [Raghavendra2009Thesis, Lemmas 4.1.1--4.1.2].
* `Cslib.Algorithms.Optimization.SDP.BasicSdpSolution.toOptionVec`: canonical `Option V → E`
  unit-vector extraction (`none ↦ b₀`, `some i ↦ b_{i, true} - b_{i, false}`).
* `Cslib.Algorithms.Optimization.SDP.maxCutGCSP`, `maxCutGwSdpOpt`: canonical `WeightedGCSP`
  encoding of weighted MAX-CUT and its Goemans-Williamson SDP optimum.
* `Cslib.Algorithms.Optimization.SDP.maxTwoSatGCSP`, `SatisfiesSatTriangle`, `maxTwoSatGwSdpOpt`,
  `maxTwoSatBsSdpOpt`: MAX-2SAT encoding and SDP optima.
* `Cslib.Algorithms.Optimization.SDP.maxDicutGCSP`, `SatisfiesDicutTriangle`, `maxDicutGwSdpOpt`,
  `maxDicutBsSdpOpt`: MAX-DICUT encoding and SDP optima.

## Main results

* `Cslib.Algorithms.Optimization.SDP.BasicSdpSolution.equivBooleanSdp`,
  `BooleanSdpSolution.equivBooleanTwoSdp`, `BasicSdpSolution.equivBooleanTwoSdp`: exact bijections
  between `LC`, `LC-BIN`, and Boolean 2-CSP `BS` [Raghavendra2009Thesis, Lemmas 4.1.1--4.1.2].
* `Cslib.Algorithms.Optimization.SDP.eval_maxCutGCSP`, `obj_maxCutGCSP`,
  `sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt`, `hasRoundingRatio_maxCutGCSP`: exact MAX-CUT bridge
  [Raghavendra2009Thesis, Lemma 4.1.3] and `α_GW` rounding ratio.
* `Cslib.Algorithms.Optimization.SDP.eval_maxTwoSatGCSP`, `obj_maxTwoSatGCSP`,
  `sdpValue_maxTwoSatGCSP_eq_bsOpt`, `sdpValue_maxTwoSatGCSP_le_gwOpt`,
  `maxTwoSat_basicSdp_lt_gwSdp`, `hasRoundingRatio_maxTwoSatGCSP`: MAX-2SAT bridge, strict
  separation from triangle-free `(P')`, and `α_GW` rounding ratio.
* `Cslib.Algorithms.Optimization.SDP.eval_maxDicutGCSP`, `obj_maxDicutGCSP`,
  `sdpValue_maxDicutGCSP_eq_bsOpt`, `sdpValue_maxDicutGCSP_eq_gwOpt_of_isBalancedDigraph`,
  `maxDicut_basicSdp_lt_gwSdp`, `hasRoundingRatio_maxDicutGCSP`: MAX-DICUT bridge, balanced exact
  equality, strict unbalanced separation, and `β_GW` / `α_GW` rounding ratios.

## References

* [P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their Limits*
  ][Raghavendra2009Thesis], Section 4.6 (Lemmas 4.1.1--4.1.3 and Remark 4.6.1, pp. 60--63).
* [M. X. Goemans, D. P. Williamson, *Improved Approximation Algorithms for Maximum Cut and
  Satisfiability Problems Using Semidefinite Programming*][GoemansWilliamson1995], Sections 2, 3,
  7.2.1, and 7.3.
-/

public section

open Finset Set Cslib.Logic.PL
open Cslib.Algorithms.Lean
open scoped RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP

/-! ### Boolean `{±1}` (`LC-BIN`) and 2-CSP (`BS`) equivalences (Thesis Lemmas 4.1.1--4.1.2) -/

/-- Sign encoding of Booleans matching Goemans-Williamson (`true ↦ 1`, `false ↦ -1`, opposite to
`Cslib.BitString.signVal`, which uses the Fourier convention `false ↦ 1`, `true ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- `boolSign true = 1`. -/
@[simp, scoped grind =] theorem boolSign_true : boolSign true = 1 := rfl
/-- `boolSign false = -1`. -/
@[simp, scoped grind =] theorem boolSign_false : boolSign false = -1 := rfl
/-- Every Boolean sign squares to `1`. -/
@[simp, scoped grind =] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num
/-- Negating a Boolean flips its sign. -/
@[simp, scoped grind =] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num

private theorem inner_self_eq_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : F} (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

private theorem half_add_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (x y : F) :
    (1 / 2 : ℝ) • ((x + y) + (x + -y)) = x := by
  simp only [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ, smul_smul]
  norm_num

/-- A feasible solution to Raghavendra's Boolean `{±1}` Basic SDP relaxation (`LC-BIN`)
[Raghavendra2009Thesis, Section 4.6, p. 60]. -/
@[ext] structure BooleanSdpSolution {V : Type*} {k : ℕ}
    (I : WeightedGCSP V Bool k) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Distinguished unit anchor vector `b₀`. -/
  unitVec : E
  /-- Unit `{±1}`-relaxation vector `v_i` for each variable `i`. -/
  vec : V → E
  /-- Local probability distribution `μ_c` over `Fin k → Bool` for each constraint `c`. -/
  localDist : Fin I.constraints.length → (Fin k → Bool) → ℝ
  /-- Unit norm of `b₀`. -/
  unitVec_norm : ‖unitVec‖ = 1
  /-- Unit norm of every `v_i`. -/
  vec_norm : ∀ i, ‖vec i‖ = 1
  /-- Nonnegativity of local distributions. -/
  localDist_nonneg : ∀ c x, 0 ≤ localDist c x
  /-- Normalization of local distributions. -/
  localDist_sum_eq_one : ∀ c, ∑ x : Fin k → Bool, localDist c x = 1
  /-- First-moment consistency: `⟪v_{scope r}, b₀⟫ = E_{μ_c}[sign(x_r)]`. -/
  inner_vec_unitVec : ∀ (c : Fin I.constraints.length) (r : Fin k),
    ⟪vec ((I.constraints.get c).scope r), unitVec⟫ =
      ∑ x : Fin k → Bool, localDist c x * boolSign (x r)
  /-- Second-moment consistency: `⟪v_{scope r}, v_{scope s}⟫ = E_{μ_c}[sign(x_r) sign(x_s)]`. -/
  inner_vec_vec : ∀ (c : Fin I.constraints.length) (r s : Fin k),
    ⟪vec ((I.constraints.get c).scope r), vec ((I.constraints.get c).scope s)⟫ =
      ∑ x : Fin k → Bool, localDist c x * (boolSign (x r) * boolSign (x s))

section BooleanEquiv

variable {V : Type*} {k : ℕ} {I : WeightedGCSP V Bool k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Objective value of a Boolean `LC-BIN` solution. -/
noncomputable def BooleanSdpSolution.obj (B : BooleanSdpSolution I E) : ℝ :=
  ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
    ∑ x : Fin k → Bool, B.localDist c x * (I.constraints.get c).payoff x

/-- Definitional formula for `BooleanSdpSolution.obj`. -/
theorem BooleanSdpSolution.obj_def (B : BooleanSdpSolution I E) :
    B.obj = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ x : Fin k → Bool, B.localDist c x * (I.constraints.get c).payoff x := by rfl

private theorem BooleanSdpSolution.toBasicSdp_vec_orth (B : BooleanSdpSolution I E)
    (i : V) {a b : Bool} (hab : a ≠ b) :
    ⟪(1 / 2 : ℝ) • (B.unitVec + boolSign a • B.vec i),
      (1 / 2 : ℝ) • (B.unitVec + boolSign b • B.vec i)⟫ = 0 := by
  cases a <;> cases b <;> try exact absurd rfl hab
  all_goals
    simp only [boolSign_false, boolSign_true, neg_smul, one_smul, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, real_inner_comm B.unitVec (B.vec i),
      inner_self_eq_one B.unitVec_norm, inner_self_eq_one (B.vec_norm i)]
    ring

private theorem BooleanSdpSolution.toBasicSdp_inner_eq (B : BooleanSdpSolution I E)
    (c : Fin I.constraints.length) (r s : Fin k) (a b : Bool) :
    ⟪(1 / 2 : ℝ) • (B.unitVec + boolSign a • B.vec ((I.constraints.get c).scope r)),
      (1 / 2 : ℝ) • (B.unitVec + boolSign b • B.vec ((I.constraints.get c).scope s))⟫ =
      localPairProb (B.localDist c) r s a b := by
  have hexp :
      ⟪(1 / 2 : ℝ) • (B.unitVec + boolSign a • B.vec ((I.constraints.get c).scope r)),
        (1 / 2 : ℝ) • (B.unitVec + boolSign b • B.vec ((I.constraints.get c).scope s))⟫ =
        (1 + boolSign a * ⟪B.vec ((I.constraints.get c).scope r), B.unitVec⟫ +
          boolSign b * ⟪B.vec ((I.constraints.get c).scope s), B.unitVec⟫ +
          boolSign a * boolSign b *
            ⟪B.vec ((I.constraints.get c).scope r), B.vec ((I.constraints.get c).scope s)⟫) /
          4 := by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      starRingEnd_apply, star_trivial, inner_self_eq_one B.unitVec_norm, real_inner_comm B.unitVec]
    ring
  rw [hexp, B.inner_vec_unitVec c r, B.inner_vec_unitVec c s, B.inner_vec_vec c r s,
    localPairProb_def, ← B.localDist_sum_eq_one c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases a <;> cases b <;> cases x r <;> cases x s <;> norm_num <;> ring

/-- Convert a Boolean `LC-BIN` solution to a `BasicSdpSolution` via
`b_{i, a} = (1 / 2) • (b₀ + boolSign a • v_i)` [Raghavendra2009Thesis, Lemma 4.1.1]. -/
noncomputable def BooleanSdpSolution.toBasicSdp (B : BooleanSdpSolution I E) :
    BasicSdpSolution I E where
  unitVec := B.unitVec
  vec i a := (1 / 2 : ℝ) • (B.unitVec + boolSign a • B.vec i)
  localDist := B.localDist
  unitVec_norm := B.unitVec_norm
  vec_orth i _ _ hab := B.toBasicSdp_vec_orth i hab
  sum_vec_eq_unitVec i := by
    rw [Fintype.sum_bool]
    simpa only [boolSign_true, boolSign_false, one_smul, neg_smul, ← smul_add] using
      half_add_eq B.unitVec (B.vec i)
  localDist_nonneg := B.localDist_nonneg
  localDist_sum_eq_one := B.localDist_sum_eq_one
  inner_eq_localPairProb := B.toBasicSdp_inner_eq

/-- `toBasicSdp` preserves the anchor vector. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBasicSdp_unitVec (B : BooleanSdpSolution I E) :
    B.toBasicSdp.unitVec = B.unitVec := by rfl

/-- Variable-value vectors of `B.toBasicSdp`. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBasicSdp_vec (B : BooleanSdpSolution I E)
    (i : V) (a : Bool) : B.toBasicSdp.vec i a = (1 / 2 : ℝ) • (B.unitVec + boolSign a • B.vec i) :=
  by rfl

/-- `toBasicSdp` preserves local distributions. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBasicSdp_localDist
    (B : BooleanSdpSolution I E) : B.toBasicSdp.localDist = B.localDist := by rfl

/-- `toBasicSdp` preserves the objective identically. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBasicSdp_obj (B : BooleanSdpSolution I E) :
    B.toBasicSdp.obj = B.obj := by
  rw [BasicSdpSolution.obj_def, BooleanSdpSolution.obj, toBasicSdp]

/-- Convert a Boolean `BasicSdpSolution` to a `BooleanSdpSolution` (`LC-BIN`) via
`v_i = b_{i, true} - b_{i, false}` [Raghavendra2009Thesis, Lemma 4.1.1]. -/
noncomputable def BasicSdpSolution.toBooleanSdp (S : BasicSdpSolution I E) :
    BooleanSdpSolution I E where
  unitVec := S.unitVec
  vec i := S.vec i true - S.vec i false
  localDist := S.localDist
  unitVec_norm := S.unitVec_norm
  vec_norm i := by
    have hsq : ‖S.vec i true - S.vec i false‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, S.vec_orth i true false (by decide)]
      linarith [Fintype.sum_bool (fun a => ‖S.vec i a‖ ^ 2) ▸ S.sum_norm_sq_vec i]
    nlinarith [norm_nonneg (S.vec i true - S.vec i false)]
  localDist_nonneg := S.localDist_nonneg
  localDist_sum_eq_one := S.localDist_sum_eq_one
  inner_vec_unitVec c r := by
    rw [inner_sub_left, S.inner_vec_unitVec, S.inner_vec_unitVec,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      S.inner_eq_localPairProb c r r true true, S.inner_eq_localPairProb c r r false false,
      localPairProb_def, localPairProb_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases x r <;> simp
  inner_vec_vec c r s := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      S.inner_eq_localPairProb c r s true true, S.inner_eq_localPairProb c r s true false,
      S.inner_eq_localPairProb c r s false true, S.inner_eq_localPairProb c r s false false,
      localPairProb_def, localPairProb_def, localPairProb_def, localPairProb_def,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by cases x r <;> cases x s <;> simp

/-- `toBooleanSdp` preserves the anchor vector. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toBooleanSdp_unitVec (S : BasicSdpSolution I E) :
    S.toBooleanSdp.unitVec = S.unitVec := by rfl

/-- `{±1}`-relaxation vectors of `S.toBooleanSdp`: `v_i = b_{i, true} - b_{i, false}`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toBooleanSdp_vec (S : BasicSdpSolution I E)
    (i : V) : S.toBooleanSdp.vec i = S.vec i true - S.vec i false := by rfl

/-- `toBooleanSdp` preserves local distributions. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toBooleanSdp_localDist (S : BasicSdpSolution I E) :
    S.toBooleanSdp.localDist = S.localDist := by rfl

/-- `toBooleanSdp` preserves the objective identically. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toBooleanSdp_obj (S : BasicSdpSolution I E) :
    S.toBooleanSdp.obj = S.obj := by
  rw [BasicSdpSolution.obj_def, BooleanSdpSolution.obj, toBooleanSdp]

/-- **Exact equivalence between `LC` and `LC-BIN`** [Raghavendra2009Thesis, Lemma 4.1.1, p. 61]. -/
noncomputable def BasicSdpSolution.equivBooleanSdp (I : WeightedGCSP V Bool k) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BasicSdpSolution I E ≃ BooleanSdpSolution I E where
  toFun := BasicSdpSolution.toBooleanSdp
  invFun := BooleanSdpSolution.toBasicSdp
  left_inv S := by
    ext i a
    · rfl
    · have hsi : S.vec i true + S.vec i false = S.unitVec := by
        simpa [Fintype.sum_bool] using S.sum_vec_eq_unitVec i
      cases a
      · simpa only [BooleanSdpSolution.toBasicSdp_vec, BasicSdpSolution.toBooleanSdp_unitVec,
          BasicSdpSolution.toBooleanSdp_vec, boolSign_false, neg_smul, one_smul, ← hsi,
          sub_eq_add_neg, neg_add, neg_neg, add_comm (S.vec i true) (S.vec i false),
          add_comm (-S.vec i true) (S.vec i false)] using
          half_add_eq (S.vec i false) (S.vec i true)
      · simpa only [BooleanSdpSolution.toBasicSdp_vec, BasicSdpSolution.toBooleanSdp_unitVec,
          BasicSdpSolution.toBooleanSdp_vec, boolSign_true, one_smul, ← hsi, sub_eq_add_neg] using
          half_add_eq (S.vec i true) (S.vec i false)
    · rfl
  right_inv B := by
    ext i
    · rfl
    · rw [BasicSdpSolution.toBooleanSdp_vec, BooleanSdpSolution.toBasicSdp_vec,
        BooleanSdpSolution.toBasicSdp_vec, boolSign_true, boolSign_false, one_smul, neg_smul,
        ← smul_sub]
      simpa only [one_smul, sub_eq_add_neg, neg_add, neg_neg, add_comm B.unitVec (B.vec i),
        add_comm (-B.unitVec) (B.vec i)] using half_add_eq (B.vec i) B.unitVec
    · rfl

/-- Forward map of `BasicSdpSolution.equivBooleanSdp`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.equivBooleanSdp_apply (S : BasicSdpSolution I E) :
    BasicSdpSolution.equivBooleanSdp I E S = S.toBooleanSdp := by rfl

/-- Inverse map of `BasicSdpSolution.equivBooleanSdp`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.equivBooleanSdp_symm_apply
    (B : BooleanSdpSolution I E) : (BasicSdpSolution.equivBooleanSdp I E).symm B = B.toBasicSdp :=
  by rfl

end BooleanEquiv

/-- A feasible solution to Raghavendra's Boolean 2-CSP relaxation (`BS`) with constraint-local
triangle inequalities `⟪b₀ ± v_i, b₀ ± v_j⟫ ≥ 0`
[Raghavendra2009Thesis, Section 4.6, Lemma 4.1.2 and Remark 4.6.1, pp. 61--62]. -/
@[ext] structure BooleanTwoSdpSolution {V : Type*}
    (I : WeightedGCSP V Bool 2) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Distinguished unit anchor vector `b₀`. -/
  unitVec : E
  /-- Unit vector `v_i` for each variable `i`. -/
  vec : V → E
  /-- Unit norm of `b₀`. -/
  unitVec_norm : ‖unitVec‖ = 1
  /-- Unit norm of every `v_i`. -/
  vec_norm : ∀ i, ‖vec i‖ = 1
  /-- Constraint-local triangle inequalities `⟪b₀ ± v_{scope 0}, b₀ ± v_{scope 1}⟫ ≥ 0`. -/
  triangle : ∀ (c : Fin I.constraints.length) (a b : Bool),
    0 ≤ ⟪unitVec + boolSign a • vec ((I.constraints.get c).scope 0),
          unitVec + boolSign b • vec ((I.constraints.get c).scope 1)⟫

section BooleanTwoEquiv

variable {V : Type*} {I : WeightedGCSP V Bool 2}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Objective value of a Boolean 2-CSP `BS` solution. -/
noncomputable def BooleanTwoSdpSolution.obj (T : BooleanTwoSdpSolution I E) : ℝ :=
  ∑ c : Fin I.constraints.length,
    (I.constraints.get c).weight *
      ∑ a : Bool, ∑ b : Bool,
        (I.constraints.get c).payoff ![a, b] *
          (⟪T.unitVec + boolSign a • T.vec ((I.constraints.get c).scope 0),
             T.unitVec + boolSign b • T.vec ((I.constraints.get c).scope 1)⟫ / 4)

/-- Definitional formula for `BooleanTwoSdpSolution.obj`. -/
theorem BooleanTwoSdpSolution.obj_def (T : BooleanTwoSdpSolution I E) :
    T.obj = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ a : Bool, ∑ b : Bool, (I.constraints.get c).payoff ![a, b] *
        (⟪T.unitVec + boolSign a • T.vec ((I.constraints.get c).scope 0),
           T.unitVec + boolSign b • T.vec ((I.constraints.get c).scope 1)⟫ / 4) := by rfl

private theorem sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  rfl

/-- Convert a Boolean 2-CSP `BS` solution to `LC-BIN` via
`μ_c(a, b) = ⟪b₀ + sign(a) v_i, b₀ + sign(b) v_j⟫ / 4` [Raghavendra2009Thesis, Lemma 4.1.2]. -/
noncomputable def BooleanTwoSdpSolution.toBooleanSdp (T : BooleanTwoSdpSolution I E) :
    BooleanSdpSolution I E where
  unitVec := T.unitVec
  vec := T.vec
  localDist c x :=
    ⟪T.unitVec + boolSign (x 0) • T.vec ((I.constraints.get c).scope 0),
      T.unitVec + boolSign (x 1) • T.vec ((I.constraints.get c).scope 1)⟫ / 4
  unitVec_norm := T.unitVec_norm
  vec_norm := T.vec_norm
  localDist_nonneg c x := div_nonneg (T.triangle c (x 0) (x 1)) (by norm_num)
  localDist_sum_eq_one c := by
    rw [sum_fin_two_bool]
    simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      boolSign_true, boolSign_false, one_smul, neg_smul, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, inner_self_eq_one T.unitVec_norm]
    ring
  inner_vec_unitVec c r := by
    rw [sum_fin_two_bool]
    fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fintype.sum_bool, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, boolSign_true, boolSign_false,
        one_smul, neg_smul, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_comm T.unitVec, inner_self_eq_one T.unitVec_norm] <;> ring
  inner_vec_vec c r s := by
    rw [sum_fin_two_bool]
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fintype.sum_bool, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, boolSign_true, boolSign_false,
        one_smul, neg_smul, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_comm T.unitVec, real_inner_comm (T.vec ((I.constraints.get c).scope 1))
          (T.vec ((I.constraints.get c).scope 0)), inner_self_eq_one T.unitVec_norm,
        inner_self_eq_one (T.vec_norm _)] <;> ring

/-- `toBooleanSdp` preserves the anchor vector. -/
@[simp, scoped grind =] theorem BooleanTwoSdpSolution.toBooleanSdp_unitVec
    (T : BooleanTwoSdpSolution I E) : T.toBooleanSdp.unitVec = T.unitVec := by rfl

/-- `toBooleanSdp` preserves variable vectors. -/
@[simp, scoped grind =] theorem BooleanTwoSdpSolution.toBooleanSdp_vec
    (T : BooleanTwoSdpSolution I E) : T.toBooleanSdp.vec = T.vec := by rfl

/-- Local distributions induced by `BooleanTwoSdpSolution.toBooleanSdp`. -/
@[simp, scoped grind =] theorem BooleanTwoSdpSolution.toBooleanSdp_localDist
    (T : BooleanTwoSdpSolution I E) (c : Fin I.constraints.length) (x : Fin 2 → Bool) :
    T.toBooleanSdp.localDist c x =
      ⟪T.unitVec + boolSign (x 0) • T.vec ((I.constraints.get c).scope 0),
        T.unitVec + boolSign (x 1) • T.vec ((I.constraints.get c).scope 1)⟫ / 4 := by rfl

/-- `toBooleanSdp` preserves the objective identically. -/
@[simp, scoped grind =] theorem BooleanTwoSdpSolution.toBooleanSdp_obj
    (T : BooleanTwoSdpSolution I E) : T.toBooleanSdp.obj = T.obj := by
  simp only [BooleanSdpSolution.obj, BooleanTwoSdpSolution.obj, BooleanTwoSdpSolution.toBooleanSdp]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [sum_fin_two_bool]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Convert a Boolean 2-CSP `BS` solution directly to `BasicSdpSolution`. -/
noncomputable def BooleanTwoSdpSolution.toBasicSdp (T : BooleanTwoSdpSolution I E) :
    BasicSdpSolution I E := T.toBooleanSdp.toBasicSdp

/-- Definitional formula for `BooleanTwoSdpSolution.toBasicSdp`. -/
theorem BooleanTwoSdpSolution.toBasicSdp_def (T : BooleanTwoSdpSolution I E) :
    T.toBasicSdp = T.toBooleanSdp.toBasicSdp := by rfl

/-- `toBasicSdp` preserves the objective identically. -/
@[simp, scoped grind =] theorem BooleanTwoSdpSolution.toBasicSdp_obj
    (T : BooleanTwoSdpSolution I E) : T.toBasicSdp.obj = T.obj := by
  rw [toBasicSdp, BooleanSdpSolution.toBasicSdp_obj, toBooleanSdp_obj]

/-- Convert a Boolean 2-CSP `LC-BIN` solution to a `BS` solution
[Raghavendra2009Thesis, Lemma 4.1.2, pp. 61--62]. -/
noncomputable def BooleanSdpSolution.toBooleanTwoSdp (B : BooleanSdpSolution I E) :
    BooleanTwoSdpSolution I E where
  unitVec := B.unitVec
  vec := B.vec
  unitVec_norm := B.unitVec_norm
  vec_norm := B.vec_norm
  triangle c a b := by
    have hpair := B.toBasicSdp.inner_eq_localPairProb c 0 1 a b
    have hnn : 0 ≤ localPairProb (B.localDist c) 0 1 a b :=
      localPairProb_nonneg (B.localDist_nonneg c) ..
    simp only [BooleanSdpSolution.toBasicSdp, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial] at hpair
    linarith

private theorem BooleanSdpSolution.bs_inner_eq_localDist
    (B : BooleanSdpSolution I E) (c : Fin I.constraints.length) (a b : Bool) :
    ⟪B.unitVec + boolSign a • B.vec ((I.constraints.get c).scope 0),
      B.unitVec + boolSign b • B.vec ((I.constraints.get c).scope 1)⟫ / 4 =
      B.localDist c ![a, b] := by
  have hpair := B.toBasicSdp.inner_eq_localPairProb c 0 1 a b
  simp only [BooleanSdpSolution.toBasicSdp, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial] at hpair
  have hval : localPairProb (B.localDist c) 0 1 a b = B.localDist c ![a, b] := by
    rw [localPairProb_def, sum_fin_two_bool]
    cases a <;> cases b <;> simp
  linarith

/-- `toBooleanTwoSdp` preserves the anchor vector. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBooleanTwoSdp_unitVec
    (B : BooleanSdpSolution I E) : B.toBooleanTwoSdp.unitVec = B.unitVec := by rfl

/-- `toBooleanTwoSdp` preserves variable vectors. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBooleanTwoSdp_vec
    (B : BooleanSdpSolution I E) : B.toBooleanTwoSdp.vec = B.vec := by rfl

/-- `toBooleanTwoSdp` preserves the objective identically. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.toBooleanTwoSdp_obj
    (B : BooleanSdpSolution I E) : B.toBooleanTwoSdp.obj = B.obj := by
  simp only [BooleanTwoSdpSolution.obj, BooleanSdpSolution.obj, BooleanSdpSolution.toBooleanTwoSdp]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [sum_fin_two_bool]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [B.bs_inner_eq_localDist c a b, mul_comm]

/-- **Exact equivalence between `LC-BIN` and Boolean 2-CSP `BS`**
[Raghavendra2009Thesis, Lemma 4.1.2, pp. 61--62]. -/
noncomputable def BooleanSdpSolution.equivBooleanTwoSdp (I : WeightedGCSP V Bool 2) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BooleanSdpSolution I E ≃ BooleanTwoSdpSolution I E where
  toFun := BooleanSdpSolution.toBooleanTwoSdp
  invFun := BooleanTwoSdpSolution.toBooleanSdp
  left_inv B := by
    ext c x
    · rfl
    · rfl
    · have hx : x = ![x 0, x 1] := funext fun t => by fin_cases t <;> rfl
      simpa only [BooleanTwoSdpSolution.toBooleanSdp_localDist,
        BooleanSdpSolution.toBooleanTwoSdp_unitVec, BooleanSdpSolution.toBooleanTwoSdp_vec,
        ← hx] using B.bs_inner_eq_localDist c (x 0) (x 1)
  right_inv T := by ext <;> rfl

/-- Forward map of `BooleanSdpSolution.equivBooleanTwoSdp`. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.equivBooleanTwoSdp_apply
    (B : BooleanSdpSolution I E) :
    BooleanSdpSolution.equivBooleanTwoSdp I E B = B.toBooleanTwoSdp := by rfl

/-- Inverse map of `BooleanSdpSolution.equivBooleanTwoSdp`. -/
@[simp, scoped grind =] theorem BooleanSdpSolution.equivBooleanTwoSdp_symm_apply
    (T : BooleanTwoSdpSolution I E) :
    (BooleanSdpSolution.equivBooleanTwoSdp I E).symm T = T.toBooleanSdp := by rfl

/-- **Exact equivalence between `LC` (`BasicSdpSolution`) and Boolean 2-CSP `BS`**
[Raghavendra2009Thesis, Lemmas 4.1.1--4.1.2]. -/
noncomputable def BasicSdpSolution.equivBooleanTwoSdp (I : WeightedGCSP V Bool 2) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BasicSdpSolution I E ≃ BooleanTwoSdpSolution I E :=
  (BasicSdpSolution.equivBooleanSdp I E).trans (BooleanSdpSolution.equivBooleanTwoSdp I E)

/-- Forward map of `BasicSdpSolution.equivBooleanTwoSdp`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.equivBooleanTwoSdp_apply
    (S : BasicSdpSolution I E) :
    BasicSdpSolution.equivBooleanTwoSdp I E S = S.toBooleanSdp.toBooleanTwoSdp := by rfl

/-- Inverse map of `BasicSdpSolution.equivBooleanTwoSdp`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.equivBooleanTwoSdp_symm_apply
    (T : BooleanTwoSdpSolution I E) :
    (BasicSdpSolution.equivBooleanTwoSdp I E).symm T = T.toBasicSdp := by rfl

/-- `BasicSdpSolution.equivBooleanTwoSdp` preserves the objective identically. -/
theorem BasicSdpSolution.equivBooleanTwoSdp_obj (S : BasicSdpSolution I E) :
    (BasicSdpSolution.equivBooleanTwoSdp I E S).obj = S.obj :=
  S.toBooleanSdp.toBooleanTwoSdp_obj.trans S.toBooleanSdp_obj

end BooleanTwoEquiv

/-! ### Common Euclidean Gram reduction, orthogonal anchor lifting, and `Option V` extraction -/

/-- Any family of unit vectors in an arbitrary real inner product space `F` has the same pairwise
inner products as a family of unit vectors in `EuclideanSpace ℝ W`. -/
private theorem exists_euclidean_unitVectors_inner_eq {W F : Type*} [Fintype W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : W → F} (hv : ∀ w, ‖v w‖ = 1) :
    ∃ v' : W → EuclideanSpace ℝ W, (∀ w, ‖v' w‖ = 1) ∧ ∀ x y, ⟪v' x, v' y⟫ = ⟪v x, v y⟫ := by
  obtain ⟨v', hv'⟩ := (Matrix.posSemidef_gram (𝕜 := ℝ) v).exists_gram_vectors (Equiv.refl W)
  have hinner : ∀ x y, ⟪v' x, v' y⟫ = ⟪v x, v y⟫ := fun x y => by
    simpa [Matrix.gram_apply] using hv' x y
  refine ⟨v', fun w => ?_, hinner⟩
  nlinarith [norm_nonneg (v' w), real_inner_self_eq_norm_sq (v' w), hinner w w,
    real_inner_self_eq_norm_sq (v w), hv w]

/-- Adjoin an orthogonal unit anchor vector `(1, 0)` to a vector assignment `v : V → F` in
`WithLp 2 (ℝ × F)` [Raghavendra2009Thesis, proof of Lemma 4.1.3]. -/
private noncomputable def adjoinOrthAnchor {V F : Type*} [Zero F] (v : V → F) :
    Option V → WithLp 2 (ℝ × F)
  | none => WithLp.toLp 2 ((1 : ℝ), (0 : F))
  | some i => WithLp.toLp 2 ((0 : ℝ), v i)

private theorem norm_adjoinOrthAnchor {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) (o : Option V) : ‖adjoinOrthAnchor v o‖ = 1 := by
  have hsq : ‖adjoinOrthAnchor v o‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    cases o <;> simp [adjoinOrthAnchor, hv]
  nlinarith [norm_nonneg (adjoinOrthAnchor v o)]

private theorem inner_adjoinOrthAnchor_some {V F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v : V → F) (i j : V) :
    ⟪adjoinOrthAnchor v (some i), adjoinOrthAnchor v (some j)⟫ = ⟪v i, v j⟫ := by
  simp [adjoinOrthAnchor, WithLp.prod_inner_apply]

private theorem triangle_adjoinOrthAnchor {V F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v : V → F} (hv : ∀ i, ‖v i‖ = 1) (i j : V) (a b : Bool) :
    0 ≤ ⟪adjoinOrthAnchor v none + boolSign a • adjoinOrthAnchor v (some i),
          adjoinOrthAnchor v none + boolSign b • adjoinOrthAnchor v (some j)⟫ := by
  rw [WithLp.prod_inner_apply]
  have hcs := abs_le.mp (by simpa [hv] using abs_real_inner_le_norm (v i) (v j))
  simp only [adjoinOrthAnchor, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, abs_one, one_pow, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial]
  cases a <;> cases b <;> simp only [boolSign_true, boolSign_false] <;> linarith

private theorem inner_bs_congr {V F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {v₁ : Option V → F₁} {v₂ : Option V → F₂}
    (h : ∀ x y, ⟪v₁ x, v₁ y⟫ = ⟪v₂ x, v₂ y⟫) (i j : V) (a b : Bool) :
    ⟪v₁ none + boolSign a • v₁ (some i), v₁ none + boolSign b • v₁ (some j)⟫ =
      ⟪v₂ none + boolSign a • v₂ (some i), v₂ none + boolSign b • v₂ (some j)⟫ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, h]

section OptionVec

variable {V : Type*} {k : ℕ} {I : WeightedGCSP V Bool k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extract the homogeneous `Option V → E` unit-vector assignment (`none ↦ b₀`,
`some i ↦ b_{i, true} - b_{i, false}`) from a Boolean Basic SDP solution. -/
noncomputable def BasicSdpSolution.toOptionVec (S : BasicSdpSolution I E) : Option V → E
  | none => S.unitVec
  | some i => S.toBooleanSdp.vec i

/-- Value of `toOptionVec` at the anchor coordinate `none`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toOptionVec_none (S : BasicSdpSolution I E) :
    S.toOptionVec none = S.unitVec := by rfl

/-- Value of `toOptionVec` at variable coordinate `some i`: `b_{i, true} - b_{i, false}`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toOptionVec_some (S : BasicSdpSolution I E)
    (i : V) : S.toOptionVec (some i) = S.vec i true - S.vec i false := by rfl

/-- Every vector produced by `toOptionVec` has unit norm. -/
@[simp, scoped grind =] theorem BasicSdpSolution.norm_toOptionVec (S : BasicSdpSolution I E)
    (o : Option V) : ‖S.toOptionVec o‖ = 1 := by
  cases o with
  | none => exact S.unitVec_norm
  | some i => exact S.toBooleanSdp.vec_norm i

end OptionVec

private theorem BooleanTwoSdpSolution.toOptionVec_toBasicSdp {V : Type*}
    {I : WeightedGCSP V Bool 2} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : BooleanTwoSdpSolution I E) (o : Option V) :
    T.toBasicSdp.toOptionVec o = o.elim T.unitVec T.vec := by
  cases o with
  | none => rfl
  | some x =>
    change T.toBasicSdp.toBooleanSdp.vec x = T.vec x
    exact congrArg (fun B => B.vec x)
      ((BasicSdpSolution.equivBooleanSdp I E).apply_symm_apply T.toBooleanSdp)

private theorem BooleanTwoSdpSolution.obj_eq_list_sum {V : Type*}
    {I : WeightedGCSP V Bool 2} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : BooleanTwoSdpSolution I E) :
    T.obj = (I.constraints.map fun con => con.weight * ∑ a : Bool, ∑ b : Bool,
      con.payoff ![a, b] *
        (⟪T.unitVec + boolSign a • T.vec (con.scope 0),
           T.unitVec + boolSign b • T.vec (con.scope 1)⟫ / 4)).sum := by
  rw [BooleanTwoSdpSolution.obj]
  conv_rhs => rw [← List.ofFn_get I.constraints, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem exists_const_unitVec_triangle (V : Type*) [Fintype V] :
    ∃ v : Option V → EuclideanSpace ℝ (Option V), (∀ o, ‖v o‖ = 1) ∧
      ∀ (x y : V) (a b : Bool),
        0 ≤ ⟪v none + boolSign a • v (some x), v none + boolSign b • v (some y)⟫ := by
  classical
  let u : EuclideanSpace ℝ (Option V) := EuclideanSpace.single none 1
  have hu : ‖u‖ = 1 := by simp [u]
  refine ⟨fun _ => u, fun _ => hu, fun _ _ a b => ?_⟩
  cases a <;> cases b <;>
    simp only [boolSign_true, boolSign_false, one_smul, neg_smul, add_neg_cancel,
      inner_zero_left, inner_zero_right, le_rfl, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, hu] <;> norm_num

private theorem le_sSup_unitVec_opt {W : Type*} [Fintype W] {f : (W → EuclideanSpace ℝ W) → ℝ}
    (hmax : ∃ v₀, (∀ o, ‖v₀ o‖ = 1) ∧ IsMaxOn f {v | ∀ o, ‖v o‖ = 1} v₀)
    {v' : W → EuclideanSpace ℝ W} (hv' : ∀ o, ‖v' o‖ = 1) :
    f v' ≤ sSup {r : ℝ | ∃ v : W → EuclideanSpace ℝ W, (∀ o, ‖v o‖ = 1) ∧ f v = r} :=
  let ⟨v₀, _, hmax₀⟩ := hmax
  le_csSup ⟨f v₀, fun _ ⟨v, hv, hr⟩ => hr ▸ isMaxOn_iff.mp hmax₀ v hv⟩ ⟨v', hv', rfl⟩

private theorem sSup_unitVec_opt_le {W : Type*} [Fintype W] {f : (W → EuclideanSpace ℝ W) → ℝ}
    {B : ℝ} (hmax : ∃ v₀, (∀ o, ‖v₀ o‖ = 1) ∧ IsMaxOn f {v | ∀ o, ‖v o‖ = 1} v₀)
    (hB : ∀ v : W → EuclideanSpace ℝ W, (∀ o, ‖v o‖ = 1) → f v ≤ B) :
    sSup {r : ℝ | ∃ v : W → EuclideanSpace ℝ W, (∀ o, ‖v o‖ = 1) ∧ f v = r} ≤ B :=
  let ⟨v₀, hv₀, _⟩ := hmax
  csSup_le ⟨_, v₀, hv₀, rfl⟩ fun _ ⟨v, hv, hr⟩ => hr ▸ hB v hv

private theorem le_sSup_unitVec_opt_pred {W : Type*} [Fintype W] {f : (W → EuclideanSpace ℝ W) → ℝ}
    {P : (W → EuclideanSpace ℝ W) → Prop}
    (hmax : ∃ v₀, (∀ o, ‖v₀ o‖ = 1) ∧ IsMaxOn f {v | ∀ o, ‖v o‖ = 1} v₀)
    {v' : W → EuclideanSpace ℝ W} (hv' : ∀ o, ‖v' o‖ = 1) (hp : P v') :
    f v' ≤ sSup {r : ℝ | ∃ v : W → EuclideanSpace ℝ W, (∀ o, ‖v o‖ = 1) ∧ P v ∧ f v = r} :=
  let ⟨v₀, _, hmax₀⟩ := hmax
  le_csSup ⟨f v₀, fun _ ⟨v, hv, _, hr⟩ => hr ▸ isMaxOn_iff.mp hmax₀ v hv⟩ ⟨v', hv', hp, rfl⟩

/-- Four unit vectors in `ℝ²` (`(1, 0)`, `(1/2, ±√3/2)`, `(-1, 0)`) used for both the MAX-2SAT
and MAX-DICUT triangle-inequality separation witnesses. -/
private noncomputable def planarSepVec : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-1, 0]

private theorem norm_planarSepVec (i : Fin 4) : ‖planarSepVec i‖ = 1 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖planarSepVec i‖ ^ 2 = 1 := by
    fin_cases i <;>
      simp only [planarSepVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [hsqrt]
  nlinarith [norm_nonneg (planarSepVec i)]

/-! ### Section 1: MAX-CUT bridge (Raghavendra Thesis Lemma 4.1.3) -/

section MaxCutBridge

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Canonical `WeightedGCSP` encoding of a weighted multigraph MAX-CUT instance. -/
noncomputable def maxCutGCSP (ends : ι → V × V) (w : ι → ℝ) : WeightedGCSP V Bool 2 :=
  ⟨Finset.univ.toList.map fun e =>
    ⟨![(ends e).1, (ends e).2], fun x => if x 0 ≠ x 1 then 1 else 0, w e⟩⟩

/-- `maxCutGCSP` has nonnegative weights iff `w` is nonnegative on every edge. -/
theorem nonnegWeights_maxCutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxCutGCSP ends w).NonnegWeights ↔ ∀ e, 0 ≤ w e := by
  simp [WeightedGCSP.nonnegWeights_iff, maxCutGCSP]

/-- Every constraint payoff of `maxCutGCSP` lies in `[0, 1]`. -/
theorem payoffBounded_maxCutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxCutGCSP ends w).PayoffBounded 0 1 :=
  (WeightedGCSP.payoffBounded_iff _ 0 1).mpr fun _ hc _ => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    dsimp only
    split_ifs <;> simp

/-- Total weight of `maxCutGCSP` equals `∑ e, w e`. -/
@[simp, scoped grind =] theorem totalWeight_maxCutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxCutGCSP ends w).totalWeight = ∑ e, w e := by
  rw [WeightedGCSP.totalWeight, maxCutGCSP, List.map_map, ← Finset.sum_map_toList]
  rfl

/-- Integral evaluation of `maxCutGCSP` agrees identically with `MaxCut.cutValue`. -/
@[simp, scoped grind =] theorem eval_maxCutGCSP (ends : ι → V × V) (w : ι → ℝ) (side : V → Bool) :
    (maxCutGCSP ends w).eval side = MaxCut.cutValue ends w side := by
  rw [WeightedGCSP.eval, maxCutGCSP, List.map_map, MaxCut.cutValue, ← Finset.sum_map_toList]
  refine congrArg List.sum <| List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, WeightedPayoffConstraint.eval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs <;> ring

/-- On every Basic SDP solution `S`, the Basic SDP objective for `maxCutGCSP` equals
`MaxCut.sdpValue` at `S.toBooleanSdp.vec`. -/
theorem obj_maxCutGCSP (ends : ι → V × V) (w : ι → ℝ)
    (S : BasicSdpSolution (maxCutGCSP ends w) F) :
    S.obj = MaxCut.sdpValue ends w S.toBooleanSdp.vec := by
  rw [← BasicSdpSolution.equivBooleanTwoSdp_obj S]
  set T := BasicSdpSolution.equivBooleanTwoSdp (maxCutGCSP ends w) F S
  rw [BooleanTwoSdpSolution.obj_eq_list_sum]
  dsimp only [maxCutGCSP]
  rw [List.map_map, MaxCut.sdpValue, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, Bool.false_eq_true, zero_mul, one_mul, add_zero, zero_add, boolSign_true,
    boolSign_false, one_smul, neg_smul, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_comm T.unitVec, inner_self_eq_one T.unitVec_norm]
  change w e * _ = w e * (1 - ⟪T.vec (ends e).1, T.vec (ends e).2⟫) / 2
  ring

/-- Lift any unit-vector assignment `v : V → F` to a Basic SDP solution of `maxCutGCSP`
[Raghavendra2009Thesis, proof of Lemma 4.1.3, p. 63]. -/
noncomputable def maxCutBasicSdpOfUnitVectors (ends : ι → V × V) (w : ι → ℝ)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) :
    BasicSdpSolution (maxCutGCSP ends w) (WithLp 2 (ℝ × F)) :=
  ({ unitVec := adjoinOrthAnchor v none
     vec := fun i => adjoinOrthAnchor v (some i)
     unitVec_norm := norm_adjoinOrthAnchor hv none
     vec_norm := fun i => norm_adjoinOrthAnchor hv (some i)
     triangle := fun _ a b => triangle_adjoinOrthAnchor hv _ _ a b } :
    BooleanTwoSdpSolution (maxCutGCSP ends w) (WithLp 2 (ℝ × F))).toBasicSdp

/-- `Option V` unit vectors of `maxCutBasicSdpOfUnitVectors`: `none ↦ (1, 0)`,
`some i ↦ (0, v i)`. -/
@[simp, scoped grind =] theorem toOptionVec_maxCutBasicSdpOfUnitVectors (ends : ι → V × V)
    (w : ι → ℝ) {v : V → F} (hv : ∀ i, ‖v i‖ = 1) (o : Option V) :
    (maxCutBasicSdpOfUnitVectors ends w hv).toOptionVec o =
      o.elim (WithLp.toLp 2 ((1 : ℝ), (0 : F))) (fun i => WithLp.toLp 2 ((0 : ℝ), v i)) :=
  (BooleanTwoSdpSolution.toOptionVec_toBasicSdp _ o).trans (by cases o <;> rfl)

/-- `{±1}`-relaxation vectors of `maxCutBasicSdpOfUnitVectors`: `some i ↦ (0, v i)`. -/
theorem toBooleanSdp_vec_maxCutBasicSdpOfUnitVectors (ends : ι → V × V) (w : ι → ℝ)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) (i : V) :
    (maxCutBasicSdpOfUnitVectors ends w hv).toBooleanSdp.vec i =
      WithLp.toLp 2 ((0 : ℝ), v i) :=
  toOptionVec_maxCutBasicSdpOfUnitVectors ends w hv (some i)

/-- The lifted unit-vector Basic SDP solution achieves `MaxCut.sdpValue ends w v`. -/
@[simp, scoped grind =] theorem obj_maxCutBasicSdpOfUnitVectors (ends : ι → V × V) (w : ι → ℝ)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) :
    (maxCutBasicSdpOfUnitVectors ends w hv).obj = MaxCut.sdpValue ends w v := by
  rw [obj_maxCutGCSP]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [toBooleanSdp_vec_maxCutBasicSdpOfUnitVectors, toBooleanSdp_vec_maxCutBasicSdpOfUnitVectors]
  simp [WithLp.prod_inner_apply]

/-- Canonical Goemans-Williamson MAX-CUT SDP optimum over unit vectors in `EuclideanSpace ℝ V`. -/
noncomputable def maxCutGwSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : V → EuclideanSpace ℝ V, (∀ i, ‖v i‖ = 1) ∧ MaxCut.sdpValue ends w v = r}

/-- Definitional formula for `maxCutGwSdpOpt`. -/
theorem maxCutGwSdpOpt_def [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    maxCutGwSdpOpt ends w = sSup {r : ℝ | ∃ v : V → EuclideanSpace ℝ V,
      (∀ i, ‖v i‖ = 1) ∧ MaxCut.sdpValue ends w v = r} := by rfl

/-- Upper-bounding `maxCutGwSdpOpt` from a uniform bound over Euclidean unit vectors. -/
theorem maxCutGwSdpOpt_le_of_forall [Fintype V] {ends : ι → V × V} {w : ι → ℝ} {B : ℝ}
    (hB : ∀ v : V → EuclideanSpace ℝ V, (∀ i, ‖v i‖ = 1) → MaxCut.sdpValue ends w v ≤ B) :
    maxCutGwSdpOpt ends w ≤ B := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · exact csSup_le ⟨_, fun i => hEmpty.elim i, fun i => hEmpty.elim i, rfl⟩
      fun _ ⟨v, hv, hr⟩ => hr ▸ hB v hv
  · exact sSup_unitVec_opt_le
      (MaxCut.exists_isMaxOn_sdpValue (F := EuclideanSpace ℝ V) ends w) hB

private theorem exists_opt_maxCut_euclidean [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    ∃ v : V → EuclideanSpace ℝ V,
      (∀ i, ‖v i‖ = 1) ∧ MaxCut.sdpValue ends w v = (maxCutGCSP ends w).sdpValue := by
  obtain ⟨S, hS⟩ := (maxCutGCSP ends w).exists_basicSdpSolution_obj_eq_sdpValue
  obtain ⟨v, hv, hinner⟩ := exists_euclidean_unitVectors_inner_eq S.toBooleanSdp.vec_norm
  exact ⟨v, hv, (Finset.sum_congr rfl fun e _ => by rw [hinner]).trans
    ((obj_maxCutGCSP ends w S).symm.trans hS)⟩

/-- **Raghavendra Thesis Lemma 4.1.3 (p. 63)**: for MAX-CUT, the canonical Basic SDP value equals
the Goemans-Williamson SDP optimum identically. -/
theorem sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    (maxCutGCSP ends w).sdpValue = maxCutGwSdpOpt ends w := by
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · have : IsEmpty ι := ⟨fun e => hEmpty.false (ends e).1⟩
    have hnil : maxCutGCSP ends w = ⟨[]⟩ := by simp [maxCutGCSP]
    have h0 : maxCutGwSdpOpt ends w = 0 := le_antisymm
      (maxCutGwSdpOpt_le_of_forall fun _ _ => by simp [MaxCut.sdpValue])
      (le_csSup ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ by simp [MaxCut.sdpValue]⟩
        ⟨fun i => hEmpty.elim i, fun i => hEmpty.elim i, by simp [MaxCut.sdpValue]⟩)
    rw [h0, hnil, WeightedGCSP.sdpValue_nil]
  · obtain ⟨v', hv', hval⟩ := exists_opt_maxCut_euclidean ends w
    exact le_antisymm
      (hval ▸ le_sSup_unitVec_opt
        (MaxCut.exists_isMaxOn_sdpValue (F := EuclideanSpace ℝ V) ends w) hv')
      (maxCutGwSdpOpt_le_of_forall fun v hv =>
        obj_maxCutBasicSdpOfUnitVectors ends w hv ▸
          (maxCutBasicSdpOfUnitVectors ends w hv).obj_le_sdpValue)

/-- Every unit-vector assignment achieves at most `maxCutGwSdpOpt`. -/
theorem sdpValue_le_maxCutGwSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) : MaxCut.sdpValue ends w v ≤ maxCutGwSdpOpt ends w := by
  rw [← sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt, ← obj_maxCutBasicSdpOfUnitVectors ends w hv]
  exact (maxCutBasicSdpOfUnitVectors ends w hv).obj_le_sdpValue

/-- Nonnegative-weight MAX-CUT satisfies `HasRoundingRatio α_GW` under the Basic SDP. -/
theorem hasRoundingRatio_maxCutGCSP (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (maxCutGCSP ends w).HasRoundingRatio Real.goemansWilliamsonConstant := by
  obtain ⟨_, S, hS⟩ := (maxCutGCSP ends w).exists_basicSdpSolution_fin_obj_eq_sdpValue
  obtain ⟨r, hr⟩ := MeasureTheory.exists_integral_le
    (MaxCut.integrable_cutValue_hyperplaneSide ends w S.toBooleanSdp.vec
      (ProbabilityTheory.stdGaussian _))
  have hgw := MaxCut.goemansWilliamsonConstant_mul_sdpValue_le_integral ends hw
    S.toBooleanSdp.vec_norm
  rw [← obj_maxCutGCSP, hS] at hgw
  exact (WeightedGCSP.hasRoundingRatio_iff ..).mpr
    (((hgw.trans hr).trans_eq (eval_maxCutGCSP ..).symm).trans
      (WeightedGCSP.eval_le_integralOpt _ _))

end MaxCutBridge

/-! ### Section 2: MAX-2SAT bridge (Raghavendra Thesis Lemma 4.1.2 & Remark 4.6.1) -/

section MaxTwoSATBridge

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Encode a CNF clause of length at most `2` as an optional arity-`2` payoff constraint. -/
private def clauseToPayoffConstraint (c : Clause V) (w : ℝ) :
    Option (WeightedPayoffConstraint V Bool 2) :=
  match c with
  | [] => none
  | [ℓ] => some ⟨![ℓ.1, ℓ.1], fun x => if (x 0 == ℓ.2) then 1 else 0, w⟩
  | ℓ₁ :: ℓ₂ :: _ => some ⟨![ℓ₁.1, ℓ₂.1], fun x => if (x 0 == ℓ₁.2 || x 1 == ℓ₂.2) then 1 else 0, w⟩

/-- Canonical `WeightedGCSP` encoding of a weighted MAX-2SAT instance. -/
noncomputable def maxTwoSatGCSP (clauses : ι → Clause V) (w : ι → ℝ) : WeightedGCSP V Bool 2 :=
  ⟨Finset.univ.toList.filterMap fun j => clauseToPayoffConstraint (clauses j) (w j)⟩

/-- `maxTwoSatGCSP` has nonnegative weights iff every nonempty clause has nonnegative weight. -/
theorem nonnegWeights_maxTwoSatGCSP (clauses : ι → Clause V) (w : ι → ℝ) :
    (maxTwoSatGCSP clauses w).NonnegWeights ↔ ∀ j, clauses j ≠ [] → 0 ≤ w j := by
  rw [WeightedGCSP.nonnegWeights_iff]
  refine ⟨fun h j hj => ?_, fun h c hc => ?_⟩
  · rcases hcl : clauses j with _ | ⟨ℓ₁, _ | ⟨ℓ₂, t⟩⟩
    · exact absurd hcl hj
    · exact h _ (List.mem_filterMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by
        rw [hcl]
        rfl⟩)
    · exact h _ (List.mem_filterMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by
        rw [hcl]
        rfl⟩)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hc
    rcases hcl : clauses j with _ | ⟨ℓ₁, _ | ⟨ℓ₂, t⟩⟩ <;>
      simp only [clauseToPayoffConstraint, hcl, reduceCtorEq, Option.some.injEq] at hj
    all_goals exact hj ▸ h j (by simp [hcl])

/-- Every constraint payoff of `maxTwoSatGCSP` lies in `[0, 1]`. -/
theorem payoffBounded_maxTwoSatGCSP (clauses : ι → Clause V) (w : ι → ℝ) :
    (maxTwoSatGCSP clauses w).PayoffBounded 0 1 :=
  (WeightedGCSP.payoffBounded_iff _ 0 1).mpr fun c hc x => by
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hc
    rcases hcl : clauses j with _ | ⟨ℓ₁, _ | ⟨ℓ₂, t⟩⟩ <;>
      simp only [clauseToPayoffConstraint, hcl, reduceCtorEq, Option.some.injEq] at hj
    all_goals
      rw [← hj]
      dsimp only
      split_ifs <;> simp

/-- Total weight of `maxTwoSatGCSP` equals the sum of weights of nonempty clauses. -/
@[simp, scoped grind =] theorem totalWeight_maxTwoSatGCSP (clauses : ι → Clause V) (w : ι → ℝ) :
    (maxTwoSatGCSP clauses w).totalWeight = ∑ j, if (clauses j).isEmpty then 0 else w j := by
  rw [WeightedGCSP.totalWeight, maxTwoSatGCSP, Cslib.ForMathlib.List.sum_map_filterMap,
    ← Finset.sum_map_toList]
  refine congrArg List.sum <| List.map_congr_left fun j _ => ?_
  rcases clauses j with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [clauseToPayoffConstraint]

/-- Integral evaluation of `maxTwoSatGCSP` agrees identically with `MaxTwoSAT.satValue`. -/
theorem eval_maxTwoSatGCSP (clauses : ι → Clause V) (hc : ∀ j, (clauses j).length ≤ 2)
    (w : ι → ℝ) (σ : V → Bool) :
    (maxTwoSatGCSP clauses w).eval σ = MaxTwoSAT.satValue clauses w σ := by
  rw [WeightedGCSP.eval, maxTwoSatGCSP, Cslib.ForMathlib.List.sum_map_filterMap,
    MaxTwoSAT.satValue, ← Finset.sum_map_toList]
  refine congrArg List.sum <| List.map_congr_left fun j _ => ?_
  have hj := hc j
  rcases h : clauses j with _ | ⟨⟨x₁, p₁⟩, _ | ⟨⟨x₂, p₂⟩, _ | ⟨_, _⟩⟩⟩
  · simp [clauseToPayoffConstraint, Clause.eval]
  · simp only [clauseToPayoffConstraint, Option.elim_some, WeightedPayoffConstraint.eval,
      Matrix.cons_val_zero, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
    by_cases h1 : (σ x₁ == p₁) = true <;> simp [h1]
  · simp only [clauseToPayoffConstraint, Option.elim_some, WeightedPayoffConstraint.eval,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Literal.eval]
    by_cases h12 : (σ x₁ == p₁ || σ x₂ == p₂) = true <;> simp [h12]
  · simp [h] at hj

private theorem satSdpClause_eq_bs_term {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1)
    {c : Clause V} (hc : c.length ≤ 2) (w : ℝ) :
    (clauseToPayoffConstraint c w).elim (0 : ℝ) (fun con =>
      con.weight * ∑ a : Bool, ∑ b : Bool, con.payoff ![a, b] *
        (⟪v none + boolSign a • v (some (con.scope 0)),
           v none + boolSign b • v (some (con.scope 1))⟫ / 4)) =
      w * MaxTwoSAT.satSdpClause v c := by
  rcases c with _ | ⟨⟨x₁, p₁⟩, _ | ⟨⟨x₂, p₂⟩, _ | ⟨_, _⟩⟩⟩
  · simp [clauseToPayoffConstraint, MaxTwoSAT.satSdpClause]
  · dsimp only [clauseToPayoffConstraint, Option.elim_some]
    congr 1
    cases p₁ <;>
      simp only [MaxTwoSAT.satSdpClause, MaxTwoSAT.litVector, Fintype.sum_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        zero_mul, one_mul, add_zero, zero_add, boolSign_true, boolSign_false, one_smul, neg_smul,
        inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_comm (v none), inner_self_eq_one (hv _)] <;> ring
  · dsimp only [clauseToPayoffConstraint, Option.elim_some]
    congr 1
    cases p₁ <;> cases p₂ <;>
      simp only [MaxTwoSAT.satSdpClause, MaxTwoSAT.litVector, Fintype.sum_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false,
        or_false, or_true, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add,
        boolSign_true, boolSign_false, one_smul, neg_smul, inner_add_left, inner_add_right,
        inner_neg_left, inner_neg_right, real_inner_comm (v none), inner_self_eq_one (hv _)] <;>
      ring
  · simp at hc

private theorem satSdpValue_congr_inner {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    (clauses : ι → Clause V) (w : ι → ℝ)
    {v₁ : Option V → F₁} {v₂ : Option V → F₂} (h : ∀ x y, ⟪v₁ x, v₁ y⟫ = ⟪v₂ x, v₂ y⟫) :
    MaxTwoSAT.satSdpValue clauses w v₁ = MaxTwoSAT.satSdpValue clauses w v₂ := by
  refine Finset.sum_congr rfl fun j _ => congrArg (w j * ·) ?_
  rcases clauses j with _ | ⟨⟨x₁, p₁⟩, _ | ⟨⟨x₂, p₂⟩, _⟩⟩
  · rfl
  · cases p₁ <;> simp [MaxTwoSAT.satSdpClause, MaxTwoSAT.litVector, inner_neg_left, h]
  · cases p₁ <;> cases p₂ <;>
      simp [MaxTwoSAT.satSdpClause, MaxTwoSAT.litVector, inner_neg_left, inner_neg_right, h]

/-- On every Basic SDP solution `S`, the Basic SDP objective for `maxTwoSatGCSP` equals
`MaxTwoSAT.satSdpValue` at `S.toOptionVec`. -/
theorem obj_maxTwoSatGCSP (clauses : ι → Clause V) (hc : ∀ j, (clauses j).length ≤ 2)
    (w : ι → ℝ) (S : BasicSdpSolution (maxTwoSatGCSP clauses w) F) :
    S.obj = MaxTwoSAT.satSdpValue clauses w S.toOptionVec := by
  rw [← BasicSdpSolution.equivBooleanTwoSdp_obj S, BooleanTwoSdpSolution.obj_eq_list_sum]
  dsimp only [maxTwoSatGCSP]
  rw [Cslib.ForMathlib.List.sum_map_filterMap, MaxTwoSAT.satSdpValue, ← Finset.sum_map_toList]
  congr 1
  exact List.map_congr_left fun j _ => satSdpClause_eq_bs_term S.norm_toOptionVec (hc j) (w j)

/-- Clause-local triangle inequalities for a MAX-2SAT unit-vector assignment `v : Option V → F`
[Raghavendra2009Thesis, Lemma 4.1.2 and Remark 4.6.1, pp. 61--62]. -/
def SatisfiesSatTriangle (clauses : ι → Clause V) (v : Option V → F) : Prop :=
  ∀ (j : ι) (ℓ₁ ℓ₂ : Literal V) (t : Clause V), clauses j = ℓ₁ :: ℓ₂ :: t →
    ∀ a b : Bool,
      0 ≤ ⟪v none + boolSign a • v (some ℓ₁.1), v none + boolSign b • v (some ℓ₂.1)⟫

omit [Fintype ι] in
/-- Unfolding characterization of `SatisfiesSatTriangle`. -/
theorem satisfiesSatTriangle_iff (clauses : ι → Clause V) (v : Option V → F) :
    SatisfiesSatTriangle clauses v ↔
      ∀ (j : ι) (ℓ₁ ℓ₂ : Literal V) (t : Clause V), clauses j = ℓ₁ :: ℓ₂ :: t →
        ∀ a b : Bool,
          0 ≤ ⟪v none + boolSign a • v (some ℓ₁.1), v none + boolSign b • v (some ℓ₂.1)⟫ := Iff.rfl

/-- Every Basic SDP solution of `maxTwoSatGCSP` satisfies `SatisfiesSatTriangle`. -/
theorem satisfiesSatTriangle_toOptionVec (clauses : ι → Clause V) (w : ι → ℝ)
    (S : BasicSdpSolution (maxTwoSatGCSP clauses w) F) :
    SatisfiesSatTriangle clauses S.toOptionVec := by
  intro j ℓ₁ ℓ₂ t hj a b
  have hmem :
      ⟨![ℓ₁.1, ℓ₂.1], fun x => if (x 0 == ℓ₁.2 || x 1 == ℓ₂.2) then 1 else 0, w j⟩ ∈
        (maxTwoSatGCSP clauses w).constraints :=
    List.mem_filterMap.mpr
      ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp [clauseToPayoffConstraint, hj]⟩
  obtain ⟨c, hc⟩ := List.mem_iff_get.mp hmem
  simpa only [hc, BooleanSdpSolution.toBooleanTwoSdp, BasicSdpSolution.toBooleanSdp,
    BasicSdpSolution.toOptionVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using S.toBooleanSdp.toBooleanTwoSdp.triangle c a b

/-- Lift any triangle-feasible unit-vector assignment `v : Option V → F` to a Basic SDP solution of
`maxTwoSatGCSP`. -/
noncomputable def maxTwoSatBasicSdpOfUnitVectors (clauses : ι → Clause V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesSatTriangle clauses v) :
    BasicSdpSolution (maxTwoSatGCSP clauses w) F :=
  ({ unitVec := v none
     vec := fun x => v (some x)
     unitVec_norm := hv none
     vec_norm := fun x => hv (some x)
     triangle := fun c a b => by
       obtain ⟨j, _, hj⟩ :=
         List.mem_filterMap.mp (List.get_mem (maxTwoSatGCSP clauses w).constraints c)
       rcases hcl : clauses j with _ | ⟨ℓ₁, _ | ⟨ℓ₂, t⟩⟩
       · simp [clauseToPayoffConstraint, hcl] at hj
       · simp only [clauseToPayoffConstraint, hcl, Option.some.injEq] at hj
         rw [← hj]
         have hcs := abs_le.mp (by simpa [hv] using abs_real_inner_le_norm (v none) (v (some ℓ₁.1)))
         cases a <;> cases b <;>
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
             boolSign_true, boolSign_false, one_smul, neg_smul, inner_add_left, inner_add_right,
             inner_neg_left, inner_neg_right, real_inner_comm (v none) (v (some ℓ₁.1)),
             inner_self_eq_one (hv _)] <;>
           linarith
       · simp only [clauseToPayoffConstraint, hcl, Option.some.injEq] at hj
         rw [← hj]
         simpa using htri j ℓ₁ ℓ₂ t hcl a b } :
    BooleanTwoSdpSolution (maxTwoSatGCSP clauses w) F).toBasicSdp

/-- `Option V` unit vectors of `maxTwoSatBasicSdpOfUnitVectors` recover `v` identically. -/
@[simp, scoped grind =] theorem toOptionVec_maxTwoSatBasicSdpOfUnitVectors (clauses : ι → Clause V)
    (w : ι → ℝ) {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesSatTriangle clauses v)
    (o : Option V) : (maxTwoSatBasicSdpOfUnitVectors clauses w hv htri).toOptionVec o = v o :=
  (BooleanTwoSdpSolution.toOptionVec_toBasicSdp _ o).trans (by cases o <;> rfl)

/-- The lifted MAX-2SAT Basic SDP solution achieves `MaxTwoSAT.satSdpValue clauses w v`. -/
@[simp, scoped grind =] theorem obj_maxTwoSatBasicSdpOfUnitVectors (clauses : ι → Clause V)
    (hc : ∀ j, (clauses j).length ≤ 2) (w : ι → ℝ) {v : Option V → F}
    (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesSatTriangle clauses v) :
    (maxTwoSatBasicSdpOfUnitVectors clauses w hv htri).obj = MaxTwoSAT.satSdpValue clauses w v := by
  rw [obj_maxTwoSatGCSP clauses hc,
    show (maxTwoSatBasicSdpOfUnitVectors clauses w hv htri).toOptionVec = v from
      funext (toOptionVec_maxTwoSatBasicSdpOfUnitVectors clauses w hv htri)]

/-- Unconstrained Goemans-Williamson MAX-2SAT SDP `(P')` optimum. -/
noncomputable def maxTwoSatGwSdpOpt [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
    (∀ o, ‖v o‖ = 1) ∧ MaxTwoSAT.satSdpValue clauses w v = r}

/-- Definitional formula for `maxTwoSatGwSdpOpt`. -/
theorem maxTwoSatGwSdpOpt_def [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ) :
    maxTwoSatGwSdpOpt clauses w = sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) ∧ MaxTwoSAT.satSdpValue clauses w v = r} := by rfl

/-- Every unit-vector assignment in any real inner product space is at most `maxTwoSatGwSdpOpt`. -/
theorem satSdpValue_le_maxTwoSatGwSdpOpt [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) :
    MaxTwoSAT.satSdpValue clauses w v ≤ maxTwoSatGwSdpOpt clauses w := by
  obtain ⟨v', hv', hinner⟩ := exists_euclidean_unitVectors_inner_eq hv
  rw [← satSdpValue_congr_inner clauses w hinner]
  exact le_sSup_unitVec_opt
    (MaxTwoSAT.exists_isMaxOn_satSdpValue (F := EuclideanSpace ℝ (Option V)) clauses w) hv'

/-- Upper-bounding `maxTwoSatGwSdpOpt` from a uniform bound over Euclidean unit vectors. -/
theorem maxTwoSatGwSdpOpt_le_of_forall [Fintype V] {clauses : ι → Clause V} {w : ι → ℝ} {B : ℝ}
    (hB : ∀ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) → MaxTwoSAT.satSdpValue clauses w v ≤ B) :
    maxTwoSatGwSdpOpt clauses w ≤ B :=
  sSup_unitVec_opt_le
    (MaxTwoSAT.exists_isMaxOn_satSdpValue (F := EuclideanSpace ℝ (Option V)) clauses w) hB

/-- Clause-local triangle-inequality (`BS`) MAX-2SAT SDP optimum. -/
noncomputable def maxTwoSatBsSdpOpt [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
    (∀ o, ‖v o‖ = 1) ∧ SatisfiesSatTriangle clauses v ∧ MaxTwoSAT.satSdpValue clauses w v = r}

/-- Definitional formula for `maxTwoSatBsSdpOpt`. -/
theorem maxTwoSatBsSdpOpt_def [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ) :
    maxTwoSatBsSdpOpt clauses w = sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) ∧ SatisfiesSatTriangle clauses v ∧
        MaxTwoSAT.satSdpValue clauses w v = r} := by rfl

/-- Every triangle-feasible unit-vector assignment in any space is at most `maxTwoSatBsSdpOpt`. -/
theorem satSdpValue_le_maxTwoSatBsSdpOpt [Fintype V] (clauses : ι → Clause V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesSatTriangle clauses v) :
    MaxTwoSAT.satSdpValue clauses w v ≤ maxTwoSatBsSdpOpt clauses w := by
  obtain ⟨v', hv', hinner⟩ := exists_euclidean_unitVectors_inner_eq hv
  rw [← satSdpValue_congr_inner clauses w hinner]
  exact le_sSup_unitVec_opt_pred
    (MaxTwoSAT.exists_isMaxOn_satSdpValue (F := EuclideanSpace ℝ (Option V)) clauses w) hv'
    fun j ℓ₁ ℓ₂ t hj a b => (inner_bs_congr hinner ℓ₁.1 ℓ₂.1 a b).symm ▸ htri j ℓ₁ ℓ₂ t hj a b

/-- Upper-bounding `maxTwoSatBsSdpOpt` from a uniform bound over triangle-feasible unit vectors. -/
theorem maxTwoSatBsSdpOpt_le_of_forall [Fintype V] {clauses : ι → Clause V} {w : ι → ℝ} {B : ℝ}
    (hB : ∀ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) → SatisfiesSatTriangle clauses v → MaxTwoSAT.satSdpValue clauses w v ≤ B) :
    maxTwoSatBsSdpOpt clauses w ≤ B := by
  obtain ⟨v₀, hv₀, htri₀⟩ := exists_const_unitVec_triangle V
  exact csSup_le ⟨_, v₀, hv₀, fun _ _ _ _ _ a b => htri₀ _ _ a b, rfl⟩
    fun _ ⟨v, hv, htri, hr⟩ => hr ▸ hB v hv htri

/-- **Exact MAX-2SAT Basic SDP vs `BS` equality** [Raghavendra2009Thesis, Lemma 4.1.2 and
Remark 4.6.1]. -/
theorem sdpValue_maxTwoSatGCSP_eq_bsOpt [Fintype V] (clauses : ι → Clause V)
    (hc : ∀ j, (clauses j).length ≤ 2) (w : ι → ℝ) :
    (maxTwoSatGCSP clauses w).sdpValue = maxTwoSatBsSdpOpt clauses w := by
  obtain ⟨S, hS⟩ := (maxTwoSatGCSP clauses w).exists_basicSdpSolution_obj_eq_sdpValue
  refine le_antisymm ?_ (maxTwoSatBsSdpOpt_le_of_forall fun v hv htv =>
    obj_maxTwoSatBasicSdpOfUnitVectors clauses hc w hv htv ▸
      (maxTwoSatBasicSdpOfUnitVectors clauses w hv htv).obj_le_sdpValue)
  rw [← hS, obj_maxTwoSatGCSP clauses hc]
  exact satSdpValue_le_maxTwoSatBsSdpOpt clauses w S.norm_toOptionVec
    (satisfiesSatTriangle_toOptionVec clauses w S)

/-- Basic SDP for MAX-2SAT dominates Goemans-Williamson's triangle-free `(P')`. -/
theorem sdpValue_maxTwoSatGCSP_le_gwOpt [Fintype V] (clauses : ι → Clause V)
    (hc : ∀ j, (clauses j).length ≤ 2) (w : ι → ℝ) :
    (maxTwoSatGCSP clauses w).sdpValue ≤ maxTwoSatGwSdpOpt clauses w := by
  obtain ⟨S, hS⟩ := (maxTwoSatGCSP clauses w).exists_basicSdpSolution_obj_eq_sdpValue
  rw [← hS, obj_maxTwoSatGCSP clauses hc]
  exact satSdpValue_le_maxTwoSatGwSdpOpt clauses w S.norm_toOptionVec

/-- **Strict separation for MAX-2SAT**: on the single clause `[(0, true), (1, true)]`, the Basic
SDP has exact value `1`, whereas Goemans-Williamson's triangle-free `(P')` attains `≥ 9 / 8`. -/
theorem maxTwoSat_basicSdp_lt_gwSdp :
    let clauses : Unit → Clause (Fin 2) := fun _ => [(0, true), (1, true)]
    let w : Unit → ℝ := fun _ => 1
    (maxTwoSatGCSP clauses w).sdpValue = 1 ∧ (9 / 8 : ℝ) ≤ maxTwoSatGwSdpOpt clauses w := by
  intro clauses w
  have hc : ∀ j, (clauses j).length ≤ 2 := fun _ => by simp [clauses]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have hw := (nonnegWeights_maxTwoSatGCSP clauses w).mpr fun _ _ => by norm_num [w]
    simpa [clauses, w] using
      (maxTwoSatGCSP clauses w).sdpValue_le_totalWeight_mul hw (payoffBounded_maxTwoSatGCSP _ _)
  · have h := (maxTwoSatGCSP clauses w).eval_le_sdpValue (fun _ => true)
    simpa [eval_maxTwoSatGCSP clauses hc, MaxTwoSAT.satValue, clauses, Clause.eval, Literal.eval,
      w] using h
  · let v : Option (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun o => planarSepVec (o.elim 0 fun i => ⟨i.val + 1, by omega⟩)
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hval : MaxTwoSAT.satSdpValue clauses w v = 9 / 8 := by
      simp only [MaxTwoSAT.satSdpValue, MaxTwoSAT.satSdpClause, MaxTwoSAT.litVector, clauses, w, v,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul, ↓reduceIte,
        Option.elim_none, Option.elim_some, planarSepVec, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
        conj_trivial]
      nlinarith [hsqrt]
    exact hval ▸ satSdpValue_le_maxTwoSatGwSdpOpt clauses w fun o => norm_planarSepVec _

/-- Nonnegative-weight MAX-2SAT satisfies `HasRoundingRatio α_GW` under the Basic SDP. -/
theorem hasRoundingRatio_maxTwoSatGCSP (clauses : ι → Clause V)
    (hc : ∀ j, (clauses j).length ≤ 2) {w : ι → ℝ} (hw : ∀ j, clauses j ≠ [] → 0 ≤ w j) :
    (maxTwoSatGCSP clauses w).HasRoundingRatio Real.goemansWilliamsonConstant := by
  let w' : ι → ℝ := fun j => if clauses j = [] then 0 else w j
  have hw' : ∀ j, 0 ≤ w' j := fun j =>
    if h : clauses j = [] then by simp [w', h] else by simpa [w', h] using hw j h
  have hgcsp : maxTwoSatGCSP clauses w' = maxTwoSatGCSP clauses w :=
    WeightedGCSP.ext <| List.filterMap_congr rfl fun j _ => by
      by_cases h : clauses j = [] <;> simp [w', h, clauseToPayoffConstraint]
  rw [← hgcsp]
  obtain ⟨_, S, hS⟩ := (maxTwoSatGCSP clauses w').exists_basicSdpSolution_fin_obj_eq_sdpValue
  obtain ⟨r, hr⟩ := MeasureTheory.exists_integral_le
    (MaxTwoSAT.integrable_satValue_satHyperplaneAssignment clauses w' S.toOptionVec
      (ProbabilityTheory.stdGaussian _))
  have hgw := MaxTwoSAT.goemansWilliamsonConstant_mul_satSdpValue_le_integral clauses hc hw'
    S.norm_toOptionVec
  rw [← obj_maxTwoSatGCSP clauses hc, hS] at hgw
  exact (WeightedGCSP.hasRoundingRatio_iff ..).mpr
    (((hgw.trans hr).trans_eq (eval_maxTwoSatGCSP clauses hc ..).symm).trans
      (WeightedGCSP.eval_le_integralOpt _ _))

end MaxTwoSATBridge

/-! ### Section 3: MAX-DICUT bridge (Raghavendra Thesis Lemma 4.1.2 & Goemans-Williamson §7.3) -/

section MaxDicutBridge

variable {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Canonical `WeightedGCSP` encoding of a weighted MAX-DICUT instance. -/
noncomputable def maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ) : WeightedGCSP V Bool 2 :=
  ⟨Finset.univ.toList.map fun e =>
    ⟨![(ends e).1, (ends e).2], fun x => if x 0 = true ∧ x 1 = false then 1 else 0, w e⟩⟩

/-- `maxDicutGCSP` has nonnegative weights iff `w` is nonnegative on every arc. -/
theorem nonnegWeights_maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxDicutGCSP ends w).NonnegWeights ↔ ∀ e, 0 ≤ w e := by
  simp [WeightedGCSP.nonnegWeights_iff, maxDicutGCSP]

/-- Every constraint payoff of `maxDicutGCSP` lies in `[0, 1]`. -/
theorem payoffBounded_maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxDicutGCSP ends w).PayoffBounded 0 1 :=
  (WeightedGCSP.payoffBounded_iff _ 0 1).mpr fun _ hc _ => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    dsimp only
    split_ifs <;> simp

/-- Total weight of `maxDicutGCSP` equals `∑ e, w e`. -/
@[simp, scoped grind =] theorem totalWeight_maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ) :
    (maxDicutGCSP ends w).totalWeight = ∑ e, w e := by
  rw [WeightedGCSP.totalWeight, maxDicutGCSP, List.map_map, ← Finset.sum_map_toList]
  rfl

/-- Integral evaluation of `maxDicutGCSP` agrees identically with `MaxDicut.dicutValue`. -/
@[simp, scoped grind =] theorem eval_maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ) (S : V → Bool) :
    (maxDicutGCSP ends w).eval S = MaxDicut.dicutValue ends w S := by
  rw [WeightedGCSP.eval, maxDicutGCSP, List.map_map, MaxDicut.dicutValue, ← Finset.sum_map_toList]
  refine congrArg List.sum <| List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, WeightedPayoffConstraint.eval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs <;> ring

/-- On every Basic SDP solution `S`, the Basic SDP objective for `maxDicutGCSP` equals
`MaxDicut.dicutSdpValue` at `S.toOptionVec`. -/
theorem obj_maxDicutGCSP (ends : ι → V × V) (w : ι → ℝ)
    (S : BasicSdpSolution (maxDicutGCSP ends w) F) :
    S.obj = MaxDicut.dicutSdpValue ends w S.toOptionVec := by
  rw [← BasicSdpSolution.equivBooleanTwoSdp_obj S]
  set T := BasicSdpSolution.equivBooleanTwoSdp (maxDicutGCSP ends w) F S
  rw [BooleanTwoSdpSolution.obj_eq_list_sum]
  dsimp only [maxDicutGCSP]
  rw [List.map_map, MaxDicut.dicutSdpValue, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  change w e * _ = w e * (1 + ⟪T.vec (ends e).1, T.unitVec⟫ - ⟪T.vec (ends e).2, T.unitVec⟫ -
    ⟪T.vec (ends e).1, T.vec (ends e).2⟫) / 4
  simp only [Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Bool.true_eq_false, Bool.false_eq_true, and_self, ↓reduceIte,
    and_false, false_and, zero_mul, one_mul, add_zero, zero_add, boolSign_true, boolSign_false,
    one_smul, neg_smul, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_comm T.unitVec, inner_self_eq_one T.unitVec_norm]
  ring

/-- Arc-local triangle inequalities for a MAX-DICUT unit-vector assignment `v : Option V → F`. -/
def SatisfiesDicutTriangle (ends : ι → V × V) (v : Option V → F) : Prop :=
  ∀ (e : ι) (a b : Bool),
    0 ≤ ⟪v none + boolSign a • v (some (ends e).1), v none + boolSign b • v (some (ends e).2)⟫

omit [Fintype ι] in
/-- Unfolding characterization of `SatisfiesDicutTriangle`. -/
theorem satisfiesDicutTriangle_iff (ends : ι → V × V) (v : Option V → F) :
    SatisfiesDicutTriangle ends v ↔
      ∀ (e : ι) (a b : Bool),
        0 ≤ ⟪v none + boolSign a • v (some (ends e).1),
              v none + boolSign b • v (some (ends e).2)⟫ := Iff.rfl

/-- Every Basic SDP solution of `maxDicutGCSP` satisfies `SatisfiesDicutTriangle`. -/
theorem satisfiesDicutTriangle_toOptionVec (ends : ι → V × V) (w : ι → ℝ)
    (S : BasicSdpSolution (maxDicutGCSP ends w) F) :
    SatisfiesDicutTriangle ends S.toOptionVec := by
  intro e a b
  have hmem :
      ⟨![(ends e).1, (ends e).2], fun x => if x 0 = true ∧ x 1 = false then 1 else 0, w e⟩ ∈
        (maxDicutGCSP ends w).constraints :=
    List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩
  obtain ⟨c, hc⟩ := List.mem_iff_get.mp hmem
  simpa only [hc, BooleanSdpSolution.toBooleanTwoSdp, BasicSdpSolution.toBooleanSdp,
    BasicSdpSolution.toOptionVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using S.toBooleanSdp.toBooleanTwoSdp.triangle c a b

/-- Lift any triangle-feasible unit-vector assignment `v : Option V → F` to a Basic SDP solution of
`maxDicutGCSP`. -/
noncomputable def maxDicutBasicSdpOfUnitVectors (ends : ι → V × V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesDicutTriangle ends v) :
    BasicSdpSolution (maxDicutGCSP ends w) F :=
  ({ unitVec := v none
     vec := fun x => v (some x)
     unitVec_norm := hv none
     vec_norm := fun x => hv (some x)
     triangle := fun c a b => by
       obtain ⟨e, _, he⟩ := List.mem_map.mp (List.get_mem (maxDicutGCSP ends w).constraints c)
       rw [← he]
       simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
         htri e a b } :
    BooleanTwoSdpSolution (maxDicutGCSP ends w) F).toBasicSdp

/-- `Option V` unit vectors of `maxDicutBasicSdpOfUnitVectors` recover `v` identically. -/
@[simp, scoped grind =] theorem toOptionVec_maxDicutBasicSdpOfUnitVectors (ends : ι → V × V)
    (w : ι → ℝ) {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesDicutTriangle ends v)
    (o : Option V) : (maxDicutBasicSdpOfUnitVectors ends w hv htri).toOptionVec o = v o :=
  (BooleanTwoSdpSolution.toOptionVec_toBasicSdp _ o).trans (by cases o <;> rfl)

/-- The lifted MAX-DICUT Basic SDP solution achieves `MaxDicut.dicutSdpValue ends w v`. -/
@[simp, scoped grind =] theorem obj_maxDicutBasicSdpOfUnitVectors (ends : ι → V × V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesDicutTriangle ends v) :
    (maxDicutBasicSdpOfUnitVectors ends w hv htri).obj = MaxDicut.dicutSdpValue ends w v := by
  rw [obj_maxDicutGCSP,
    show (maxDicutBasicSdpOfUnitVectors ends w hv htri).toOptionVec = v from
      funext (toOptionVec_maxDicutBasicSdpOfUnitVectors ends w hv htri)]

/-- Unconstrained Goemans-Williamson MAX-DICUT SDP `(P'')` optimum. -/
noncomputable def maxDicutGwSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
    (∀ o, ‖v o‖ = 1) ∧ MaxDicut.dicutSdpValue ends w v = r}

/-- Definitional formula for `maxDicutGwSdpOpt`. -/
theorem maxDicutGwSdpOpt_def [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    maxDicutGwSdpOpt ends w = sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) ∧ MaxDicut.dicutSdpValue ends w v = r} := by rfl

/-- Every unit-vector assignment in any real inner product space is at most `maxDicutGwSdpOpt`. -/
theorem dicutSdpValue_le_maxDicutGwSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) :
    MaxDicut.dicutSdpValue ends w v ≤ maxDicutGwSdpOpt ends w := by
  obtain ⟨v', hv', hinner⟩ := exists_euclidean_unitVectors_inner_eq hv
  have hval : MaxDicut.dicutSdpValue ends w v' = MaxDicut.dicutSdpValue ends w v :=
    Finset.sum_congr rfl fun e _ => by simp only [hinner]
  exact hval ▸ le_sSup_unitVec_opt
    (MaxDicut.exists_isMaxOn_dicutSdpValue (F := EuclideanSpace ℝ (Option V)) ends w) hv'

/-- Upper-bounding `maxDicutGwSdpOpt` from a uniform bound over Euclidean unit vectors. -/
theorem maxDicutGwSdpOpt_le_of_forall [Fintype V] {ends : ι → V × V} {w : ι → ℝ} {B : ℝ}
    (hB : ∀ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) → MaxDicut.dicutSdpValue ends w v ≤ B) :
    maxDicutGwSdpOpt ends w ≤ B :=
  sSup_unitVec_opt_le
    (MaxDicut.exists_isMaxOn_dicutSdpValue (F := EuclideanSpace ℝ (Option V)) ends w) hB

/-- Arc-local triangle-inequality (`BS`) MAX-DICUT SDP optimum on `EuclideanSpace ℝ (Option V)`. -/
noncomputable def maxDicutBsSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
    (∀ o, ‖v o‖ = 1) ∧ SatisfiesDicutTriangle ends v ∧ MaxDicut.dicutSdpValue ends w v = r}

/-- Definitional formula for `maxDicutBsSdpOpt`. -/
theorem maxDicutBsSdpOpt_def [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    maxDicutBsSdpOpt ends w = sSup {r : ℝ | ∃ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) ∧ SatisfiesDicutTriangle ends v ∧
        MaxDicut.dicutSdpValue ends w v = r} := by rfl

/-- Every triangle-feasible unit-vector assignment in any space is at most `maxDicutBsSdpOpt`. -/
theorem dicutSdpValue_le_maxDicutBsSdpOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ)
    {v : Option V → F} (hv : ∀ o, ‖v o‖ = 1) (htri : SatisfiesDicutTriangle ends v) :
    MaxDicut.dicutSdpValue ends w v ≤ maxDicutBsSdpOpt ends w := by
  obtain ⟨v', hv', hinner⟩ := exists_euclidean_unitVectors_inner_eq hv
  have hval : MaxDicut.dicutSdpValue ends w v' = MaxDicut.dicutSdpValue ends w v :=
    Finset.sum_congr rfl fun e _ => by simp only [hinner]
  exact hval ▸ le_sSup_unitVec_opt_pred
    (MaxDicut.exists_isMaxOn_dicutSdpValue (F := EuclideanSpace ℝ (Option V)) ends w) hv'
    fun e a b => (inner_bs_congr hinner (ends e).1 (ends e).2 a b).symm ▸ htri e a b

/-- Upper-bounding `maxDicutBsSdpOpt` from a uniform bound over triangle-feasible unit vectors. -/
theorem maxDicutBsSdpOpt_le_of_forall [Fintype V] {ends : ι → V × V} {w : ι → ℝ} {B : ℝ}
    (hB : ∀ v : Option V → EuclideanSpace ℝ (Option V),
      (∀ o, ‖v o‖ = 1) → SatisfiesDicutTriangle ends v → MaxDicut.dicutSdpValue ends w v ≤ B) :
    maxDicutBsSdpOpt ends w ≤ B := by
  obtain ⟨v₀, hv₀, htri₀⟩ := exists_const_unitVec_triangle V
  exact csSup_le ⟨_, v₀, hv₀, fun _ a b => htri₀ _ _ a b, rfl⟩
    fun _ ⟨v, hv, htri, hr⟩ => hr ▸ hB v hv htri

/-- **Exact MAX-DICUT Basic SDP vs `BS` equality**. -/
theorem sdpValue_maxDicutGCSP_eq_bsOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    (maxDicutGCSP ends w).sdpValue = maxDicutBsSdpOpt ends w := by
  obtain ⟨S, hS⟩ := (maxDicutGCSP ends w).exists_basicSdpSolution_obj_eq_sdpValue
  refine le_antisymm ?_ (maxDicutBsSdpOpt_le_of_forall fun v hv htv =>
    obj_maxDicutBasicSdpOfUnitVectors ends w hv htv ▸
      (maxDicutBasicSdpOfUnitVectors ends w hv htv).obj_le_sdpValue)
  rw [← hS, obj_maxDicutGCSP]
  exact dicutSdpValue_le_maxDicutBsSdpOpt ends w S.norm_toOptionVec
    (satisfiesDicutTriangle_toOptionVec ends w S)

/-- Basic SDP for MAX-DICUT dominates Goemans-Williamson's triangle-free `(P'')`. -/
theorem sdpValue_maxDicutGCSP_le_gwOpt [Fintype V] (ends : ι → V × V) (w : ι → ℝ) :
    (maxDicutGCSP ends w).sdpValue ≤ maxDicutGwSdpOpt ends w := by
  obtain ⟨S, hS⟩ := (maxDicutGCSP ends w).exists_basicSdpSolution_obj_eq_sdpValue
  rw [← hS, obj_maxDicutGCSP]
  exact dicutSdpValue_le_maxDicutGwSdpOpt ends w S.norm_toOptionVec

/-- **Exact MAX-DICUT equality on balanced (Eulerian) digraphs**:
`2 * sdpValue (maxDicutGCSP) = sdpValue (maxCutGCSP)` and `sdpValue = maxDicutGwSdpOpt`. -/
theorem sdpValue_maxDicutGCSP_eq_gwOpt_of_isBalancedDigraph [Fintype V]
    {ends : ι → V × V} {w : ι → ℝ} (hbal : MaxDicut.IsBalancedDigraph ends w) :
    2 * (maxDicutGCSP ends w).sdpValue = (maxCutGCSP ends w).sdpValue ∧
      (maxDicutGCSP ends w).sdpValue = maxDicutGwSdpOpt ends w := by
  have h2eq : 2 * (maxDicutGCSP ends w).sdpValue = (maxCutGCSP ends w).sdpValue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := (maxDicutGCSP ends w).exists_basicSdpSolution_obj_eq_sdpValue
      rw [← hS, obj_maxDicutGCSP,
        MaxDicut.two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph hbal S.toOptionVec,
        sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt]
      exact sdpValue_le_maxCutGwSdpOpt ends w fun x => S.norm_toOptionVec (some x)
    · obtain ⟨u, hu, hval⟩ := exists_opt_maxCut_euclidean ends w
      have hbal_eq :=
        MaxDicut.two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph hbal (adjoinOrthAnchor u)
      have hcut_eq : MaxCut.sdpValue ends w (fun x => adjoinOrthAnchor u (some x)) =
          MaxCut.sdpValue ends w u :=
        Finset.sum_congr rfl fun e _ => by rw [inner_adjoinOrthAnchor_some]
      have hle := (obj_maxDicutBasicSdpOfUnitVectors ends w (norm_adjoinOrthAnchor hu)
        (fun _ a b => triangle_adjoinOrthAnchor hu _ _ a b)).symm.trans_le
        (maxDicutBasicSdpOfUnitVectors ends w (norm_adjoinOrthAnchor hu)
          (fun _ a b => triangle_adjoinOrthAnchor hu _ _ a b)).obj_le_sdpValue
      linarith
  refine ⟨h2eq, le_antisymm (sdpValue_maxDicutGCSP_le_gwOpt ends w)
    (maxDicutGwSdpOpt_le_of_forall fun v hv => ?_)⟩
  have h1 := MaxDicut.two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph hbal v
  have h2 := sdpValue_le_maxCutGwSdpOpt ends w (fun x => hv (some x))
  rw [← sdpValue_maxCutGCSP_eq_maxCutGwSdpOpt, ← h2eq] at h2
  linarith

/-- **Strict separation for MAX-DICUT**: on the 4-arc unbalanced digraph
`{(0, 2), (1, 2), (0, 1), (1, 0)}` on `Fin 3`, the Basic SDP has exact value `2`, whereas
Goemans-Williamson's triangle-free `(P'')` attains `≥ 9 / 4`. -/
theorem maxDicut_basicSdp_lt_gwSdp :
    let ends : Fin 4 → Fin 3 × Fin 3 := ![(0, 2), (1, 2), (0, 1), (1, 0)]
    let w : Fin 4 → ℝ := fun _ => 1
    (maxDicutGCSP ends w).sdpValue = 2 ∧ (9 / 4 : ℝ) ≤ maxDicutGwSdpOpt ends w := by
  intro ends w
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine WeightedGCSP.sdpValue_le_of_forall_vector fun S => ?_
    rw [obj_maxDicutGCSP]
    have htri := satisfiesDicutTriangle_toOptionVec ends w S 2 false false
    have h1 := satisfiesDicutTriangle_toOptionVec ends w S 0 true true
    have h2 := satisfiesDicutTriangle_toOptionVec ends w S 1 true true
    simp only [ends, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, boolSign_true, boolSign_false, one_smul, neg_smul,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_self_eq_one (S.norm_toOptionVec none),
      real_inner_comm (S.toOptionVec none)] at htri h1 h2
    simp only [MaxDicut.dicutSdpValue, w, ends, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, one_mul, real_inner_comm (S.toOptionVec none),
      real_inner_comm (S.toOptionVec (some 0)) (S.toOptionVec (some 1))]
    linarith
  · have heval : (maxDicutGCSP ends w).eval ![true, true, false] = 2 := by
      rw [eval_maxDicutGCSP, MaxDicut.dicutValue, Fin.sum_univ_four]
      simp [ends, w]
      norm_num
    exact heval ▸ (maxDicutGCSP ends w).eval_le_sdpValue ![true, true, false]
  · let v : Option (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun o => planarSepVec (o.elim 0 Fin.succ)
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hval : MaxDicut.dicutSdpValue ends w v = 9 / 4 := by
      simp only [MaxDicut.dicutSdpValue, w, ends, v, Fin.sum_univ_four, Option.elim_none,
        Option.elim_some, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show Fin.succ (2 : Fin 3) = 3 from rfl, planarSepVec, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons, one_mul, RCLike.inner_apply,
        conj_trivial]
      nlinarith [hsqrt]
    exact hval ▸ dicutSdpValue_le_maxDicutGwSdpOpt ends w fun o => norm_planarSepVec _

/-- Nonnegative-weight MAX-DICUT satisfies `HasRoundingRatio β_GW` under the Basic SDP. -/
theorem hasRoundingRatio_maxDicutGCSP (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (maxDicutGCSP ends w).HasRoundingRatio
      Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant := by
  obtain ⟨_, S, hS⟩ := (maxDicutGCSP ends w).exists_basicSdpSolution_fin_obj_eq_sdpValue
  obtain ⟨r, hr⟩ := MeasureTheory.exists_integral_le
    (MaxDicut.integrable_dicutValue_dicutHyperplaneSet ends w S.toOptionVec
      (ProbabilityTheory.stdGaussian _))
  have hgw := MaxDicut.goemansWilliamsonDicutConstant_mul_dicutSdpValue_le_integral ends hw
    S.norm_toOptionVec
  rw [← obj_maxDicutGCSP, hS] at hgw
  exact (WeightedGCSP.hasRoundingRatio_iff ..).mpr
    (((hgw.trans hr).trans_eq (eval_maxDicutGCSP ..).symm).trans
      (WeightedGCSP.eval_le_integralOpt _ _))

/-- Balanced (Eulerian) nonnegative-weight MAX-DICUT satisfies `HasRoundingRatio α_GW`. -/
theorem hasRoundingRatio_maxDicutGCSP_of_isBalancedDigraph (ends : ι → V × V)
    {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hbal : MaxDicut.IsBalancedDigraph ends w) :
    (maxDicutGCSP ends w).HasRoundingRatio Real.goemansWilliamsonConstant := by
  obtain ⟨n, S, hS⟩ := (maxDicutGCSP ends w).exists_basicSdpSolution_fin_obj_eq_sdpValue
  let v : V → EuclideanSpace ℝ (Fin n) := fun x => S.toOptionVec (some x)
  obtain ⟨r, hr⟩ := MeasureTheory.exists_integral_le
    (MaxCut.integrable_cutValue_hyperplaneSide ends w v (ProbabilityTheory.stdGaussian _))
  have hgw := MaxCut.goemansWilliamsonConstant_mul_sdpValue_le_integral ends hw
    (fun x => S.norm_toOptionVec (some x))
  rw [← MaxDicut.two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph hbal S.toOptionVec,
    ← obj_maxDicutGCSP, hS] at hgw
  have hcut : MaxCut.cutValue ends w (MaxCut.hyperplaneSide v r) ≤
      2 * (maxDicutGCSP ends w).integralOpt := by
    rw [← MaxDicut.two_mul_dicutValue_eq_cutValue_of_isBalancedDigraph hbal, ← eval_maxDicutGCSP]
    exact mul_le_mul_of_nonneg_left (WeightedGCSP.eval_le_integralOpt _ _) (by norm_num)
  exact (WeightedGCSP.hasRoundingRatio_iff ..).mpr (by linarith)

end MaxDicutBridge

end Cslib.Algorithms.Optimization.SDP
