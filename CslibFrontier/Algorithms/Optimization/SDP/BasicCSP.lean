/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CSP.MaxCSP
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Data.Fintype.FinTwoArrow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Basic SDP relaxation for finite-domain generalized CSPs

Weighted generalized constraint satisfaction problems (GCSPs) over a finite domain `D` and
Raghavendra's canonical Basic SDP (`LC`) relaxation in anchored vector + local-distribution form
and PSD Gram-matrix form [Raghavendra2009Thesis, Sections 4.3--4.5, 4.8, 7.2, and 7.4].

## Main definitions

* `Cslib.Algorithms.Optimization.SDP.boolSign`: Boolean `{±1}` sign encoding (`true ↦ 1`,
  `false ↦ -1`).
* `Cslib.Algorithms.Optimization.SDP.WeightedPayoffConstraint`, `WeightedGCSP`,
  `WeightedMaxCSPBridge.toWeightedGCSP`: weighted arity-`k` GCSPs and `WeightedMaxCSP` bridge.
* `Cslib.Algorithms.Optimization.SDP.IsScopeConsistent`, `localPairProb`: scope consistency
  (handling repeated variables and self-loops) and pairwise local marginals.
* `Cslib.Algorithms.Optimization.SDP.BasicSdpSolution`, `BasicSdpGramSolution`: vector +
  local-distribution (`LC`) and PSD Gram-matrix Basic SDP solutions.
* `Cslib.Algorithms.Optimization.SDP.WeightedGCSP.sdpValue`, `integralityGap`, `HasRoundingRatio`:
  optimal Basic SDP value, integrality gap, and division-free rounding ratio.
* `Cslib.Algorithms.Optimization.SDP.BasicSdpSolution.IsAlphaSmooth`, `uniform`, `mixUniform`,
  `smooth`: `α`-smoothness and uniform-mixing smoothing [Raghavendra2009Thesis, Lemma 7.4.1].
* `Cslib.Algorithms.Optimization.SDP.threeCycleMaxCut`, `threeCycleMaxCutWitness`: 3-cycle gap
  witness (`2 / 3 < 3 / 4`).

## Main results

* `WeightedMaxCSPBridge.eval_toWeightedGCSP`, `WeightedMaxCSPBridge.integralOpt_toWeightedGCSP`:
  exact bridge from `Cslib.Logic.PL.WeightedMaxCSP`.
* `basicSdpVector_iff_gram`, `BasicSdpGramSolution.exists_vectorSolution`: exact equivalence
  between vector + local-distribution and PSD Gram-matrix Basic SDP solutions.
* `WeightedGCSP.exists_basicSdpGramSolution_obj_eq_sdpValue`,
  `WeightedGCSP.exists_basicSdpSolution_fin_obj_eq_sdpValue`,
  `WeightedGCSP.exists_basicSdpSolution_obj_eq_sdpValue`, `WeightedGCSP.integralOpt_le_sdpValue`:
  compactness, attainment of `sdpValue` (for arbitrary `V`), and relaxation soundness.
* `BasicSdpSolution.smooth_isAlphaSmooth`, `BasicSdpSolution.abs_smooth_obj_sub_le`:
  `α`-smoothing feasibility and objective perturbation bound [Raghavendra2009Thesis, Lemma 7.4.1].
* `threeCycleMaxCut_integralOpt`, `threeCycleMaxCut_sdpValue`: exact 3-cycle gap `2 / 3 < 3 / 4`.

## References

* [P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their Limits*
  ][Raghavendra2009Thesis], Chapter 4 (Sections 4.3--4.5, 4.8, pp. 52--59, 65--66) and Chapter 7
  (Sections 7.2 and 7.4, pp. 122--126).
* [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?*
  ][Raghavendra2008].
-/

public section

open Finset Set
open scoped RealInnerProductSpace BigOperators

namespace Cslib.Algorithms.Optimization.SDP

/-! ### Boolean `{±1}` sign encoding -/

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
  cases b <;> simp
/-- The absolute value of a Boolean sign is `1`. -/
@[simp, scoped grind =] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp
/-- Negating a Boolean flips its sign. -/
@[simp, scoped grind =] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp

/-! ### Weighted generalized CSP instances -/

/-- A weighted arity-`k` payoff constraint over variables `V` and domain `D`
[Raghavendra2009Thesis, Definition 7.2.1]. -/
@[ext] structure WeightedPayoffConstraint (V D : Type*) (k : ℕ) where
  /-- Ordered tuple of `k` variables read by the constraint. -/
  scope : Fin k → V
  /-- Payoff function on local assignments `Fin k → D`. -/
  payoff : (Fin k → D) → ℝ
  /-- Weight assigned to this constraint. -/
  weight : ℝ

namespace WeightedPayoffConstraint

variable {V D : Type*} {k : ℕ}

/-- Weighted payoff earned by assignment `σ : V → D` on constraint `c`. -/
@[expose] def eval (c : WeightedPayoffConstraint V D k) (σ : V → D) : ℝ :=
  c.weight * c.payoff (fun r => σ (c.scope r))

/-- Definitional formula for `WeightedPayoffConstraint.eval`. -/
@[simp, scoped grind =] theorem eval_eq (c : WeightedPayoffConstraint V D k) (σ : V → D) :
    c.eval σ = c.weight * c.payoff (fun r => σ (c.scope r)) := rfl

end WeightedPayoffConstraint

/-- A weighted arity-`k` generalized CSP (GCSP) instance over variables `V` and domain `D`
[Raghavendra2009Thesis, Definition 7.2.2]. -/
@[ext] structure WeightedGCSP (V D : Type*) (k : ℕ) where
  /-- Weighted payoff constraints of the instance, counted with multiplicity. -/
  constraints : List (WeightedPayoffConstraint V D k)

namespace WeightedGCSP

variable {V D : Type*} {k : ℕ}

/-- Total weighted payoff achieved by an integral assignment `σ : V → D`. -/
@[expose] def eval (I : WeightedGCSP V D k) (σ : V → D) : ℝ := (I.constraints.map (·.eval σ)).sum

/-- Total constraint weight of `I`. -/
@[expose] def totalWeight (I : WeightedGCSP V D k) : ℝ := (I.constraints.map (·.weight)).sum

/-- Predicate asserting that every constraint weight in `I` is nonnegative. -/
def NonnegWeights (I : WeightedGCSP V D k) : Prop := ∀ c ∈ I.constraints, 0 ≤ c.weight

/-- Unfolding characterization of `NonnegWeights`. -/
theorem nonnegWeights_iff (I : WeightedGCSP V D k) :
    I.NonnegWeights ↔ ∀ c ∈ I.constraints, 0 ≤ c.weight := Iff.rfl

/-- Index-based characterization of `NonnegWeights`. -/
theorem nonnegWeights_iff_get (I : WeightedGCSP V D k) :
    I.NonnegWeights ↔ ∀ c : Fin I.constraints.length, 0 ≤ (I.constraints.get c).weight :=
  List.forall_mem_iff_get

/-- Predicate asserting that every constraint payoff in `I` lies in `[L, U]`. -/
def PayoffBounded (I : WeightedGCSP V D k) (L U : ℝ) : Prop :=
  ∀ c ∈ I.constraints, ∀ x : Fin k → D, c.payoff x ∈ Set.Icc L U

/-- Unfolding characterization of `PayoffBounded`. -/
theorem payoffBounded_iff (I : WeightedGCSP V D k) (L U : ℝ) :
    I.PayoffBounded L U ↔ ∀ c ∈ I.constraints, ∀ x : Fin k → D, c.payoff x ∈ Set.Icc L U := Iff.rfl

/-- Index-based characterization of `PayoffBounded`. -/
theorem payoffBounded_iff_get (I : WeightedGCSP V D k) (L U : ℝ) :
    I.PayoffBounded L U ↔ ∀ (c : Fin I.constraints.length) (x : Fin k → D),
      (I.constraints.get c).payoff x ∈ Set.Icc L U := List.forall_mem_iff_get

/-- An empty GCSP instance evaluates to `0` on every assignment. -/
@[simp, scoped grind =] theorem eval_nil (σ : V → D) : (⟨[]⟩ : WeightedGCSP V D k).eval σ = 0 := rfl

/-- An empty GCSP instance has total weight `0`. -/
@[simp, scoped grind =] theorem totalWeight_nil : (⟨[]⟩ : WeightedGCSP V D k).totalWeight = 0 := rfl

/-- Express `eval` as a finite sum over `Fin I.constraints.length`. -/
theorem eval_eq_sum_fin (I : WeightedGCSP V D k) (σ : V → D) :
    I.eval σ = ∑ c : Fin I.constraints.length, (I.constraints.get c).eval σ :=
  (congrArg List.sum <| (congrArg (List.map (WeightedPayoffConstraint.eval · σ))
    (List.ofFn_get I.constraints).symm).trans List.map_ofFn).trans List.sum_ofFn

/-- Express `totalWeight` as a finite sum over `Fin I.constraints.length`. -/
theorem totalWeight_eq_sum_fin (I : WeightedGCSP V D k) :
    I.totalWeight = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight :=
  (congrArg List.sum <| (congrArg (List.map WeightedPayoffConstraint.weight)
    (List.ofFn_get I.constraints).symm).trans List.map_ofFn).trans List.sum_ofFn

/-- Total weight of a nonnegative-weight instance is nonnegative. -/
theorem totalWeight_nonneg {I : WeightedGCSP V D k} (hw : I.NonnegWeights) : 0 ≤ I.totalWeight :=
  I.totalWeight_eq_sum_fin ▸ Finset.sum_nonneg fun c _ => (nonnegWeights_iff_get I).mp hw c

/-- Upper bound on `eval` from nonnegative weights and bounded payoffs. -/
theorem eval_le_totalWeight_mul {I : WeightedGCSP V D k} {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) (σ : V → D) :
    I.eval σ ≤ I.totalWeight * U := by
  rw [eval_eq_sum_fin, totalWeight_eq_sum_fin, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    ((payoffBounded_iff_get I L U).mp hb c _).2 ((nonnegWeights_iff_get I).mp hw c)

/-- Lower bound on `eval` from nonnegative weights and bounded payoffs. -/
theorem totalWeight_mul_le_eval {I : WeightedGCSP V D k} {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) (σ : V → D) :
    I.totalWeight * L ≤ I.eval σ := by
  rw [eval_eq_sum_fin, totalWeight_eq_sum_fin, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    ((payoffBounded_iff_get I L U).mp hb c _).1 ((nonnegWeights_iff_get I).mp hw c)

/-- Maximum weighted payoff achievable by an integral assignment `σ : V → D`. -/
noncomputable def integralOpt (I : WeightedGCSP V D k) : ℝ := sSup (Set.range I.eval)

/-- Definitional formula for `WeightedGCSP.integralOpt`. -/
theorem integralOpt_def (I : WeightedGCSP V D k) : I.integralOpt = sSup (Set.range I.eval) := by rfl

private theorem finite_range_eval [Finite D] (I : WeightedGCSP V D k) : (Set.range I.eval).Finite :=
  ((Set.finite_univ (α := Fin I.constraints.length → Fin k → D)).image fun f =>
    ∑ c : Fin I.constraints.length,
      (I.constraints.get c).weight * (I.constraints.get c).payoff (f c)).subset <| by
    rintro _ ⟨σ, rfl⟩
    exact ⟨fun c r => σ ((I.constraints.get c).scope r), Set.mem_univ _, (I.eval_eq_sum_fin σ).symm⟩

/-- Every assignment achieves at most `integralOpt`. -/
theorem eval_le_integralOpt [Finite D] (I : WeightedGCSP V D k) (σ : V → D) :
    I.eval σ ≤ I.integralOpt := le_csSup I.finite_range_eval.bddAbove ⟨σ, rfl⟩

/-- Some integral assignment attains `integralOpt`. -/
theorem exists_eval_eq_integralOpt [Finite D] [Nonempty D] (I : WeightedGCSP V D k) :
    ∃ σ : V → D, I.eval σ = I.integralOpt :=
  let ⟨d⟩ := ‹Nonempty D›
  I.finite_range_eval.isCompact.sSup_mem ⟨I.eval (fun _ => d), fun _ => d, rfl⟩

/-- Upper-bounding `integralOpt` from a uniform bound over all assignments. -/
theorem integralOpt_le_of_forall [Nonempty D] {I : WeightedGCSP V D k} {B : ℝ}
    (hB : ∀ σ : V → D, I.eval σ ≤ B) : I.integralOpt ≤ B :=
  let ⟨d⟩ := ‹Nonempty D›
  csSup_le ⟨I.eval (fun _ => d), fun _ => d, rfl⟩ fun _ ⟨σ, hσ⟩ => hσ ▸ hB σ

/-- The empty GCSP instance has integral optimum `0`. -/
@[simp, scoped grind =] theorem integralOpt_nil : (⟨[]⟩ : WeightedGCSP V D k).integralOpt = 0 := by
  have hsub : Set.range (⟨[]⟩ : WeightedGCSP V D k).eval ⊆ {0} := fun _ ⟨_, h⟩ => h ▸ rfl
  rcases Set.subset_singleton_iff_eq.mp hsub with h | h <;> simp [integralOpt, h]

end WeightedGCSP

/-! ### Bridge from `Cslib.Logic.PL.WeightedMaxCSP` -/

namespace WeightedMaxCSPBridge

open Cslib.Logic.PL

variable {Rel D : Type*} (sem : Rel → List D → Bool) (k : ℕ)
  (F : WeightedMaxCSP Rel ℕ ℝ) (hvars : ∀ v ∈ F.vars, v < F.numVars)
  (hlen : ∀ c ∈ F.constraints, c.scope.length = k)

/-- Convert a uniform-arity `Cslib.Logic.PL.WeightedMaxCSP Rel ℕ ℝ` whose occurring variables all
lie below `F.numVars` into a `WeightedGCSP (Fin F.numVars) D k` with `{0, 1}` payoffs. -/
@[expose] def toWeightedGCSP : WeightedGCSP (Fin F.numVars) D k :=
  ⟨F.constraints.attach.map fun ⟨c, hc⟩ =>
    { scope := fun r =>
        ⟨c.scope[r.val]'(hlen c hc ▸ r.isLt),
          hvars _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩)⟩
      payoff := fun x => if sem c.rel (List.ofFn x) then 1 else 0
      weight := c.weight }⟩

/-- `toWeightedGCSP` preserves the number of constraints. -/
@[simp, scoped grind =] theorem length_toWeightedGCSP :
    (toWeightedGCSP sem k F hvars hlen).constraints.length = F.constraints.length := by
  simp [toWeightedGCSP]

/-- `toWeightedGCSP` has nonnegative weights iff every constraint of `F` has nonnegative weight. -/
theorem nonnegWeights_toWeightedGCSP :
    (toWeightedGCSP sem k F hvars hlen).NonnegWeights ↔ ∀ c ∈ F.constraints, 0 ≤ c.weight := by
  simp [WeightedGCSP.nonnegWeights_iff, toWeightedGCSP]

/-- `toWeightedGCSP` preserves the total constraint weight of `F`. -/
@[simp, scoped grind =] theorem totalWeight_toWeightedGCSP :
    (toWeightedGCSP sem k F hvars hlen).totalWeight =
      (F.constraints.map WeightedConstraint.weight).sum := by
  simp [WeightedGCSP.totalWeight, toWeightedGCSP, List.map_map, Function.comp_def]

/-- Every payoff in `toWeightedGCSP` lies in `[0, 1]`. -/
theorem payoffBounded_toWeightedGCSP : (toWeightedGCSP sem k F hvars hlen).PayoffBounded 0 1 := by
  intro c hc x
  simp only [toWeightedGCSP, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
  obtain ⟨_, _, rfl⟩ := hc
  dsimp only
  split_ifs <;> simp

/-- `toWeightedGCSP` agrees identically with `WeightedMaxCSP.score` on every declared assignment. -/
@[simp, scoped grind =] theorem eval_toWeightedGCSP [Inhabited D] (x : Fin F.numVars → D) :
    (toWeightedGCSP sem k F hvars hlen).eval x = F.score sem x := by
  rw [WeightedGCSP.eval, WeightedMaxCSP.score, WeightedMaxCSP.evalScore, toWeightedGCSP,
    List.map_map]
  refine congrArg List.sum <| List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < F.constraints.length := by simpa using hi
  have hc : F.constraints[i] ∈ F.constraints := List.getElem_mem hi'
  have hscope : List.ofFn (fun r : Fin k =>
      x ⟨F.constraints[i].scope[r.val]'(r.isLt.trans_eq (hlen _ hc).symm),
        hvars _ (List.mem_flatMap.mpr ⟨_, hc, List.getElem_mem _⟩)⟩) =
      F.constraints[i].scope.map (MaxCSP.assignment F.numVars x) := by
    refine List.ext_getElem (by simp [hlen _ hc]) fun j hj _ => ?_
    have hj' : j < F.constraints[i].scope.length := by simpa [hlen _ hc] using hj
    simp [MaxCSP.assignment_lt x (hvars _ (List.mem_flatMap.mpr ⟨_, hc, List.getElem_mem hj'⟩))]
  simp only [List.getElem_map, List.getElem_attach, Function.comp_apply,
    WeightedPayoffConstraint.eval, WeightedConstraint.evalWeight, hscope]
  split_ifs <;> ring

/-- `toWeightedGCSP` has the exact same integral optimum as `WeightedMaxCSP.optimum`. -/
@[simp, scoped grind =] theorem integralOpt_toWeightedGCSP [Fintype D] [Inhabited D] :
    (toWeightedGCSP sem k F hvars hlen).integralOpt = F.optimum sem :=
  le_antisymm
    (WeightedGCSP.integralOpt_le_of_forall fun x =>
      (eval_toWeightedGCSP sem k F hvars hlen x).trans_le (F.score_le_optimum sem x))
    (WeightedMaxCSP.optimum_le_of_forall fun x =>
      (eval_toWeightedGCSP sem k F hvars hlen x).symm.trans_le
        (WeightedGCSP.eval_le_integralOpt _ x))

end WeightedMaxCSPBridge

/-! ### Scope consistency and local pair marginals -/

/-- A local tuple `x : Fin k → D` is consistent with `scope : Fin k → V` if repeated variable
positions receive identical domain values. -/
def IsScopeConsistent {V D : Type*} {k : ℕ} (scope : Fin k → V) (x : Fin k → D) : Prop :=
  ∀ r s : Fin k, scope r = scope s → x r = x s

/-- Unfolding characterization of `IsScopeConsistent`. -/
theorem isScopeConsistent_iff {V D : Type*} {k : ℕ} (scope : Fin k → V) (x : Fin k → D) :
    IsScopeConsistent scope x ↔ ∀ r s : Fin k, scope r = scope s → x r = x s := Iff.rfl

/-- Every tuple induced by a global assignment `σ : V → D` is scope-consistent. -/
@[simp] theorem isScopeConsistent_comp {V D : Type*} {k : ℕ} (scope : Fin k → V) (σ : V → D) :
    IsScopeConsistent scope (fun r => σ (scope r)) := fun _ _ h => congrArg σ h

/-- When `scope` is injective (no repeated variables), every local tuple is scope-consistent. -/
theorem isScopeConsistent_of_injective {V D : Type*} {k : ℕ} {scope : Fin k → V}
    (hinj : Function.Injective scope) (x : Fin k → D) : IsScopeConsistent scope x :=
  fun _ _ h => congrArg x (hinj h)

/-- Pairwise marginal probability `Pr_{x ~ μ}[x r = a ∧ x s = b]` of `μ : (Fin k → D) → ℝ`. -/
noncomputable def localPairProb {D : Type*} [Fintype D] {k : ℕ}
    (μ : (Fin k → D) → ℝ) (r s : Fin k) (a b : D) : ℝ :=
  open Classical in ∑ x : Fin k → D, if x r = a ∧ x s = b then μ x else 0

section LocalPairProb

variable {D : Type*} [Fintype D] {k : ℕ}

/-- Definitional formula for `localPairProb`. -/
theorem localPairProb_def [DecidableEq D] (μ : (Fin k → D) → ℝ) (r s : Fin k) (a b : D) :
    localPairProb μ r s a b = ∑ x : Fin k → D, if x r = a ∧ x s = b then μ x else 0 := by
  classical exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

/-- `localPairProb` is nonnegative when `μ` is nonnegative. -/
theorem localPairProb_nonneg {μ : (Fin k → D) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (r s : Fin k) (a b : D) :
    0 ≤ localPairProb μ r s a b := by
  classical
  rw [localPairProb_def]
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ x; exact le_rfl]

/-- Swapping `(r, a)` and `(s, b)` leaves `localPairProb` unchanged. -/
theorem localPairProb_symm (μ : (Fin k → D) → ℝ) (r s : Fin k) (a b : D) :
    localPairProb μ r s a b = localPairProb μ s r b a := by
  classical simp only [localPairProb_def, and_comm]

/-- Distinct domain values at the same coordinate have zero pair probability. -/
@[simp, scoped grind =] theorem localPairProb_same_of_ne (μ : (Fin k → D) → ℝ) (r : Fin k)
    {a b : D} (hab : a ≠ b) : localPairProb μ r r a b = 0 := by
  classical
  rw [localPairProb_def]
  exact Finset.sum_eq_zero fun x _ => ite_eq_right fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)

/-- Summing `localPairProb μ r s a b` over `b` yields the single-coordinate marginal at `(r, a)`. -/
@[simp] theorem sum_localPairProb_right (μ : (Fin k → D) → ℝ) (r s : Fin k) (a : D) :
    ∑ b : D, localPairProb μ r s a b = localPairProb μ r r a a := by
  classical
  simp only [localPairProb_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by by_cases hr : x r = a <;> simp [hr]

/-- Summing `localPairProb μ r s a b` over `a` yields the single-coordinate marginal at `(s, b)`. -/
@[simp] theorem sum_localPairProb_left (μ : (Fin k → D) → ℝ) (r s : Fin k) (b : D) :
    ∑ a : D, localPairProb μ r s a b = localPairProb μ s s b b :=
  (Finset.sum_congr rfl fun a _ => localPairProb_symm μ r s a b).trans
    (sum_localPairProb_right μ s r b)

/-- Summing the diagonal marginal `localPairProb μ r r a a` over `a` gives `∑ x, μ x`. -/
@[simp] theorem sum_localPairProb_diag (μ : (Fin k → D) → ℝ) (r : Fin k) :
    ∑ a : D, localPairProb μ r r a a = ∑ x : Fin k → D, μ x := by
  classical
  simp only [localPairProb_def, and_self]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- Linearity of `localPairProb` under finite weighted sums. -/
theorem localPairProb_finset_sum {α : Type*} (s : Finset α) (w : α → ℝ)
    (μ : α → (Fin k → D) → ℝ) (r t : Fin k) (a b : D) :
    localPairProb (fun x => ∑ i ∈ s, w i * μ i x) r t a b =
      ∑ i ∈ s, w i * localPairProb (μ i) r t a b := by
  classical
  simp only [localPairProb_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- Linearity of `localPairProb` under binary linear combinations. -/
theorem localPairProb_add_smul (c₁ c₂ : ℝ) (μ₁ μ₂ : (Fin k → D) → ℝ) (r s : Fin k) (a b : D) :
    localPairProb (fun x => c₁ * μ₁ x + c₂ * μ₂ x) r s a b =
      c₁ * localPairProb μ₁ r s a b + c₂ * localPairProb μ₂ r s a b := by
  simpa [Fintype.sum_bool] using localPairProb_finset_sum Finset.univ
    (fun t : Bool => if t then c₁ else c₂) (fun t => if t then μ₁ else μ₂) r s a b

/-- `localPairProb` of a point mass at `x₀`. -/
theorem localPairProb_single [DecidableEq D] (x₀ : Fin k → D) (r s : Fin k) (a b : D) :
    localPairProb (fun x => if x = x₀ then (1 : ℝ) else 0) r s a b =
      if x₀ r = a ∧ x₀ s = b then 1 else 0 := by
  rw [localPairProb_def, Finset.sum_eq_single x₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **Core step of Observations 4.5.1--4.5.2** [Raghavendra2009Thesis, pp. 58--59]:
vector families matching pairwise marginals of a common weight function share the same sum. -/
theorem sum_eq_sum_of_localPairProb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : D → E} {μ : (Fin k → D) → ℝ} (r s : Fin k)
    (huu : ∀ a b, ⟪u a, u b⟫ = localPairProb μ r r a b)
    (hww : ∀ a b, ⟪w a, w b⟫ = localPairProb μ s s a b)
    (huw : ∀ a b, ⟪u a, w b⟫ = localPairProb μ r s a b) :
    ∑ a : D, u a = ∑ b : D, w b := by
  have hinner {f g : D → E} {t₁ t₂ : Fin k}
      (h : ∀ a b, ⟪f a, g b⟫ = localPairProb μ t₁ t₂ a b) :
      ⟪∑ a : D, f a, ∑ b : D, g b⟫ = ∑ x : Fin k → D, μ x := by
    rw [sum_inner]
    simp_rw [inner_sum, h, sum_localPairProb_right, sum_localPairProb_diag]
  have hdiff : ‖(∑ a : D, u a) - ∑ b : D, w b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner huu, hinner hww, hinner huw]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

end LocalPairProb

/-! ### Vector + local-distribution Basic SDP (`LC`) relaxation -/

/-- A feasible solution to Raghavendra's canonical Basic SDP (`LC`) relaxation in anchored
vector + local-distribution form [Raghavendra2009Thesis, Section 4.8 Eqs. (4.14)--(4.16) and
Section 7.2.1 Eqs. (7.1)--(7.3)]. -/
@[ext] structure BasicSdpSolution {V D : Type*} [Fintype D] {k : ℕ}
    (I : WeightedGCSP V D k) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Distinguished unit anchor vector `b₀`. -/
  unitVec : E
  /-- Variable-value vectors `b_{i, a}` for each variable `i` and domain value `a`. -/
  vec : V → D → E
  /-- Local probability distribution `μ_c` over `Fin k → D` for each constraint `c`. -/
  localDist : Fin I.constraints.length → (Fin k → D) → ℝ
  /-- Unit norm of the anchor vector: `‖b₀‖ = 1`. -/
  unitVec_norm : ‖unitVec‖ = 1
  /-- Orthogonality of distinct domain values for the same variable. -/
  vec_orth : ∀ i a b, a ≠ b → ⟪vec i a, vec i b⟫ = 0
  /-- Partition of unity: `∑ a, b_{i, a} = b₀` for every variable `i`. -/
  sum_vec_eq_unitVec : ∀ i, ∑ a : D, vec i a = unitVec
  /-- Nonnegativity of every local distribution. -/
  localDist_nonneg : ∀ c x, 0 ≤ localDist c x
  /-- Normalization of every local distribution. -/
  localDist_sum_eq_one : ∀ c, ∑ x : Fin k → D, localDist c x = 1
  /-- Pairwise moment consistency between SDP vectors and local distributions. -/
  inner_eq_localPairProb : ∀ (c : Fin I.constraints.length) (r s : Fin k) (a b : D),
    ⟪vec ((I.constraints.get c).scope r) a, vec ((I.constraints.get c).scope s) b⟫ =
      localPairProb (localDist c) r s a b

private theorem weighted_localDist_sum_le {V D : Type*} [Fintype D] {k : ℕ}
    {I : WeightedGCSP V D k} {L U : ℝ} (hw : I.NonnegWeights) (hb : I.PayoffBounded L U)
    {μ : Fin I.constraints.length → (Fin k → D) → ℝ} (hnn : ∀ c x, 0 ≤ μ c x)
    (h1 : ∀ c, ∑ x : Fin k → D, μ c x = 1) :
    ∑ c : Fin I.constraints.length,
      (I.constraints.get c).weight * ∑ x : Fin k → D, μ c x * (I.constraints.get c).payoff x ≤
      I.totalWeight * U := by
  rw [WeightedGCSP.totalWeight_eq_sum_fin, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((I.payoffBounded_iff_get L U).mp hb c x).2 (hnn c x)).trans_eq
      (by rw [← Finset.sum_mul, h1 c, one_mul])) (I.nonnegWeights_iff_get.mp hw c)

namespace BasicSdpSolution

variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Objective value of a Basic SDP solution: `∑ c, w_c * ∑ x, μ_c(x) * P_c(x)`. -/
noncomputable def obj (S : BasicSdpSolution I E) : ℝ := ∑ c : Fin I.constraints.length,
  (I.constraints.get c).weight * ∑ x : Fin k → D, S.localDist c x * (I.constraints.get c).payoff x

/-- Definitional formula for `BasicSdpSolution.obj`. -/
theorem obj_def (S : BasicSdpSolution I E) :
    S.obj = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ x : Fin k → D, S.localDist c x * (I.constraints.get c).payoff x := by rfl

/-- `⟪b₀, b₀⟫ = 1`. -/
@[scoped grind =] theorem inner_unitVec_self (S : BasicSdpSolution I E) :
    ⟪S.unitVec, S.unitVec⟫ = 1 :=
  (real_inner_self_eq_norm_sq S.unitVec).trans (by rw [S.unitVec_norm, one_pow])

/-- Anchor inner product equals squared norm: `⟪b_{i, a}, b₀⟫ = ‖b_{i, a}‖ ^ 2`
[Raghavendra2009Thesis, Eq. (4.7) and Eq. (7.2)]. -/
@[simp, scoped grind =] theorem inner_vec_unitVec (S : BasicSdpSolution I E) (i : V) (a : D) :
    ⟪S.vec i a, S.unitVec⟫ = ‖S.vec i a‖ ^ 2 := by
  classical
  rw [← S.sum_vec_eq_unitVec i, inner_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    fun b _ hba => S.vec_orth i a b hba.symm, real_inner_self_eq_norm_sq]

/-- Symmetric form `⟪b₀, b_{i, a}⟫ = ‖b_{i, a}‖ ^ 2`. -/
@[simp, scoped grind =] theorem inner_unitVec_vec (S : BasicSdpSolution I E) (i : V) (a : D) :
    ⟪S.unitVec, S.vec i a⟫ = ‖S.vec i a‖ ^ 2 := (real_inner_comm ..).trans (S.inner_vec_unitVec i a)

/-- Squared norms over the domain sum to `1`: `∑ a, ‖b_{i, a}‖ ^ 2 = 1`
[Raghavendra2009Thesis, Observation 4.5.1]. -/
@[simp] theorem sum_norm_sq_vec (S : BasicSdpSolution I E) (i : V) :
    ∑ a : D, ‖S.vec i a‖ ^ 2 = 1 := by
  have h : ⟪∑ a : D, S.vec i a, S.unitVec⟫ = 1 := by
    rw [S.sum_vec_eq_unitVec, S.inner_unitVec_self]
  simpa only [sum_inner, S.inner_vec_unitVec] using h

/-- Every vector squared norm is at most `1`. -/
theorem norm_vec_sq_le_one (S : BasicSdpSolution I E) (i : V) (a : D) : ‖S.vec i a‖ ^ 2 ≤ 1 :=
  S.sum_norm_sq_vec i ▸ Finset.single_le_sum (fun b _ => sq_nonneg ‖S.vec i b‖) (Finset.mem_univ a)

scoped grind_pattern norm_vec_sq_le_one => ‖S.vec i a‖

/-- Every vector has norm at most `1`. -/
theorem norm_vec_le_one (S : BasicSdpSolution I E) (i : V) (a : D) : ‖S.vec i a‖ ≤ 1 := by
  nlinarith [norm_nonneg (S.vec i a), S.norm_vec_sq_le_one i a]

/-- Local distributions assign probability `0` to tuples inconsistent with repeated variables. -/
theorem localDist_eq_zero_of_not_isScopeConsistent (S : BasicSdpSolution I E)
    (c : Fin I.constraints.length) {x : Fin k → D}
    (hx : ¬ IsScopeConsistent (I.constraints.get c).scope x) : S.localDist c x = 0 := by
  classical
  simp only [isScopeConsistent_iff, not_forall] at hx
  obtain ⟨r, s, hrs, hne⟩ := hx
  have h0 : localPairProb (S.localDist c) r s (x r) (x s) = 0 :=
    (S.inner_eq_localPairProb c r s (x r) (x s)).symm.trans (hrs ▸ S.vec_orth _ _ _ hne)
  rw [localPairProb_def] at h0
  simpa only [true_and, ↓reduceIte] using (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
    split_ifs <;> [exact S.localDist_nonneg c y; exact le_rfl]).mp h0 x (Finset.mem_univ x)

/-- Pairwise marginals agree across constraints sharing variables
[Raghavendra2009Thesis, Section 4.5, p. 58]. -/
theorem localPairProb_congr (S : BasicSdpSolution I E)
    {c₁ c₂ : Fin I.constraints.length} {r₁ s₁ r₂ s₂ : Fin k}
    (hr : (I.constraints.get c₁).scope r₁ = (I.constraints.get c₂).scope r₂)
    (hs : (I.constraints.get c₁).scope s₁ = (I.constraints.get c₂).scope s₂) (a b : D) :
    localPairProb (S.localDist c₁) r₁ s₁ a b = localPairProb (S.localDist c₂) r₂ s₂ a b := by
  rw [← S.inner_eq_localPairProb, ← S.inner_eq_localPairProb, hr, hs]

/-- `BasicSdpSolution` local-distribution upper bound from bounded payoffs. -/
theorem obj_le_totalWeight_mul (S : BasicSdpSolution I E) {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : S.obj ≤ I.totalWeight * U :=
  weighted_localDist_sum_le hw hb S.localDist_nonneg S.localDist_sum_eq_one

/-- `BasicSdpSolution` local-distribution lower bound from bounded payoffs. -/
theorem totalWeight_mul_le_obj (S : BasicSdpSolution I E) {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : I.totalWeight * L ≤ S.obj := by
  rw [obj, WeightedGCSP.totalWeight_eq_sum_fin, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (I.nonnegWeights_iff_get.mp hw c)
  exact (by rw [← Finset.sum_mul, S.localDist_sum_eq_one c, one_mul] :
      L = ∑ x : Fin k → D, S.localDist c x * L).trans_le <|
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ((I.payoffBounded_iff_get L U).mp hb c x).1 (S.localDist_nonneg c x)

/-- Embed an integral assignment `σ : V → D` into `BasicSdpSolution I E` using a unit vector `u`. -/
noncomputable def ofAssignment (I : WeightedGCSP V D k) {u : E} (hu : ‖u‖ = 1) (σ : V → D) :
    BasicSdpSolution I E where
  unitVec := u
  vec i a := open Classical in if σ i = a then u else 0
  localDist c x := open Classical in
    if x = (fun r => σ ((I.constraints.get c).scope r)) then 1 else 0
  unitVec_norm := hu
  vec_orth i a b hab := by classical split_ifs <;> simp_all
  sum_vec_eq_unitVec i := by classical simp
  localDist_nonneg c x := by classical split_ifs <;> norm_num
  localDist_sum_eq_one c := by classical simp
  inner_eq_localPairProb c r s a b := by
    classical
    rw [localPairProb_single]
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    split_ifs <;> simp_all

/-- Anchor vector of `ofAssignment`. -/
@[simp, scoped grind =] theorem ofAssignment_unitVec (I : WeightedGCSP V D k) {u : E}
    (hu : ‖u‖ = 1) (σ : V → D) : (ofAssignment I hu σ).unitVec = u := by rfl

/-- Variable-value vectors of `ofAssignment`. -/
@[simp, scoped grind =] theorem ofAssignment_vec [DecidableEq D] (I : WeightedGCSP V D k) {u : E}
    (hu : ‖u‖ = 1) (σ : V → D) (i : V) (a : D) :
    (ofAssignment I hu σ).vec i a = if σ i = a then u else 0 := by
  classical
  simp only [ofAssignment]
  split_ifs <;> rfl

/-- Local distributions of `ofAssignment`. -/
@[simp, scoped grind =] theorem ofAssignment_localDist [DecidableEq D] (I : WeightedGCSP V D k)
    {u : E} (hu : ‖u‖ = 1) (σ : V → D) (c : Fin I.constraints.length) (x : Fin k → D) :
    (ofAssignment I hu σ).localDist c x =
      if x = (fun r => σ ((I.constraints.get c).scope r)) then 1 else 0 := by
  classical
  simp only [ofAssignment]
  split_ifs <;> rfl

/-- The Basic SDP objective at an integral embedding equals `I.eval σ`. -/
@[simp, scoped grind =] theorem ofAssignment_obj (I : WeightedGCSP V D k) {u : E} (hu : ‖u‖ = 1)
    (σ : V → D) : (ofAssignment I hu σ).obj = I.eval σ := by
  classical
  rw [obj, WeightedGCSP.eval_eq_sum_fin]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ofAssignment_localDist, WeightedPayoffConstraint.eval, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

section ConvexComb

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  (S₁ : BasicSdpSolution I E₁) (S₂ : BasicSdpSolution I E₂)
  {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

/-- Convex combination of `S₁` (in `E₁`) and `S₂` (in `E₂`), realized in `WithLp 2 (E₁ × E₂)`
via `√(1 - t) • b₁ ⊕ √t • b₂` [Raghavendra2009Thesis, proof of Lemma 7.4.1]. -/
noncomputable def convexComb : BasicSdpSolution I (WithLp 2 (E₁ × E₂)) where
  unitVec := WithLp.toLp 2 (Real.sqrt (1 - t) • S₁.unitVec, Real.sqrt t • S₂.unitVec)
  vec i a := WithLp.toLp 2 (Real.sqrt (1 - t) • S₁.vec i a, Real.sqrt t • S₂.vec i a)
  localDist c x := (1 - t) * S₁.localDist c x + t * S₂.localDist c x
  unitVec_norm := by
    set u := WithLp.toLp 2 (Real.sqrt (1 - t) • S₁.unitVec, Real.sqrt t • S₂.unitVec)
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      simp only [u, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        S₁.inner_unitVec_self, S₂.inner_unitVec_self, mul_one,
        Real.mul_self_sqrt (sub_nonneg.mpr ht1), Real.mul_self_sqrt ht0]
      ring
    nlinarith [norm_nonneg u]
  vec_orth i a b hab := by
    simp only [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, S₁.vec_orth i a b hab, S₂.vec_orth i a b hab, mul_zero, add_zero]
  sum_vec_eq_unitVec i := WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [WithLp.ofLp_sum, Prod.fst_sum, ← Finset.smul_sum, S₁.sum_vec_eq_unitVec i])
    (by simp [WithLp.ofLp_sum, Prod.snd_sum, ← Finset.smul_sum, S₂.sum_vec_eq_unitVec i])
  localDist_nonneg c x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (S₁.localDist_nonneg c x))
    (mul_nonneg ht0 (S₂.localDist_nonneg c x))
  localDist_sum_eq_one c := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, S₁.localDist_sum_eq_one,
      S₂.localDist_sum_eq_one]
  inner_eq_localPairProb c r s a b := by
    rw [WithLp.prod_inner_apply, localPairProb_add_smul]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      S₁.inner_eq_localPairProb, S₂.inner_eq_localPairProb,
      ← mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr ht1), Real.mul_self_sqrt ht0]

/-- Anchor vector of `convexComb`. -/
@[simp, scoped grind =] theorem convexComb_unitVec :
    (S₁.convexComb S₂ ht0 ht1).unitVec =
      WithLp.toLp 2 (Real.sqrt (1 - t) • S₁.unitVec, Real.sqrt t • S₂.unitVec) := by rfl

/-- Variable-value vectors of `convexComb`. -/
@[simp, scoped grind =] theorem convexComb_vec (i : V) (a : D) :
    (S₁.convexComb S₂ ht0 ht1).vec i a =
      WithLp.toLp 2 (Real.sqrt (1 - t) • S₁.vec i a, Real.sqrt t • S₂.vec i a) := by rfl

/-- Local distributions of `convexComb`. -/
@[simp, scoped grind =] theorem convexComb_localDist (c : Fin I.constraints.length)
    (x : Fin k → D) : (S₁.convexComb S₂ ht0 ht1).localDist c x =
      (1 - t) * S₁.localDist c x + t * S₂.localDist c x := by rfl

/-- The objective of a convex combination is the convex combination of objectives. -/
@[simp, scoped grind =] theorem convexComb_obj :
    (S₁.convexComb S₂ ht0 ht1).obj = (1 - t) * S₁.obj + t * S₂.obj := by
  simp only [obj, convexComb_localDist, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring

end ConvexComb

end BasicSdpSolution

/-! ### Gram-matrix PSD form (`BasicSdpGramSolution`) and equivalence -/

/-- A feasible solution to Raghavendra's Basic SDP (`LC`) relaxation in real symmetric PSD
Gram-matrix form over `Option (V × D)` (`none ↦ b₀`, `some (i, a) ↦ b_{i, a}`). -/
@[ext] structure BasicSdpGramSolution {V D : Type*} [Fintype D] {k : ℕ}
    (I : WeightedGCSP V D k) where
  /-- Positive semidefinite moment matrix indexed by `Option (V × D)`. -/
  moment : Matrix (Option (V × D)) (Option (V × D)) ℝ
  /-- Local probability distribution `μ_c` over `Fin k → D` for each constraint `c`. -/
  localDist : Fin I.constraints.length → (Fin k → D) → ℝ
  /-- `moment` is real symmetric positive semidefinite. -/
  moment_posSemidef : moment.PosSemidef
  /-- Anchor normalization: `X_{0, 0} = 1`. -/
  moment_none_none : moment none none = 1
  /-- Anchor inner-product identity: `X_{(i, a), 0} = X_{(i, a), (i, a)}`. -/
  moment_some_none : ∀ i a, moment (some (i, a)) none = moment (some (i, a)) (some (i, a))
  /-- Orthogonality of distinct domain values for the same variable. -/
  moment_orth : ∀ i a b, a ≠ b → moment (some (i, a)) (some (i, b)) = 0
  /-- Marginal normalization: `∑ a, X_{(i, a), (i, a)} = 1`. -/
  sum_moment_diag : ∀ i, ∑ a : D, moment (some (i, a)) (some (i, a)) = 1
  /-- Nonnegativity of local distributions. -/
  localDist_nonneg : ∀ c x, 0 ≤ localDist c x
  /-- Normalization of local distributions. -/
  localDist_sum_eq_one : ∀ c, ∑ x : Fin k → D, localDist c x = 1
  /-- Pairwise moment consistency with local distributions. -/
  moment_eq_localPairProb : ∀ (c : Fin I.constraints.length) (r s : Fin k) (a b : D),
    moment (some ((I.constraints.get c).scope r, a)) (some ((I.constraints.get c).scope s, b)) =
      localPairProb (localDist c) r s a b

namespace BasicSdpGramSolution

variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}

/-- Objective value of a Gram-matrix Basic SDP solution. -/
noncomputable def obj (G : BasicSdpGramSolution I) : ℝ := ∑ c : Fin I.constraints.length,
  (I.constraints.get c).weight * ∑ x : Fin k → D, G.localDist c x * (I.constraints.get c).payoff x

/-- Definitional formula for `BasicSdpGramSolution.obj`. -/
theorem obj_def (G : BasicSdpGramSolution I) :
    G.obj = ∑ c : Fin I.constraints.length, (I.constraints.get c).weight *
      ∑ x : Fin k → D, G.localDist c x * (I.constraints.get c).payoff x := by rfl

/-- Every diagonal entry of `G.moment` lies in `[0, 1]`. -/
theorem moment_diag_mem_Icc (G : BasicSdpGramSolution I) (p : Option (V × D)) :
    G.moment p p ∈ Set.Icc 0 1 := ⟨G.moment_posSemidef.diag_nonneg, by
  rcases p with _ | ⟨i, a⟩
  · simp [G.moment_none_none]
  · rw [← G.sum_moment_diag i]
    exact Finset.single_le_sum (f := fun b => G.moment (some (i, b)) (some (i, b)))
      (fun b _ => G.moment_posSemidef.diag_nonneg) (Finset.mem_univ a)⟩

/-- Every entry of `G.moment` lies in `[-1, 1]` by PSD Cauchy-Schwarz. -/
theorem moment_apply_mem_Icc (G : BasicSdpGramSolution I) (p q : Option (V × D)) :
    G.moment p q ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcs := G.moment_posSemidef.norm_apply_le_sqrt_mul_sqrt p q
  rw [Real.norm_eq_abs, RCLike.re_to_real, RCLike.re_to_real] at hcs
  exact abs_le.mp <| hcs.trans (by
    nlinarith [Real.sqrt_nonneg (G.moment p p), Real.sqrt_nonneg (G.moment q q),
      Real.sqrt_le_one.mpr (G.moment_diag_mem_Icc p).2,
      Real.sqrt_le_one.mpr (G.moment_diag_mem_Icc q).2])

/-- Finite convex combination of Gram-matrix Basic SDP solutions. -/
private noncomputable def finsetAvg {α : Type*} (s : Finset α) (w : α → ℝ)
    (G : α → BasicSdpGramSolution I) (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) :
    BasicSdpGramSolution I where
  moment := ∑ a ∈ s, w a • (G a).moment
  localDist c x := ∑ a ∈ s, w a * (G a).localDist c x
  moment_posSemidef := Matrix.PosSemidef.mem_addSubmonoid.mp <| sum_mem fun a ha =>
    Matrix.PosSemidef.mem_addSubmonoid.mpr ((G a).moment_posSemidef.smul (hw a ha))
  moment_none_none := by simp [Matrix.sum_apply, (fun a => (G a).moment_none_none), hsum]
  moment_some_none i a := by simp [Matrix.sum_apply, fun t => (G t).moment_some_none]
  moment_orth i a b hab := by simp [Matrix.sum_apply, fun t => (G t).moment_orth i a b hab]
  sum_moment_diag i := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun t => (G t).sum_moment_diag i, mul_one, hsum]
  localDist_nonneg c x :=
    Finset.sum_nonneg fun t ht => mul_nonneg (hw t ht) ((G t).localDist_nonneg c x)
  localDist_sum_eq_one c := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun t => (G t).localDist_sum_eq_one c, mul_one, hsum]
  moment_eq_localPairProb c r u a b := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, localPairProb_finset_sum,
      fun t => (G t).moment_eq_localPairProb]

private theorem finsetAvg_obj {α : Type*} (s : Finset α) (w : α → ℝ)
    (G : α → BasicSdpGramSolution I) (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) :
    (finsetAvg s w G hw hsum).obj = ∑ a ∈ s, w a * (G a).obj := by
  simp only [obj, finsetAvg, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun x _ => by ring

section GramConvexComb

variable (G₁ G₂ : BasicSdpGramSolution I) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

/-- Binary convex combination of two Gram-matrix Basic SDP solutions. -/
noncomputable def convexComb : BasicSdpGramSolution I :=
  finsetAvg Finset.univ (fun b : Bool => if b then 1 - t else t)
    (fun b : Bool => if b then G₁ else G₂)
    (fun b _ => by cases b <;> [exact ht0; exact sub_nonneg.mpr ht1]) (by simp)

/-- Moment matrix of a binary convex combination of Gram solutions. -/
@[simp, scoped grind =] theorem convexComb_moment :
    (G₁.convexComb G₂ ht0 ht1).moment = (1 - t) • G₁.moment + t • G₂.moment := by
  simp [convexComb, finsetAvg]

/-- Local distributions of a binary convex combination of Gram solutions. -/
@[simp, scoped grind =] theorem convexComb_localDist (c : Fin I.constraints.length)
    (x : Fin k → D) : (G₁.convexComb G₂ ht0 ht1).localDist c x =
      (1 - t) * G₁.localDist c x + t * G₂.localDist c x := by simp [convexComb, finsetAvg]

/-- Objective of a binary convex combination of Gram solutions. -/
@[simp, scoped grind =] theorem convexComb_obj :
    (G₁.convexComb G₂ ht0 ht1).obj = (1 - t) * G₁.obj + t * G₂.obj := by
  simp [convexComb, finsetAvg_obj]

end GramConvexComb

end BasicSdpGramSolution

section VectorGramEquiv

variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extract the PSD Gram-matrix solution from any vector Basic SDP solution. -/
noncomputable def BasicSdpSolution.toGram (S : BasicSdpSolution I E) : BasicSdpGramSolution I where
  moment := Matrix.gram ℝ (fun p : Option (V × D) => p.elim S.unitVec (fun q => S.vec q.1 q.2))
  localDist := S.localDist
  moment_posSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) _
  moment_none_none := by simp only [Matrix.gram_apply, Option.elim_none, S.inner_unitVec_self]
  moment_some_none i a := by simp [Matrix.gram_apply]
  moment_orth i a b hab := by simp only [Matrix.gram_apply, Option.elim_some, S.vec_orth i a b hab]
  sum_moment_diag i := by simp [Matrix.gram_apply]
  localDist_nonneg := S.localDist_nonneg
  localDist_sum_eq_one := S.localDist_sum_eq_one
  moment_eq_localPairProb c r s a b := by
    simp only [Matrix.gram_apply, Option.elim_some, S.inner_eq_localPairProb]

/-- Entry formula for the moment matrix of `S.toGram`. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toGram_moment (S : BasicSdpSolution I E)
    (p q : Option (V × D)) :
    S.toGram.moment p q = ⟪p.elim S.unitVec (fun x => S.vec x.1 x.2),
      q.elim S.unitVec (fun y => S.vec y.1 y.2)⟫ := by rfl

/-- `toGram` preserves local distributions identically. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toGram_localDist (S : BasicSdpSolution I E) :
    S.toGram.localDist = S.localDist := by rfl

/-- `toGram` preserves the SDP objective identically. -/
@[simp, scoped grind =] theorem BasicSdpSolution.toGram_obj (S : BasicSdpSolution I E) :
    S.toGram.obj = S.obj := by rfl

/-- `toGram` commutes with `convexComb`. -/
theorem BasicSdpSolution.toGram_convexComb {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (S₁ : BasicSdpSolution I E₁) (S₂ : BasicSdpSolution I E₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (S₁.convexComb S₂ ht0 ht1).toGram = S₁.toGram.convexComb S₂.toGram ht0 ht1 := by
  ext p q
  · rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩ <;>
      simp only [toGram_moment, convexComb_unitVec, convexComb_vec,
        BasicSdpGramSolution.convexComb_moment, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Option.elim_none, Option.elim_some, WithLp.prod_inner_apply, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
        Real.mul_self_sqrt (sub_nonneg.mpr ht1), Real.mul_self_sqrt ht0]
  · simp

/-- Canonical Gram-matrix embedding of an integral assignment `σ : V → D`. -/
noncomputable def BasicSdpGramSolution.ofAssignment (I : WeightedGCSP V D k) (σ : V → D) :
    BasicSdpGramSolution I := (BasicSdpSolution.ofAssignment I (u := (1 : ℝ)) (by simp) σ).toGram

/-- Entry formula for the moment matrix of `BasicSdpGramSolution.ofAssignment`. -/
@[simp, scoped grind =] theorem BasicSdpGramSolution.ofAssignment_moment [DecidableEq D]
    (I : WeightedGCSP V D k) (σ : V → D) (p q : Option (V × D)) :
    (BasicSdpGramSolution.ofAssignment I σ).moment p q =
      p.elim (1 : ℝ) (fun x => if σ x.1 = x.2 then 1 else 0) *
        q.elim (1 : ℝ) (fun y => if σ y.1 = y.2 then 1 else 0) := by
  rw [ofAssignment, BasicSdpSolution.toGram_moment, BasicSdpSolution.ofAssignment_unitVec]
  rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩ <;>
    simp [BasicSdpSolution.ofAssignment_vec, mul_comm]

/-- Local distributions of `BasicSdpGramSolution.ofAssignment`. -/
@[simp, scoped grind =] theorem BasicSdpGramSolution.ofAssignment_localDist [DecidableEq D]
    (I : WeightedGCSP V D k) (σ : V → D) (c : Fin I.constraints.length) (x : Fin k → D) :
    (BasicSdpGramSolution.ofAssignment I σ).localDist c x =
      if x = (fun r => σ ((I.constraints.get c).scope r)) then 1 else 0 :=
  BasicSdpSolution.ofAssignment_localDist I (u := (1 : ℝ)) (by simp) σ c x

/-- The Gram-matrix embedding of an integral assignment has objective `I.eval σ`. -/
@[simp, scoped grind =] theorem BasicSdpGramSolution.ofAssignment_obj (I : WeightedGCSP V D k)
    (σ : V → D) : (BasicSdpGramSolution.ofAssignment I σ).obj = I.eval σ :=
  BasicSdpSolution.ofAssignment_obj I (u := (1 : ℝ)) (by simp) σ

private theorem BasicSdpGramSolution.exists_vectorSolution_equiv {m : Type*} [Fintype m]
    (e : Option (V × D) ≃ m) (G : BasicSdpGramSolution I) :
    ∃ S : BasicSdpSolution I (EuclideanSpace ℝ m), S.toGram = G := by
  obtain ⟨w, hw⟩ := G.moment_posSemidef.exists_gram_vectors e
  have hnorm0 : ‖w none‖ = 1 := by
    nlinarith [norm_nonneg (w none), real_inner_self_eq_norm_sq (w none),
      hw none none, G.moment_none_none]
  have hsum : ∀ i : V, ∑ a : D, w (some (i, a)) = w none := fun i => by
    have h1 : ∑ a : D, ⟪w (some (i, a)), ∑ b : D, w (some (i, b))⟫ = 1 := by
      simp_rw [inner_sum, hw]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
        fun b _ hba => G.moment_orth i a b hba.symm, G.sum_moment_diag i]
    have hsq : ‖(∑ a : D, w (some (i, a))) - w none‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner,
        sum_inner, hw none none, G.moment_none_none, h1,
        Finset.sum_congr rfl fun a _ => (hw _ _).trans (G.moment_some_none i a), G.sum_moment_diag]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine ⟨⟨w none, fun i a => w (some (i, a)), G.localDist, hnorm0,
    fun i a b hab => (hw _ _).trans (G.moment_orth i a b hab), hsum, G.localDist_nonneg,
    G.localDist_sum_eq_one, fun c r s a b => (hw _ _).trans (G.moment_eq_localPairProb c r s a b)⟩,
    ?_⟩
  ext p q
  · rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩ <;>
      simp only [BasicSdpSolution.toGram_moment, Option.elim_none, Option.elim_some, hw]
  · rfl

/-- Every Gram-matrix Basic SDP solution over finite `V` is realized by a vector solution in
`EuclideanSpace ℝ (Option (V × D))` with the exact same moment matrix and local distributions. -/
theorem BasicSdpGramSolution.exists_vectorSolution [Fintype V] (G : BasicSdpGramSolution I) :
    ∃ S : BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))), S.toGram = G :=
  G.exists_vectorSolution_equiv (Equiv.refl _)

/-- **Exact equivalence between vector and Gram-matrix Basic SDP solutions**. -/
theorem basicSdpVector_iff_gram [Fintype V] (I : WeightedGCSP V D k) (r : ℝ) :
    (∃ S : BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))), S.obj = r) ↔
      ∃ G : BasicSdpGramSolution I, G.obj = r :=
  ⟨fun ⟨S, hS⟩ => ⟨S.toGram, hS⟩, fun ⟨G, hG⟩ =>
    let ⟨S, hSG⟩ := G.exists_vectorSolution
    ⟨S, S.toGram_obj ▸ hSG ▸ hG⟩⟩

end VectorGramEquiv

/-! ### Optimal Basic SDP value, compactness, attainment, and integrality gap -/

namespace WeightedGCSP

variable {V D : Type*} [Fintype D] {k : ℕ}

/-- Optimal Basic SDP value `sdpValue` for `I`. -/
noncomputable def sdpValue (I : WeightedGCSP V D k) : ℝ :=
  sSup {r : ℝ | ∃ G : BasicSdpGramSolution I, G.obj = r}

/-- Definitional formula for `WeightedGCSP.sdpValue`. -/
theorem sdpValue_def (I : WeightedGCSP V D k) :
    I.sdpValue = sSup {r : ℝ | ∃ G : BasicSdpGramSolution I, G.obj = r} := by rfl

private abbrev GramSpace (I : WeightedGCSP V D k) :=
  Matrix (Option (V × D)) (Option (V × D)) ℝ × (Fin I.constraints.length → (Fin k → D) → ℝ)

private def gramFeasibleSet (I : WeightedGCSP V D k) : Set (GramSpace I) :=
  {p | p.1.PosSemidef ∧ p.1 none none = 1 ∧
    (∀ i a, p.1 (some (i, a)) none = p.1 (some (i, a)) (some (i, a))) ∧
    (∀ i a b, a ≠ b → p.1 (some (i, a)) (some (i, b)) = 0) ∧
    (∀ i, ∑ a : D, p.1 (some (i, a)) (some (i, a)) = 1) ∧
    (∀ c x, 0 ≤ p.2 c x) ∧ (∀ c, ∑ x : Fin k → D, p.2 c x = 1) ∧
    (∀ (c : Fin I.constraints.length) (r s : Fin k) (a b : D),
      p.1 (some ((I.constraints.get c).scope r, a)) (some ((I.constraints.get c).scope s, b)) =
        localPairProb (p.2 c) r s a b)}

private theorem isCompact_gramFeasibleSet [Finite V] (I : WeightedGCSP V D k) :
    IsCompact (gramFeasibleSet I) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hM (p q) : Continuous (fun x : GramSpace I => x.1 p q) := by fun_prop
  have hD (c y) : Continuous (fun x : GramSpace I => x.2 c y) := by fun_prop
  let box : Set (GramSpace I) := (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
  have hcompBox : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : gramFeasibleSet I ⊆ box := by
    rintro ⟨M, μ⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨fun p _ q _ => (⟨M, μ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :
        BasicSdpGramSolution I).moment_apply_mem_Icc p q,
      fun c _ x _ => ⟨h6 c x, h7 c ▸ Finset.single_le_sum (fun y _ => h6 c y) (Finset.mem_univ x)⟩⟩
  have hcl : IsClosed (gramFeasibleSet I) := by
    simp only [gramFeasibleSet, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter <|
      (isClosed_eq (hM none none) continuous_const).inter <|
      (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_eq (hM _ _) (hM _ _)).inter <|
      (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_iInter fun _ => isClosed_eq (hM _ _) continuous_const).inter <|
      (isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun a _ => hM _ _) continuous_const).inter <|
      (isClosed_iInter fun c => isClosed_iInter fun x =>
        isClosed_le continuous_const (hD c x)).inter <|
      (isClosed_iInter fun c =>
        isClosed_eq (continuous_finsetSum _ fun x _ => hD c x) continuous_const).inter <|
      isClosed_iInter fun c => isClosed_iInter fun r => isClosed_iInter fun s =>
        isClosed_iInter fun a => isClosed_iInter fun b => ?_
    simp only [localPairProb_def]
    refine isClosed_eq (hM _ _) (continuous_finsetSum _ fun x _ => by
      by_cases h : x r = a ∧ x s = b <;> simp [h, hD c x, continuous_const])
  exact hcompBox.of_isClosed_subset hcl hsub

private theorem exists_isMax_basicSdpGramSolution_finite [Finite V] [Nonempty D]
    (I : WeightedGCSP V D k) :
    ∃ G : BasicSdpGramSolution I, ∀ G' : BasicSdpGramSolution I, G'.obj ≤ G.obj := by
  have hcont : Continuous fun p : GramSpace I => ∑ c : Fin I.constraints.length,
      (I.constraints.get c).weight * ∑ x : Fin k → D, p.2 c x * (I.constraints.get c).payoff x := by
    fun_prop
  have hmem (G : BasicSdpGramSolution I) : (G.moment, G.localDist) ∈ gramFeasibleSet I :=
    ⟨G.moment_posSemidef, G.moment_none_none, G.moment_some_none, G.moment_orth, G.sum_moment_diag,
      G.localDist_nonneg, G.localDist_sum_eq_one, G.moment_eq_localPairProb⟩
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨⟨M, μ⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hmax⟩ :=
    (isCompact_gramFeasibleSet I).exists_isMaxOn
      ⟨_, hmem (BasicSdpGramSolution.ofAssignment I fun _ => d₀)⟩ hcont.continuousOn
  exact ⟨⟨M, μ, h1, h2, h3, h4, h5, h6, h7, h8⟩, fun G' => hmax (hmem G')⟩

private theorem exists_isMax_euclidean_basicSdpSolution [Nonempty D] (I : WeightedGCSP V D k) :
    ∃ (n : ℕ) (S : BasicSdpSolution I (EuclideanSpace ℝ (Fin n))),
      ∀ G' : BasicSdpGramSolution I, G'.obj ≤ S.obj := by
  classical
  let act : Finset V := Finset.univ.biUnion fun c : Fin I.constraints.length =>
    Finset.univ.image I.constraints[c.val].scope
  have hmem (c : Fin I.constraints.length) (r : Fin k) : I.constraints[c.val].scope r ∈ act :=
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let I' : WeightedGCSP act D k := ⟨List.ofFn fun c : Fin I.constraints.length =>
    ⟨fun r => ⟨I.constraints[c.val].scope r, hmem c r⟩,
      I.constraints[c.val].payoff, I.constraints[c.val].weight⟩⟩
  let e : Fin I'.constraints.length ≃ Fin I.constraints.length := finCongr (by simp [I'])
  have hget (c : Fin I'.constraints.length) : I'.constraints[c.val] =
      ⟨fun r => ⟨I.constraints[(e c).val].scope r, hmem (e c) r⟩,
        I.constraints[(e c).val].payoff, I.constraints[(e c).val].weight⟩ := by simp [I', e]
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨G₀, hG₀⟩ := exists_isMax_basicSdpGramSolution_finite I'
  obtain ⟨S₀, hS₀⟩ := G₀.exists_vectorSolution_equiv (Fintype.equivFin (Option (act × D)))
  let S : BasicSdpSolution I (EuclideanSpace ℝ (Fin (Fintype.card (Option (act × D))))) :=
    ⟨S₀.unitVec, fun i a => if hi : i ∈ act then S₀.vec ⟨i, hi⟩ a
      else if a = d₀ then S₀.unitVec else 0, fun c x => S₀.localDist (e.symm c) x, S₀.unitVec_norm,
      fun i a b hab => by split_ifs with hi <;> simp_all [S₀.vec_orth],
      fun i => by by_cases hi : i ∈ act <;> simp [hi, S₀.sum_vec_eq_unitVec],
      fun c x => S₀.localDist_nonneg _ x, fun c => S₀.localDist_sum_eq_one _,
      fun c r s a b => by
        simpa [hmem, hget, List.get_eq_getElem] using S₀.inner_eq_localPairProb (e.symm c) r s a b⟩
  refine ⟨_, S, fun G' => ?_⟩
  let f : Option (act × D) → Option (V × D) := Option.map fun p => (p.1.val, p.2)
  let G_act : BasicSdpGramSolution I' :=
    ⟨G'.moment.submatrix f f, fun c x => G'.localDist (e c) x, G'.moment_posSemidef.submatrix f,
      G'.moment_none_none, fun i a => G'.moment_some_none i.val a,
      fun i a b hab => G'.moment_orth i.val a b hab, fun i => G'.sum_moment_diag i.val,
      fun c x => G'.localDist_nonneg (e c) x, fun c => G'.localDist_sum_eq_one (e c),
      fun c r s a b => by
        simpa [f, hget, List.get_eq_getElem] using G'.moment_eq_localPairProb (e c) r s a b⟩
  have h1 : G'.obj = G_act.obj := (Equiv.sum_comp e _).symm.trans <|
    Finset.sum_congr rfl fun c _ => by simp [G_act, hget]
  have h2 : S.obj = G₀.obj := (Equiv.sum_comp e _).symm.trans <|
    hS₀ ▸ Finset.sum_congr rfl fun c _ => by simp [S, hget]
  linarith [hG₀ G_act]

/-- Optimal Gram-matrix Basic SDP attainment whenever `D` is nonempty (for arbitrary `V`). -/
theorem exists_isMax_basicSdpGramSolution [Nonempty D] (I : WeightedGCSP V D k) :
    ∃ G : BasicSdpGramSolution I, ∀ G' : BasicSdpGramSolution I, G'.obj ≤ G.obj :=
  let ⟨_, S, hS⟩ := I.exists_isMax_euclidean_basicSdpSolution
  ⟨S.toGram, hS⟩

/-- Some finite-dimensional Euclidean Basic SDP solution attains `I.sdpValue` (arbitrary `V`). -/
theorem exists_basicSdpSolution_fin_obj_eq_sdpValue [Nonempty D] (I : WeightedGCSP V D k) :
    ∃ (n : ℕ) (S : BasicSdpSolution I (EuclideanSpace ℝ (Fin n))), S.obj = I.sdpValue :=
  let ⟨n, S, hS⟩ := I.exists_isMax_euclidean_basicSdpSolution
  ⟨n, S, le_antisymm (le_csSup ⟨S.obj, fun _ ⟨G', hG'⟩ => hG' ▸ hS G'⟩ ⟨S.toGram, rfl⟩)
    (csSup_le ⟨S.obj, S.toGram, rfl⟩ fun _ ⟨G', hG'⟩ => hG' ▸ hS G')⟩

/-- Some Gram-matrix Basic SDP solution attains `I.sdpValue` (for arbitrary `V`). -/
theorem exists_basicSdpGramSolution_obj_eq_sdpValue [Nonempty D]
    (I : WeightedGCSP V D k) : ∃ G : BasicSdpGramSolution I, G.obj = I.sdpValue :=
  let ⟨_, S, hS⟩ := I.exists_basicSdpSolution_fin_obj_eq_sdpValue
  ⟨S.toGram, hS⟩

/-- Some vector Basic SDP solution in `EuclideanSpace ℝ (Option (V × D))` attains `I.sdpValue`. -/
theorem exists_basicSdpSolution_obj_eq_sdpValue [Fintype V] [Nonempty D] (I : WeightedGCSP V D k) :
    ∃ S : BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))), S.obj = I.sdpValue :=
  (basicSdpVector_iff_gram I I.sdpValue).mpr I.exists_basicSdpGramSolution_obj_eq_sdpValue

private theorem bddAbove_sdpObjSet (I : WeightedGCSP V D k) :
    BddAbove {r : ℝ | ∃ G : BasicSdpGramSolution I, G.obj = r} :=
  ⟨∑ c : Fin I.constraints.length, |(I.constraints.get c).weight| *
    ∑ x : Fin k → D, |(I.constraints.get c).payoff x|, by
    rintro _ ⟨G, rfl⟩
    refine Finset.sum_le_sum fun c _ => (le_abs_self _).trans <| (abs_mul ..).trans_le <|
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun x _ => ?_) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (G.localDist_nonneg c x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (G.localDist_sum_eq_one c ▸
      Finset.single_le_sum (fun y _ => G.localDist_nonneg c y) (Finset.mem_univ x))⟩

/-- Every Gram-matrix Basic SDP solution has objective at most `I.sdpValue`. -/
theorem _root_.Cslib.Algorithms.Optimization.SDP.BasicSdpGramSolution.obj_le_sdpValue
    {I : WeightedGCSP V D k} (G : BasicSdpGramSolution I) : G.obj ≤ I.sdpValue :=
  le_csSup I.bddAbove_sdpObjSet ⟨G, rfl⟩

/-- Every vector Basic SDP solution has `S.obj ≤ I.sdpValue`. -/
theorem _root_.Cslib.Algorithms.Optimization.SDP.BasicSdpSolution.obj_le_sdpValue
    {I : WeightedGCSP V D k} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : BasicSdpSolution I E) : S.obj ≤ I.sdpValue := S.toGram.obj_le_sdpValue

/-- Upper-bounding `sdpValue` from a uniform upper bound on all Gram solutions. -/
theorem sdpValue_le_of_forall [Nonempty D] {I : WeightedGCSP V D k} {B : ℝ}
    (hB : ∀ G : BasicSdpGramSolution I, G.obj ≤ B) : I.sdpValue ≤ B :=
  let ⟨d₀⟩ := ‹Nonempty D›
  csSup_le ⟨_, BasicSdpGramSolution.ofAssignment I (fun _ => d₀), rfl⟩ fun _ ⟨G, hG⟩ => hG ▸ hB G

/-- Upper-bounding `sdpValue` from a uniform upper bound on canonical vector solutions. -/
theorem sdpValue_le_of_forall_vector [Fintype V] [Nonempty D] {I : WeightedGCSP V D k} {B : ℝ}
    (hB : ∀ S : BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))), S.obj ≤ B) :
    I.sdpValue ≤ B :=
  let ⟨S, hS⟩ := I.exists_basicSdpSolution_obj_eq_sdpValue
  hS ▸ hB S

/-- Every integral assignment achieves at most `I.sdpValue`. -/
theorem eval_le_sdpValue (I : WeightedGCSP V D k) (σ : V → D) : I.eval σ ≤ I.sdpValue :=
  BasicSdpGramSolution.ofAssignment_obj I σ ▸
    (BasicSdpGramSolution.ofAssignment I σ).obj_le_sdpValue

/-- **Relaxation soundness**: the Basic SDP value upper-bounds the integral optimum. -/
theorem integralOpt_le_sdpValue (I : WeightedGCSP V D k) : I.integralOpt ≤ I.sdpValue := by
  rcases isEmpty_or_nonempty (V → D) with hEmpty | hNe
  · have hEmptyG : IsEmpty (BasicSdpGramSolution I) := ⟨fun G => by
      have ⟨i⟩ : Nonempty V := by_contra fun h => hEmpty.false fun v => absurd ⟨v⟩ h
      have : IsEmpty D := ⟨fun d => hEmpty.false fun _ => d⟩
      simpa using G.sum_moment_diag i⟩
    have hs : {r : ℝ | ∃ G : BasicSdpGramSolution I, G.obj = r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨G, _⟩ => hEmptyG.false G
    rw [integralOpt, sdpValue, Set.range_eq_empty, hs]
  · obtain ⟨σ⟩ := hNe
    exact csSup_le ⟨I.eval σ, σ, rfl⟩ fun _ ⟨τ, hτ⟩ => hτ ▸ I.eval_le_sdpValue τ

/-- An empty GCSP instance has `sdpValue = 0`. -/
@[simp, scoped grind =] theorem sdpValue_nil : (⟨[]⟩ : WeightedGCSP V D k).sdpValue = 0 := by
  have hsub : {r : ℝ | ∃ G : BasicSdpGramSolution (⟨[]⟩ : WeightedGCSP V D k), G.obj = r} ⊆ {0} :=
    fun _ ⟨_, h⟩ => h ▸ by simp [BasicSdpGramSolution.obj]
  rcases Set.subset_singleton_iff_eq.mp hsub with h | h <;> simp [sdpValue, h]

/-- Upper bound on `sdpValue` from nonnegative weights and bounded payoffs. -/
theorem sdpValue_le_totalWeight_mul [Nonempty D] {I : WeightedGCSP V D k} {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : I.sdpValue ≤ I.totalWeight * U :=
  I.sdpValue_le_of_forall fun G =>
    weighted_localDist_sum_le hw hb G.localDist_nonneg G.localDist_sum_eq_one

/-- Lower bound on `sdpValue` from nonnegative weights and bounded payoffs. -/
theorem totalWeight_mul_le_sdpValue [Nonempty D] {I : WeightedGCSP V D k} {L U : ℝ}
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) : I.totalWeight * L ≤ I.sdpValue :=
  let ⟨d₀⟩ := ‹Nonempty D›
  (I.totalWeight_mul_le_eval hw hb (fun _ => d₀)).trans (I.eval_le_sdpValue _)

/-- Integrality gap `integralOpt / sdpValue` of `I` (use `HasRoundingRatio` when `sdpValue = 0`). -/
noncomputable def integralityGap (I : WeightedGCSP V D k) : ℝ := I.integralOpt / I.sdpValue

/-- Definitional formula for `WeightedGCSP.integralityGap`. -/
theorem integralityGap_def (I : WeightedGCSP V D k) :
    I.integralityGap = I.integralOpt / I.sdpValue := by rfl

/-- Division-free rounding-ratio guarantee: `α * I.sdpValue ≤ I.integralOpt`. -/
def HasRoundingRatio (I : WeightedGCSP V D k) (α : ℝ) : Prop := α * I.sdpValue ≤ I.integralOpt

/-- Unfolding characterization of `HasRoundingRatio`. -/
theorem hasRoundingRatio_iff (I : WeightedGCSP V D k) (α : ℝ) :
    I.HasRoundingRatio α ↔ α * I.sdpValue ≤ I.integralOpt := Iff.rfl

/-- For positive-SDP-value instances, `HasRoundingRatio α` is equivalent to `α ≤ integralityGap`. -/
theorem hasRoundingRatio_iff_le_integralityGap {I : WeightedGCSP V D k}
    (hpos : 0 < I.sdpValue) (α : ℝ) : I.HasRoundingRatio α ↔ α ≤ I.integralityGap :=
  (le_div_iff₀ hpos).symm

/-- For positive-SDP-value instances, `integralityGap ≤ 1`. -/
theorem integralityGap_le_one {I : WeightedGCSP V D k} (hpos : 0 < I.sdpValue) :
    I.integralityGap ≤ 1 := (div_le_one hpos).mpr I.integralOpt_le_sdpValue

/-- For instances with nonnegative integral optimum, `0 ≤ integralityGap`. -/
theorem integralityGap_nonneg {I : WeightedGCSP V D k} (hopt : 0 ≤ I.integralOpt) :
    0 ≤ I.integralityGap := div_nonneg hopt (hopt.trans I.integralOpt_le_sdpValue)

end WeightedGCSP

/-! ### Uniform SDP solution and `α`-smoothing (Raghavendra Thesis Lemma 7.4.1) -/

namespace BasicSdpSolution

section SmoothDef

variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Basic SDP solution `S` is `α`-smooth if every scope-consistent local tuple receives local
probability at least `α` [Raghavendra2009Thesis, Definition 7.2.4]. -/
def IsAlphaSmooth (S : BasicSdpSolution I E) (α : ℝ) : Prop :=
  ∀ (c : Fin I.constraints.length) (x : Fin k → D),
    IsScopeConsistent (I.constraints.get c).scope x → α ≤ S.localDist c x

/-- Unfolding characterization of `IsAlphaSmooth`. -/
theorem isAlphaSmooth_iff (S : BasicSdpSolution I E) (α : ℝ) :
    S.IsAlphaSmooth α ↔ ∀ (c : Fin I.constraints.length) (x : Fin k → D),
      IsScopeConsistent (I.constraints.get c).scope x → α ≤ S.localDist c x := Iff.rfl

/-- For injective scopes, `IsAlphaSmooth α` simplifies to `∀ c x, α ≤ S.localDist c x`. -/
theorem isAlphaSmooth_iff_of_injective (S : BasicSdpSolution I E) (α : ℝ)
    (hinj : ∀ c ∈ I.constraints, Function.Injective c.scope) :
    S.IsAlphaSmooth α ↔ ∀ (c : Fin I.constraints.length) (x : Fin k → D), α ≤ S.localDist c x :=
  ⟨fun h c x => h c x (isScopeConsistent_of_injective (hinj _ (List.get_mem _ _)) x),
    fun h c x _ => h c x⟩

end SmoothDef

section UniformSmooth

variable {V D : Type*} [Fintype V] [Fintype D] [Nonempty D] {k : ℕ}

private noncomputable def uniformGram (I : WeightedGCSP V D k) : BasicSdpGramSolution I :=
  open Classical in
  BasicSdpGramSolution.finsetAvg Finset.univ
    (fun _ : V → D => (1 : ℝ) / (Fintype.card (V → D) : ℝ))
    (BasicSdpGramSolution.ofAssignment I) (fun _ _ => by positivity) (by simp)

/-- Uniform Basic SDP solution in `EuclideanSpace ℝ (Option (V × D))`, realizing the uniform
distribution over all global assignments [Raghavendra2009Thesis, proof of Lemma 7.4.1]. -/
noncomputable def uniform (I : WeightedGCSP V D k) :
    BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))) :=
  (uniformGram I).exists_vectorSolution.choose

private theorem uniform_toGram (I : WeightedGCSP V D k) : (uniform I).toGram = uniformGram I :=
  (uniformGram I).exists_vectorSolution.choose_spec

/-- Moment matrix of `uniform I`: average of integral-assignment moment matrices over `V → D`. -/
theorem uniform_toGram_moment [DecidableEq V] (I : WeightedGCSP V D k) (p q : Option (V × D)) :
    (uniform I).toGram.moment p q =
      (∑ σ : V → D, (BasicSdpGramSolution.ofAssignment I σ).moment p q) /
        (Fintype.card (V → D) : ℝ) := by
  simp only [uniform_toGram, uniformGram, BasicSdpGramSolution.finsetAvg, Matrix.sum_apply,
    Finset.sum_div]
  exact Finset.sum_congr (Finset.ext fun σ => by simp) fun σ _ => by simp [div_eq_mul_inv, mul_comm]

/-- Local distribution of `uniform I`: probability that a uniformly random assignment `σ : V → D`
restricts to `x` on constraint `c`'s scope. -/
theorem uniform_localDist [DecidableEq V] [DecidableEq D] (I : WeightedGCSP V D k)
    (c : Fin I.constraints.length) (x : Fin k → D) :
    (uniform I).localDist c x = ((Finset.univ.filter fun σ : V → D =>
      (fun r => σ ((I.constraints.get c).scope r)) = x).card : ℝ) / (Fintype.card (V → D) : ℝ) := by
  rw [← BasicSdpSolution.toGram_localDist, uniform_toGram, uniformGram]
  simp_rw [BasicSdpGramSolution.finsetAvg, BasicSdpGramSolution.ofAssignment_localDist, mul_ite,
    mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one_div, Fintype.card_fun]
  congr 2
  exact congrArg Finset.card (Finset.ext fun σ => by simp [eq_comm])

/-- Objective of `uniform I`: average of `I.eval σ` over all global assignments `σ : V → D`. -/
theorem uniform_obj [DecidableEq V] (I : WeightedGCSP V D k) :
    (uniform I).obj = (∑ σ : V → D, I.eval σ) / (Fintype.card (V → D) : ℝ) := by
  rw [← BasicSdpSolution.toGram_obj, uniform_toGram, uniformGram,
    BasicSdpGramSolution.finsetAvg_obj, Finset.sum_div]
  exact Finset.sum_congr (Finset.ext fun σ => by simp) fun σ _ => by simp [div_eq_mul_inv, mul_comm]

/-- The uniform Basic SDP solution is `(1 / |D|^k)`-smooth. -/
theorem uniform_isAlphaSmooth (I : WeightedGCSP V D k) :
    (uniform I).IsAlphaSmooth (1 / (Fintype.card D : ℝ) ^ k) := by
  classical
  intro c x hx
  let scope := (I.constraints.get c).scope
  let S := Finset.univ.image scope
  let e : {σ : V → D // (fun r => σ (scope r)) = x} ≃ ({v : V // v ∉ S} → D) :=
    { toFun := fun σ v => σ.val v.val
      invFun := fun g =>
        ⟨fun v => if hv : v ∈ S then x (Finset.mem_image.mp hv).choose else g ⟨v, hv⟩,
          funext fun r => by
            have hr : scope r ∈ S := Finset.mem_image_of_mem scope (Finset.mem_univ r)
            simpa only [hr, ↓reduceDIte] using hx _ r (Finset.mem_image.mp hr).choose_spec.2⟩
      left_inv := fun σ => Subtype.ext <| funext fun v => by
        by_cases hv : v ∈ S
        · simpa only [hv, ↓reduceDIte] using (congrFun σ.property _).symm.trans
            (congrArg σ.val (Finset.mem_image.mp hv).choose_spec.2)
        · simp [hv]
      right_inv := fun g => funext fun v => by simp [v.property] }
  have hcount : (Finset.univ.filter fun σ : V → D => (fun r => σ (scope r)) = x).card =
      Fintype.card D ^ (Fintype.card V - S.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hval : (uniform I).localDist c x = 1 / (Fintype.card D : ℝ) ^ S.card := by
    rw [uniform_localDist, hcount, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow,
      show (Fintype.card D : ℝ) ^ Fintype.card V =
        (Fintype.card D : ℝ) ^ (Fintype.card V - S.card) * (Fintype.card D : ℝ) ^ S.card by
        rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)]]
    field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  exact hval ▸ one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := D))
      (Finset.card_image_le.trans (by simp)))

variable {I : WeightedGCSP V D k} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section MixUniform

variable (S : BasicSdpSolution I E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)

/-- Mix a Basic SDP solution `S` with the uniform solution using weight `t ∈ [0, 1]`. -/
noncomputable def mixUniform :
    BasicSdpSolution I (WithLp 2 (E × EuclideanSpace ℝ (Option (V × D)))) :=
  S.convexComb (uniform I) ht0 ht1

/-- Definitional formula for `BasicSdpSolution.mixUniform`. -/
theorem mixUniform_def : S.mixUniform ht0 ht1 = S.convexComb (uniform I) ht0 ht1 := by rfl

/-- Local distributions of `mixUniform`. -/
@[simp, scoped grind =] theorem mixUniform_localDist (c : Fin I.constraints.length)
    (x : Fin k → D) : (S.mixUniform ht0 ht1).localDist c x =
      (1 - t) * S.localDist c x + t * (uniform I).localDist c x := by rfl

/-- Exact objective of `mixUniform`. -/
@[simp, scoped grind =] theorem mixUniform_obj :
    (S.mixUniform ht0 ht1).obj = (1 - t) * S.obj + t * (uniform I).obj :=
  S.convexComb_obj (uniform I) ht0 ht1

/-- Mixing weight `t` with the uniform solution yields `(t / |D|^k)`-smoothness. -/
theorem mixUniform_isAlphaSmooth :
    (S.mixUniform ht0 ht1).IsAlphaSmooth (t / (Fintype.card D : ℝ) ^ k) := fun c x hx => by
  rw [mixUniform_localDist]
  linarith [mul_nonneg (sub_nonneg.mpr ht1) (S.localDist_nonneg c x),
    mul_le_mul_of_nonneg_left (uniform_isAlphaSmooth I c x hx) ht0,
    show t * (1 / (Fintype.card D : ℝ) ^ k) = t / (Fintype.card D : ℝ) ^ k by ring]

/-- Objective perturbation bound for `mixUniform`. -/
theorem abs_mixUniform_obj_sub_le {L U : ℝ} (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) :
    |(S.mixUniform ht0 ht1).obj - S.obj| ≤ t * (U - L) * I.totalWeight := by
  rw [mixUniform_obj, show (1 - t) * S.obj + t * (uniform I).obj - S.obj =
      t * ((uniform I).obj - S.obj) by ring, abs_mul, abs_of_nonneg ht0]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [S.obj_le_totalWeight_mul hw hb, (uniform I).totalWeight_mul_le_obj hw hb],
     by linarith [S.totalWeight_mul_le_obj hw hb, (uniform I).obj_le_totalWeight_mul hw hb]⟩) ht0

end MixUniform

section Smooth

variable (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * (Fintype.card D : ℝ) ^ k ≤ 1)

/-- **`α`-smoothing transformation** [Raghavendra2009Thesis, Lemma 7.4.1, pp. 125--126]:
mixing `S` with the uniform solution at weight `α * |D|^k` produces an `α`-smooth solution. -/
noncomputable def smooth :
    BasicSdpSolution I (WithLp 2 (E × EuclideanSpace ℝ (Option (V × D)))) :=
  S.mixUniform (mul_nonneg hα0 (by positivity)) hα1

/-- Definitional formula for `BasicSdpSolution.smooth`. -/
theorem smooth_def : S.smooth hα0 hα1 = S.mixUniform (mul_nonneg hα0 (by positivity)) hα1 := by rfl

/-- Local distributions of `BasicSdpSolution.smooth`. -/
@[simp, scoped grind =] theorem smooth_localDist (c : Fin I.constraints.length) (x : Fin k → D) :
    (S.smooth hα0 hα1).localDist c x = (1 - α * (Fintype.card D : ℝ) ^ k) * S.localDist c x +
      α * (Fintype.card D : ℝ) ^ k * (uniform I).localDist c x := by rfl

/-- Exact objective of `BasicSdpSolution.smooth`. -/
@[simp, scoped grind =] theorem smooth_obj :
    (S.smooth hα0 hα1).obj = (1 - α * (Fintype.card D : ℝ) ^ k) * S.obj +
      α * (Fintype.card D : ℝ) ^ k * (uniform I).obj :=
  S.mixUniform_obj (mul_nonneg hα0 (by positivity)) hα1

/-- `S.smooth` is `α`-smooth [Raghavendra2009Thesis, Lemma 7.4.1]. -/
theorem smooth_isAlphaSmooth : (S.smooth hα0 hα1).IsAlphaSmooth α := by
  have h := S.mixUniform_isAlphaSmooth (mul_nonneg hα0 (by positivity)) hα1
  rwa [mul_div_cancel_right₀ α (by positivity)] at h

/-- Objective perturbation bound for `α`-smoothing [Raghavendra2009Thesis, Lemma 7.4.1]. -/
theorem abs_smooth_obj_sub_le {L U : ℝ} (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) :
    |(S.smooth hα0 hα1).obj - S.obj| ≤ α * (Fintype.card D : ℝ) ^ k * (U - L) * I.totalWeight :=
  S.abs_mixUniform_obj_sub_le (mul_nonneg hα0 (by positivity)) hα1 hw hb

end Smooth

end UniformSmooth

end BasicSdpSolution

/-! ### Concrete 3-cycle strict integrality-gap witness (`2 / 3 < 3 / 4`) -/

/-- Normalized unweighted 3-cycle Max-Cut instance on `Fin 3` (each edge has weight `1 / 3`). -/
@[expose] noncomputable def threeCycleMaxCut : WeightedGCSP (Fin 3) Bool 2 :=
  ⟨[ ⟨![0, 1], fun x => if x 0 ≠ x 1 then 1 else 0, 1 / 3⟩,
     ⟨![1, 2], fun x => if x 0 ≠ x 1 then 1 else 0, 1 / 3⟩,
     ⟨![2, 0], fun x => if x 0 ≠ x 1 then 1 else 0, 1 / 3⟩ ]⟩

/-- The integral optimum of the normalized 3-cycle Max-Cut instance is `2 / 3`. -/
theorem threeCycleMaxCut_integralOpt : threeCycleMaxCut.integralOpt = 2 / 3 := by
  have heval (σ : Fin 3 → Bool) : threeCycleMaxCut.eval σ =
      1 / 3 * (if σ 0 ≠ σ 1 then (1 : ℝ) else 0) + 1 / 3 * (if σ 1 ≠ σ 2 then 1 else 0) +
        1 / 3 * (if σ 2 ≠ σ 0 then 1 else 0) := by
    simp [WeightedGCSP.eval, threeCycleMaxCut, WeightedPayoffConstraint.eval, add_assoc]
  refine le_antisymm (WeightedGCSP.integralOpt_le_of_forall fun σ => by
    rw [heval]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> norm_num) ?_
  exact (by norm_num [heval] : threeCycleMaxCut.eval ![true, true, false] = 2 / 3) ▸
    threeCycleMaxCut.eval_le_integralOpt ![true, true, false]

private theorem threeCycleMaxCut_sdpValue_le : threeCycleMaxCut.sdpValue ≤ 3 / 4 := by
  refine WeightedGCSP.sdpValue_le_of_forall_vector fun S => ?_
  let v (i : Fin 3) := S.vec i true - S.vec i false
  have hv (i : Fin 3) : ⟪v i, v i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, S.vec_orth i true false (by decide)]
    linarith [Fintype.sum_bool (fun a => ‖S.vec i a‖ ^ 2) ▸ S.sum_norm_sq_vec i]
  have hedge (c : Fin threeCycleMaxCut.constraints.length) :
      ∑ x : Fin 2 → Bool, S.localDist c x * (threeCycleMaxCut.constraints.get c).payoff x =
        (1 - ⟪v ((threeCycleMaxCut.constraints.get c).scope 0),
          v ((threeCycleMaxCut.constraints.get c).scope 1)⟫) / 2 := by
    have hvv : ⟪v ((threeCycleMaxCut.constraints.get c).scope 0),
        v ((threeCycleMaxCut.constraints.get c).scope 1)⟫ =
        S.localDist c ![true, true] - S.localDist c ![true, false] -
          S.localDist c ![false, true] + S.localDist c ![false, false] := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        S.inner_eq_localPairProb c 0 1 true true, S.inner_eq_localPairProb c 0 1 true false,
        S.inner_eq_localPairProb c 0 1 false true, S.inner_eq_localPairProb c 0 1 false false]
      simp only [localPairProb_def, Cslib.ForMathlib.Fintype.sum_finTwoArrow, Fintype.sum_bool,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.true_eq_false,
        Bool.false_eq_true, and_self, and_false, false_and, ↓reduceIte]
      ring
    have h1 := S.localDist_sum_eq_one c
    simp only [Cslib.ForMathlib.Fintype.sum_finTwoArrow, Fintype.sum_bool] at h1 ⊢
    fin_cases c <;> simp only [threeCycleMaxCut, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, mul_one, mul_zero] at hvv h1 ⊢ <;> linarith
  have hobj : S.obj = (3 - (⟪v 0, v 1⟫ + ⟪v 1, v 2⟫ + ⟪v 2, v 0⟫)) / 6 := by
    rw [BasicSdpSolution.obj]
    simp_rw [hedge]
    change ∑ c : Fin 3, (threeCycleMaxCut.constraints.get c).weight * _ = _
    rw [Fin.sum_univ_three]
    change (1 / 3 : ℝ) * ((1 - ⟪v 0, v 1⟫) / 2) + (1 / 3 : ℝ) * ((1 - ⟪v 1, v 2⟫) / 2) +
      (1 / 3 : ℝ) * ((1 - ⟪v 2, v 0⟫) / 2) = _
    ring
  have hsum_sq : 0 ≤ ⟪v 0 + v 1 + v 2, v 0 + v 1 + v 2⟫ := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, hv, real_inner_comm (v 0) (v 1),
    real_inner_comm (v 1) (v 2), real_inner_comm (v 2) (v 0)] at hsum_sq
  linarith

private noncomputable def threeCycleAnchor : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

private noncomputable def threeCycleVec : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0],
    WithLp.toLp 2 ![-1 / 2, -(Real.sqrt 3 / 2), 0]]

private theorem threeCycleAnchor_inner : ⟪threeCycleAnchor, threeCycleAnchor⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [threeCycleAnchor]

private theorem threeCycleVec_inner (i j : Fin 3) :
    ⟪threeCycleVec i, threeCycleVec j⟫ = if i = j then 1 else -1 / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, threeCycleVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply,
      conj_trivial, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private theorem threeCycleVec_orth (i : Fin 3) : ⟪threeCycleAnchor, threeCycleVec i⟫ = 0 := by
  fin_cases i <;> simp [threeCycleAnchor, threeCycleVec, PiLp.inner_apply, Fin.sum_univ_three]

private theorem threeCycle_inner_formula (i j : Fin 3) (a b : Bool) :
    ⟪(1 / 2 : ℝ) • (threeCycleAnchor + if a then threeCycleVec i else -threeCycleVec i),
      (1 / 2 : ℝ) • (threeCycleAnchor + if b then threeCycleVec j else -threeCycleVec j)⟫ =
      (1 + (if a = b then (1 : ℝ) else -1) * ⟪threeCycleVec i, threeCycleVec j⟫) / 4 := by
  cases a <;> cases b <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, real_inner_comm threeCycleAnchor (threeCycleVec _),
      threeCycleAnchor_inner, threeCycleVec_orth] <;> ring

/-- Optimal Basic SDP witness for `threeCycleMaxCut` realizing the equilateral-triangle embedding
in `ℝ³` with objective `3 / 4`. -/
noncomputable def threeCycleMaxCutWitness :
    BasicSdpSolution threeCycleMaxCut (EuclideanSpace ℝ (Fin 3)) where
  unitVec := threeCycleAnchor
  vec i a := (1 / 2 : ℝ) • (threeCycleAnchor + if a then threeCycleVec i else -threeCycleVec i)
  localDist _ x := if x 0 ≠ x 1 then 3 / 8 else 1 / 8
  unitVec_norm := by nlinarith [norm_nonneg threeCycleAnchor,
    real_inner_self_eq_norm_sq threeCycleAnchor, threeCycleAnchor_inner]
  vec_orth i _ _ hab := by
    simp only [threeCycle_inner_formula, threeCycleVec_inner, ↓reduceIte, hab, mul_one,
      add_neg_cancel, zero_div]
  sum_vec_eq_unitVec i := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← smul_add, add_add_add_comm,
      add_neg_cancel, add_zero, ← two_smul ℝ, smul_smul]
    norm_num
  localDist_nonneg _ x := by split_ifs <;> norm_num
  localDist_sum_eq_one _ := by
    norm_num [Cslib.ForMathlib.Fintype.sum_finTwoArrow, Fintype.sum_bool]
  inner_eq_localPairProb c r s a b := by
    have hscope_ne : (threeCycleMaxCut.constraints[c.val]).scope 0 ≠
        (threeCycleMaxCut.constraints[c.val]).scope 1 := by fin_cases c <;> decide
    rw [threeCycle_inner_formula, threeCycleVec_inner, localPairProb_def,
      Cslib.ForMathlib.Fintype.sum_finTwoArrow]
    simp only [Fintype.sum_bool]
    fin_cases r <;> fin_cases s <;> cases a <;> cases b <;>
      simp [hscope_ne, hscope_ne.symm] <;> norm_num

/-- The 3-cycle witness achieves Basic SDP objective `3 / 4`. -/
@[simp, scoped grind =] theorem threeCycleMaxCutWitness_obj :
    threeCycleMaxCutWitness.obj = 3 / 4 := by
  rw [BasicSdpSolution.obj]
  change ∑ c : Fin 3, _ = 3 / 4
  simp [Fin.sum_univ_three, threeCycleMaxCutWitness, Cslib.ForMathlib.Fintype.sum_finTwoArrow,
    threeCycleMaxCut]
  norm_num

/-- The Basic SDP value of the normalized 3-cycle Max-Cut instance is `3 / 4`. -/
theorem threeCycleMaxCut_sdpValue : threeCycleMaxCut.sdpValue = 3 / 4 :=
  le_antisymm threeCycleMaxCut_sdpValue_le
    (threeCycleMaxCutWitness_obj ▸ threeCycleMaxCutWitness.obj_le_sdpValue)

/-- Strict integrality gap of the Basic SDP on the 3-cycle: `2 / 3 < 3 / 4`. -/
theorem threeCycleMaxCut_integralOpt_lt_sdpValue :
    threeCycleMaxCut.integralOpt < threeCycleMaxCut.sdpValue := by
  norm_num [threeCycleMaxCut_integralOpt, threeCycleMaxCut_sdpValue]

/-- Exact integrality gap of the Basic SDP on the 3-cycle: `(2 / 3) / (3 / 4) = 8 / 9`. -/
theorem threeCycleMaxCut_integralityGap : threeCycleMaxCut.integralityGap = 8 / 9 := by
  norm_num [WeightedGCSP.integralityGap, threeCycleMaxCut_integralOpt, threeCycleMaxCut_sdpValue]

private example : (⟨[]⟩ : WeightedGCSP (Fin 0) Bool 2).integralOpt = 0 ∧
    (⟨[]⟩ : WeightedGCSP (Fin 0) Bool 2).sdpValue = 0 :=
  ⟨WeightedGCSP.integralOpt_nil, WeightedGCSP.sdpValue_nil⟩

private example (S : BasicSdpSolution
    (⟨[⟨![0, 0], fun x => if x 0 ≠ x 1 then 1 else 0, 1⟩]⟩ : WeightedGCSP (Fin 1) Bool 2) ℝ) :
    S.localDist ⟨0, by decide⟩ ![true, false] = 0 :=
  S.localDist_eq_zero_of_not_isScopeConsistent ⟨0, by decide⟩ fun h => Bool.noConfusion (h 0 1 rfl)

end Cslib.Algorithms.Optimization.SDP
