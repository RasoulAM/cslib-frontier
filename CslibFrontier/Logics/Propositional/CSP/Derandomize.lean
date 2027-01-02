/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PessimisticEstimator
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Propositional.CSP.MaxCSP
public import CslibFrontier.Logics.Propositional.CSP.RandomizedAssignment
public import CslibFrontier.Logics.Propositional.CSP.UnsatVal
public import CslibFrontier.Probability.Product
import CslibFrontier.Algorithms.Lean.PessimisticEstimator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal CSP value, randomized assignments, and derandomization

This module develops the optimum value of a constraint satisfaction problem (`CSP.optVal`) and
the basic theory of randomized CSP assignments (over both arbitrary finite domains `D` via
per-variable probability distributions `μ : V → PMF D` and Boolean means `g : V → ℝ`) and their
deterministic derandomization by the method of conditional expectations [O'Donnell, Definition 7.26
and Exercises 7.20–7.21][ODonnell2014].

## Main definitions

* `Cslib.Logic.PL.CSP.optVal`: the optimum satisfaction fraction `Opt(𝒫) = max_{σ} Val_𝒫(σ)` of a
  CSP instance, defined as `1 - F.unsatVal sem` (`0` when no assignment `V → D` exists)
  [O'Donnell, Definition 7.26][ODonnell2014].
* `Cslib.Logic.PL.Constraint.satProbPMF`, `Cslib.Logic.PL.CSP.expectedSatFractionPMF`,
  `Cslib.Logic.PL.meanPMF`: satisfaction probability and expected satisfaction fraction under a
  general finite-domain randomized assignment `μ : V → PMF D`, together with the Boolean sign-mean
  distribution `meanPMF` bridging `satProbPMF` / `expectedSatFractionPMF` with `satProb` /
  `expectedSatFraction` [O'Donnell, Exercise 7.20][ODonnell2014].
* `Cslib.Logic.PL.CSP.minEmptyFourierCoeff`: the minimum empty Fourier coefficient
  `ν = min_{R} ψ̂_R(∅)` of a finite Boolean constraint language
  [O'Donnell, Exercise 7.20(d)][ODonnell2014].
* `Cslib.Logic.PL.Constraint.satProbQ`, `Cslib.Logic.PL.CSP.expectedUnsatQ`: exact executable
  rational constraint satisfaction probability and expected number of violated constraints for a
  rational randomized assignment `g : V → ℚ`.
* `Cslib.Logic.PL.CSP.partialMean`, `Cslib.Logic.PL.CSP.derandomizeState`,
  `Cslib.Logic.PL.CSP.derandomize`, `Cslib.Logic.PL.CSP.derandomizePMF`: deterministic method of
  conditional expectations via `Cslib.PessimisticEstimator.greedy` (over `Bool`, in executable
  rational form) and `Cslib.Algorithms.Lean.PessimisticEstimator.ProductDerandomizer` (over any
  finite domain `D`) [O'Donnell, Exercise 7.21][ODonnell2014].

## Main results

* `Cslib.Logic.PL.CSP.satFraction_le_optVal`, `Cslib.Logic.PL.CSP.exists_satFraction_eq_optVal`,
  `Cslib.Logic.PL.CSP.optVal_eq_iSup`, `Cslib.Logic.PL.CSP.optVal_eq_one_iff`,
  `Cslib.Logic.PL.MaxCSPInstance.optVal_constraints`: optimum-value characterization of
  Definition 7.26 and bridge to `MaxCSPInstance.optimum`.
* `Cslib.Logic.PL.Constraint.satProbPMF_meanPMF`,
  `Cslib.Logic.PL.CSP.expectedSatFractionPMF_meanPMF`,
  `Cslib.Logic.PL.CSP.sum_pi_mul_satFraction`,
  `Cslib.Logic.PL.CSP.expectedSatFractionPMF_le_optVal`,
  `Cslib.Logic.PL.CSP.sum_meanWeight_mul_satFraction`,
  `Cslib.Logic.PL.CSP.expectedSatFraction_le_optVal`: Boolean-to-PMF equivalence and independent
  sampling from a randomized assignment (over an arbitrary finite domain `D` or Boolean means `g`),
  giving `Val_𝒫(𝐅) ≤ Opt(𝒫)` on instances with distinct-variable scopes
  [O'Donnell, Exercise 7.20(a)][ODonnell2014].
* `Cslib.Logic.PL.Constraint.satProb_zero`, `Cslib.Logic.PL.CSP.le_expectedSatFraction_zero`,
  `Cslib.Logic.PL.CSP.minEmptyFourierCoeff_def`, `Cslib.Logic.PL.CSP.le_minEmptyFourierCoeff_iff`,
  `Cslib.Logic.PL.CSP.minEmptyFourierCoeff_le_expectedSatFraction_zero`,
  `Cslib.Logic.PL.CSP.minEmptyFourierCoeff_le_optVal`: uniform random assignment achieves
  `ν = min_{ψ ∈ Ψ} ψ̂(∅)` [O'Donnell, Exercise 7.20(d)][ODonnell2014].
* `Cslib.Logic.PL.CSP.seven_eighths_le_expectedSatFraction_clauseSem_zero`,
  `Cslib.Logic.PL.CSP.seven_eighths_le_optVal_clauseSem`,
  `Cslib.Logic.PL.CSP.half_le_expectedSatFraction_paritySem_zero`,
  `Cslib.Logic.PL.CSP.half_le_optVal_paritySem`: uniform random assignment achieves `7 / 8` for
  Max-E3-Sat and `1 / 2` for Max-3-Lin [O'Donnell, Exercise 7.20(b)][ODonnell2014].
* `Cslib.Logic.PL.Constraint.satProb_eq_convex_update`,
  `Cslib.Logic.PL.CSP.expectedSatFraction_eq_convex_update`,
  `Cslib.Logic.PL.CSP.expectedSatFraction_le_satFraction_derandomize`,
  `Cslib.Logic.PL.CSP.expectedSatFractionPMF_le_satFraction_derandomizePMF`: exact single-variable
  conditional-expectation convexity and deterministic derandomization achieving at least the
  randomized assignment's value [O'Donnell, Exercise 7.21][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Logic.PL

open Finset Cslib.BitString Cslib.PessimisticEstimator
open scoped BigOperators

variable {Rel V D : Type*}

/-! ### Definition 7.26: Optimal CSP satisfaction value `Opt(𝒫)` -/

namespace CSP

/-- The **optimum value** `Opt(𝒫)` of a CSP instance `F` under semantics `sem`: the maximum
fraction of constraints satisfied by any assignment `σ : V → D`, or `0` when no assignment
`V → D` exists [O'Donnell, Definition 7.26][ODonnell2014]. Defined as `1 - F.unsatVal sem`. -/
noncomputable def optVal (sem : Rel → List D → Bool) (F : CSP Rel V) : ℝ :=
  1 - F.unsatVal sem

/-- The defining formula of `optVal`. -/
theorem optVal_def (sem : Rel → List D → Bool) (F : CSP Rel V) :
    F.optVal sem = 1 - F.unsatVal sem := by
  rw [optVal]

/-- When no assignment `V → D` exists, the optimum value is `0`. -/
@[simp]
theorem optVal_eq_zero_of_isEmpty [IsEmpty (V → D)] (sem : Rel → List D → Bool) (F : CSP Rel V) :
    F.optVal sem = 0 := by
  simp [optVal]

/-- The empty instance has optimum value `1` whenever an assignment exists. -/
@[simp]
theorem optVal_nil [Nonempty (V → D)] (sem : Rel → List D → Bool) :
    CSP.optVal sem ([] : CSP Rel V) = 1 := by
  simp [optVal]

/-- Every assignment satisfies at most the optimum fraction of constraints. -/
theorem satFraction_le_optVal (sem : Rel → List D → Bool) (σ : V → D) (F : CSP Rel V) :
    F.satFraction sem σ ≤ F.optVal sem := by
  rw [satFraction_def, optVal]
  exact sub_le_sub_left (F.unsatVal_le sem σ) 1

/-- An upper bound on `optVal` bounds the satisfaction fraction of every assignment. -/
theorem optVal_le_iff [Nonempty (V → D)] (sem : Rel → List D → Bool) (F : CSP Rel V) {c : ℝ} :
    F.optVal sem ≤ c ↔ ∀ σ : V → D, F.satFraction sem σ ≤ c := by
  simp only [optVal, satFraction_def, sub_le_comm (a := (1 : ℝ))]
  exact F.le_unsatVal_iff sem

/-- The optimum value is attained by some assignment whenever an assignment exists. -/
theorem exists_satFraction_eq_optVal [Nonempty (V → D)] (sem : Rel → List D → Bool)
    (F : CSP Rel V) :
    ∃ σ : V → D, F.satFraction sem σ = F.optVal sem := by
  obtain ⟨σ, hσ⟩ := F.exists_countUnsat_div_eq_unsatVal sem
  exact ⟨σ, by rw [satFraction_def, optVal, hσ]⟩

/-- The optimum value always lies in `[0, 1]`. -/
theorem optVal_mem_Icc (sem : Rel → List D → Bool) (F : CSP Rel V) :
    F.optVal sem ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.2 (F.unsatVal_le_one sem), sub_le_self 1 (F.unsatVal_nonneg sem)⟩

/-- **Satisfiability criterion** [O'Donnell, Definition 7.26][ODonnell2014]: `Opt(𝒫) = 1` if and
only if `𝒫` is satisfiable. -/
theorem optVal_eq_one_iff (sem : Rel → List D → Bool) (F : CSP Rel V) :
    F.optVal sem = 1 ↔ F.Satisfiable sem := by
  rw [optVal, sub_eq_self, F.unsatVal_eq_zero_iff sem]

/-- `Opt(𝒫)` is the supremum of `Val_𝒫(σ)` over all assignments `σ : V → D`
[O'Donnell, Definition 7.26][ODonnell2014]. -/
theorem optVal_eq_iSup (sem : Rel → List D → Bool) (F : CSP Rel V) :
    F.optVal sem = ⨆ σ : V → D, F.satFraction sem σ := by
  by_cases hne : Nonempty (V → D)
  · have hbdd : BddAbove (Set.range fun σ : V → D => F.satFraction sem σ) :=
      ⟨1, Set.forall_mem_range.2 fun σ => (F.satFraction_mem_Icc sem σ).2⟩
    refine le_antisymm ?_ (ciSup_le fun σ => F.satFraction_le_optVal sem σ)
    obtain ⟨σ, hσ⟩ := F.exists_satFraction_eq_optVal sem
    exact hσ ▸ le_ciSup hbdd σ
  · have : IsEmpty (V → D) := not_nonempty_iff.1 hne
    rw [optVal_eq_zero_of_isEmpty, Real.iSup_of_isEmpty]

end CSP

/-- Bridge to `MaxCSPInstance.optimum`: for a nonempty instance whose occurring variables lie in
`0, …, F.numVars - 1`, `F.constraints.optVal sem` equals `F.optimum sem / F.constraints.length`. -/
theorem MaxCSPInstance.optVal_constraints [Fintype D] [Inhabited D]
    (sem : Rel → List D → Bool) (F : MaxCSPInstance Rel ℕ)
    (hF : F.constraints ≠ []) (hvars : ∀ v ∈ F.vars, v < F.numVars) :
    F.constraints.optVal sem = (F.optimum sem : ℝ) / F.constraints.length := by
  refine le_antisymm ?_ ?_
  · rw [CSP.optVal_le_iff]
    intro σ
    rw [CSP.satFraction_of_ne_nil sem σ hF]
    let x : Fin F.numVars → D := fun i => σ i.val
    have hcnt : F.constraints.countP (Constraint.eval sem σ) = F.score sem x := by
      change F.evalCount sem σ = F.evalCount sem (MaxCSP.assignment F.numVars x)
      exact F.evalCount_congr fun v hv => by simp [x, MaxCSP.assignment_lt _ (hvars v hv)]
    rw [hcnt]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (F.score_le_optimum sem x)) (by positivity)
  · obtain ⟨x, hx⟩ := F.exists_score_eq_optimum sem
    have hsf : F.constraints.satFraction sem (MaxCSP.assignment F.numVars x) =
        (F.score sem x : ℝ) / F.constraints.length :=
      F.constraints.satFraction_of_ne_nil sem (MaxCSP.assignment F.numVars x) hF
    rw [← hx, ← hsf]
    exact F.constraints.satFraction_le_optVal sem _

/-! ### Congruence and single-variable convexity of `satProb` -/

namespace Constraint

/-- Constraint satisfaction probability depends only on the means of variables in its scope. -/
theorem satProb_congr {sem : Rel → List Bool → Bool} {c : Constraint Rel V} {g g' : V → ℝ}
    (h : ∀ v ∈ c.scope, g v = g' v) :
    c.satProb sem g = c.satProb sem g' := by
  simp only [satProb_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hμ : (fun i : Fin c.scope.length => g c.scope[i]) = fun i => g' c.scope[i] :=
    funext fun i => h _ (List.getElem_mem _)
  rw [hμ]

/-- **Single-variable conditional expectation** for a constraint with distinct-variable scope:
fixing variable `v` to `true` (sign `-1`, weight `(1 - g v) / 2`) or `false` (sign `+1`, weight
`(1 + g v) / 2`) averages to `c.satProb sem g`. -/
theorem satProb_eq_convex_update [DecidableEq V] (sem : Rel → List Bool → Bool) (g : V → ℝ)
    {c : Constraint Rel V} (hnd : c.scope.Nodup) (v : V) :
    c.satProb sem g =
      (1 - g v) / 2 * c.satProb sem (Function.update g v (-1)) +
      (1 + g v) / 2 * c.satProb sem (Function.update g v 1) := by
  by_cases hv : v ∈ c.scope
  · obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.1 hv
    let i₀ : Fin c.scope.length := ⟨idx, hidx⟩
    have hi₀ : c.scope[i₀] = v := hval
    have hne : ∀ i : Fin c.scope.length, i ≠ i₀ → c.scope[i] ≠ v := fun i hne heq =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (heq.trans hi₀.symm)))
    simp only [satProb_eq_sum_fourierCoeff, mul_sum, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod : ∏ i ∈ S, g c.scope[i] =
        (1 - g v) / 2 * (∏ i ∈ S, Function.update g v (-1) c.scope[i]) +
        (1 + g v) / 2 * (∏ i ∈ S, Function.update g v 1 c.scope[i]) := by
      by_cases hi : i₀ ∈ S
      · have hupd (y : ℝ) : ∏ i ∈ S, Function.update g v y c.scope[i] =
            y * ∏ i ∈ S.erase i₀, g c.scope[i] := by
          rw [← Finset.mul_prod_erase S _ hi, hi₀, Function.update_self]
          exact congrArg (y * ·) (Finset.prod_congr rfl fun i hi' =>
            Function.update_of_ne (hne i (Finset.ne_of_mem_erase hi')) y g)
        rw [← Finset.mul_prod_erase S _ hi, hi₀, hupd (-1), hupd 1]
        ring
      · have hupd (y : ℝ) : ∏ i ∈ S, Function.update g v y c.scope[i] =
            ∏ i ∈ S, g c.scope[i] :=
          Finset.prod_congr rfl fun i hi' =>
            Function.update_of_ne (hne i fun h => hi (h ▸ hi')) y g
        rw [hupd (-1), hupd 1]
        ring
    rw [hprod]
    ring
  · have hupd (y : ℝ) : c.satProb sem (Function.update g v y) = c.satProb sem g :=
      satProb_congr fun u hu => Function.update_of_ne (fun h : u = v => hv (h ▸ hu)) y g
    rw [hupd (-1), hupd 1]
    ring

end Constraint

namespace CSP

/-- `expectedSatFraction` depends only on the means of variables occurring in `F.vars`. -/
theorem expectedSatFraction_congr {sem : Rel → List Bool → Bool} {F : CSP Rel V} {g g' : V → ℝ}
    (h : ∀ v ∈ F.vars, g v = g' v) :
    F.expectedSatFraction sem g = F.expectedSatFraction sem g' := by
  simp only [expectedSatFraction_def]
  congr 2
  exact congrArg List.sum <| List.map_congr_left fun c hc => congrArg (1 - ·) <|
    Constraint.satProb_congr fun v hv => h v (List.mem_flatMap.2 ⟨c, hc, hv⟩)

private theorem expectedUnsat_eq_convex_update [DecidableEq V] (sem : Rel → List Bool → Bool)
    (g : V → ℝ) {F : CSP Rel V} (hnd : ∀ c ∈ F, c.scope.Nodup) (v : V) :
    (F.map fun c => 1 - c.satProb sem g).sum =
      (1 - g v) / 2 * (F.map fun c => 1 - c.satProb sem (Function.update g v (-1))).sum +
      (1 + g v) / 2 * (F.map fun c => 1 - c.satProb sem (Function.update g v 1)).sum := by
  induction F with
  | nil => simp
  | cons c cs ih =>
    have hc := c.satProb_eq_convex_update sem g (hnd c List.mem_cons_self) v
    have hcs := ih fun c' hc' => hnd c' (List.mem_cons_of_mem c hc')
    simp only [List.map_cons, List.sum_cons] at hcs ⊢
    linarith

/-- **Single-variable conditional expectation** for a CSP instance with distinct-variable scopes. -/
theorem expectedSatFraction_eq_convex_update [DecidableEq V] (sem : Rel → List Bool → Bool)
    (g : V → ℝ) {F : CSP Rel V} (hnd : ∀ c ∈ F, c.scope.Nodup) (v : V) :
    F.expectedSatFraction sem g =
      (1 - g v) / 2 * F.expectedSatFraction sem (Function.update g v (-1)) +
      (1 + g v) / 2 * F.expectedSatFraction sem (Function.update g v 1) := by
  rw [expectedSatFraction_def, expectedSatFraction_def, expectedSatFraction_def,
    expectedUnsat_eq_convex_update sem g hnd v]
  ring

end CSP

/-! ### Exercise 7.20(a): Sampling an ordinary assignment from a randomized assignment -/

private theorem sum_prodWeight_mul_eval [Fintype V] [DecidableEq V] [Fintype D]
    (sem : Rel → List D → Bool) (w : V → D → ℝ) (hw : ∀ v, ∑ d : D, w v d = 1)
    {c : Constraint Rel V} (hnd : c.scope.Nodup) :
    ∑ σ : V → D, (∏ v, w v (σ v)) * (if c.eval sem σ then 1 else 0) =
      ∑ a : Fin c.scope.length → D,
        (∏ i, w c.scope[i] (a i)) * (if sem c.rel (List.ofFn a) then 1 else 0) := by
  let f : Fin c.scope.length → {v : V // v ∈ c.scope} :=
    fun i => ⟨c.scope[i], List.getElem_mem _⟩
  have hf : Function.Bijective f :=
    ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (congrArg Subtype.val h)),
     fun ⟨v, hv⟩ =>
      let ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.1 hv
      ⟨⟨idx, hidx⟩, Subtype.ext hval⟩⟩
  let eV : Fin c.scope.length ⊕ {v : V // v ∉ c.scope} ≃ V :=
    ((Equiv.ofBijective f hf).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ c.scope))
  let eA : (Fin c.scope.length → D) × ({v : V // v ∉ c.scope} → D) ≃ (V → D) :=
    (Equiv.sumArrowEquivProdArrow _ _ D).symm.trans (Equiv.arrowCongr eV (Equiv.refl D))
  have heV_inl (i : Fin c.scope.length) : eV (Sum.inl i) = c.scope[i] := rfl
  have heA_scope (a : Fin c.scope.length → D) (τ : {v : V // v ∉ c.scope} → D)
      (i : Fin c.scope.length) : eA (a, τ) c.scope[i] = a i := by
    have := Equiv.symm_apply_apply eV (Sum.inl i)
    simp [eA, ← heV_inl i, this]
  rw [← Fintype.sum_equiv eA _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have heval (τ : {v : V // v ∉ c.scope} → D) :
      c.eval sem (eA (a, τ)) = sem c.rel (List.ofFn a) := by
    rw [Constraint.eval, ← List.ofFn_getElem_eq_map]
    exact congrArg (sem c.rel) (congrArg List.ofFn (funext fun i => heA_scope a τ i))
  have hprod (τ : {v : V // v ∉ c.scope} → D) :
      ∏ v, w v (eA (a, τ) v) =
        (∏ i, w c.scope[i] (a i)) * (∏ u : {v : V // v ∉ c.scope}, w u.val (τ u)) := by
    rw [← Fintype.prod_equiv eV _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [heV_inl, heA_scope]
    · exact Finset.prod_congr rfl fun u _ => by simp [eA, eV]
  have hsum_rest : ∑ τ : {v : V // v ∉ c.scope} → D,
      ∏ u : {v : V // v ∉ c.scope}, w u.val (τ u) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ => hw u.val
  simp only [heval, hprod, mul_assoc, ← mul_sum, ← sum_mul, hsum_rest, one_mul]

private theorem sum_weight_mul_satFraction [Fintype V] [DecidableEq V] [Fintype D]
    (sem : Rel → List D → Bool) (W : (V → D) → ℝ) (hW : ∑ σ, W σ = 1)
    {F : CSP Rel V} (p : Constraint Rel V → ℝ)
    (hp : ∀ c ∈ F, ∑ σ : V → D, W σ * (if c.eval sem σ then 1 else 0) = p c) :
    ∑ σ : V → D, W σ * F.satFraction sem σ = 1 - (F.map fun c => 1 - p c).sum / F.length := by
  rcases eq_or_ne F [] with rfl | hF
  · simp [hW]
  · rw [CSP.one_sub_map_one_sub_sum_div hF p]
    simp only [CSP.satFraction_of_ne_nil sem _ hF, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    have hcount (σ : V → D) :
        (F.countP (Constraint.eval sem σ) : ℝ) =
          (F.map fun c => if c.eval sem σ then (1 : ℝ) else 0).sum := by
      clear hF hp
      induction F with
      | nil => simp
      | cons c cs ih =>
        cases h : c.eval sem σ <;> simp [h, ih, add_comm]
    simp only [hcount]
    clear hF hcount
    induction F with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
      rw [hp c List.mem_cons_self, ih (fun c' hc' => hp c' (List.mem_cons_of_mem c hc'))]

namespace Constraint

/-- **Independent sampling of a constraint** [O'Donnell, Exercise 7.20(a)][ODonnell2014]: on a
finite variable set `V`, drawing an assignment `σ : V → Bool` with independent coordinates of
means `g` satisfies a distinct-variable constraint `c` with probability `c.satProb sem g`. -/
theorem sum_meanWeight_mul_eval [Fintype V] [DecidableEq V]
    (sem : Rel → List Bool → Bool) (g : V → ℝ) {c : Constraint Rel V}
    (hnd : c.scope.Nodup) :
    ∑ σ : V → Bool, meanWeight g σ * (if c.eval sem σ then 1 else 0) = c.satProb sem g := by
  simp only [satProb_def, meanWeight_def]
  exact sum_prodWeight_mul_eval sem (fun v b => (1 + signVal b * g v) / 2)
    (fun v => by simp [signVal]; ring) hnd

end Constraint

namespace CSP

/-- **Exercise 7.20(a)** [O'Donnell, Exercise 7.20(a)][ODonnell2014]: on a finite variable set `V`,
drawing an ordinary assignment `σ : V → Bool` independently from the per-variable distributions of
means `g` achieves `F.expectedSatFraction sem g` in expectation whenever every constraint scope
consists of distinct variables. -/
theorem sum_meanWeight_mul_satFraction [Fintype V] [DecidableEq V]
    (sem : Rel → List Bool → Bool) (g : V → ℝ) {F : CSP Rel V}
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    ∑ σ : V → Bool, meanWeight g σ * F.satFraction sem σ = F.expectedSatFraction sem g := by
  rw [expectedSatFraction_def]
  exact sum_weight_mul_satFraction sem (meanWeight g) (sum_meanWeight g)
    (Constraint.satProb sem g) fun c hc => c.sum_meanWeight_mul_eval sem g (hnd c hc)

/-! ### Exercise 7.20(d) and (b): Uniform randomized assignment (`g ≡ 0`) -/

end CSP

namespace Constraint

/-- At the uniform randomized assignment `g ≡ 0`, a constraint is satisfied with probability equal
to the empty Fourier coefficient `ψ̂(∅)` of its predicate
[O'Donnell, Exercise 7.20(d)][ODonnell2014]. -/
theorem satProb_zero (sem : Rel → List Bool → Bool) (c : Constraint Rel V) :
    c.satProb sem 0 =
      fourierCoeff
        (fun a : Fin c.scope.length → Bool => if sem c.rel (List.ofFn a) then 1 else 0) ∅ := by
  rw [satProb_eq_sum_fourierCoeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hS
    simp [Finset.prod_eq_zero hi]
  · simp

/-- Under the uniform randomized assignment `g ≡ 0`, a disjunctive clause whose polarity list is at
least as long as its scope is satisfied with probability `1 - (1 / 2) ^ c.scope.length`. For
length `3` (Max-E3-Sat), this is `7 / 8` [O'Donnell, Exercise 7.20(b)][ODonnell2014]. -/
theorem satProb_clauseSem_zero {c : Constraint (List Bool) V}
    (hlen : c.scope.length ≤ c.rel.length) :
    c.satProb MaxCSP.clauseSem 0 = 1 - (1 / 2 : ℝ) ^ c.scope.length := by
  rw [satProb_def]
  let bad : Fin c.scope.length → Bool := fun i => !(c.rel[i.val]'(lt_of_lt_of_le i.isLt hlen))
  have hmw (a : Fin c.scope.length → Bool) :
      meanWeight (fun _ : Fin c.scope.length => (0 : ℝ)) a = (1 / 2 : ℝ) ^ c.scope.length := by
    simp [meanWeight_def]
  have hclause (a : Fin c.scope.length → Bool) :
      MaxCSP.clauseSem c.rel (List.ofFn a) = false ↔ a = bad := by
    simp only [MaxCSP.clauseSem, List.any_eq_false, List.mem_iff_getElem,
      List.length_zip, List.length_ofFn, Nat.min_eq_right hlen, List.getElem_zip,
      List.getElem_ofFn, beq_iff_eq, funext_iff, bad]
    constructor
    · intro h i
      have hi := h _ ⟨i.val, i.isLt, rfl⟩
      cases ha : a i <;> cases hr : c.rel[i.val]'(lt_of_lt_of_le i.isLt hlen) <;> simp_all
    · rintro h _ ⟨i, hi, rfl⟩
      have hi' := h ⟨i, hi⟩
      cases ha : a ⟨i, hi⟩ <;> cases hr : c.rel[i]'(lt_of_lt_of_le hi hlen) <;> simp_all
  have hterm (a : Fin c.scope.length → Bool) :
      (if MaxCSP.clauseSem c.rel (List.ofFn a) then (1 : ℝ) else 0) =
        1 - if a = bad then 1 else 0 := by
    cases h : MaxCSP.clauseSem c.rel (List.ofFn a)
    · simp [(hclause a).1 h]
    · have hne : a ≠ bad := fun hab => by
        rw [(hclause a).2 hab] at h
        cases h
      simp [hne]
  simp only [Pi.zero_apply, hmw, hterm, mul_sub, mul_one, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, mul_ite, mul_zero]
  push_cast
  have hpow : (2 : ℝ) ^ c.scope.length * (1 / 2 : ℝ) ^ c.scope.length = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hpow]

private theorem signVal_foldl_xor (bs : List Bool) (x : Bool) :
    signVal (bs.foldl Bool.xor x) = signVal x * (bs.map signVal).prod := by
  induction bs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    cases x <;> cases y <;> simp [signVal]

private theorem fourierCoeff_paritySem_empty (b : Bool) (n : ℕ) :
    fourierCoeff
      (fun a : Fin (n + 1) → Bool => if CSP.paritySem b (List.ofFn a) then (1 : ℝ) else 0) ∅ =
      1 / 2 := by
  have hval (a : Fin (n + 1) → Bool) :
      (if CSP.paritySem b (List.ofFn a) then (1 : ℝ) else 0) =
        (1 + signVal b * chi ℝ Finset.univ a) / 2 := by
    have hchi : signVal ((List.ofFn a).foldl Bool.xor false) = chi ℝ Finset.univ a := by
      rw [signVal_foldl_xor, signVal_false, one_mul, List.map_ofFn, List.prod_ofFn]
      simp only [chi, Function.comp_apply]
      exact Finset.prod_congr rfl fun i _ => by cases a i <;> simp [signVal]
    rw [CSP.paritySem, ← hchi]
    cases (List.ofFn a).foldl Bool.xor false <;> cases b <;> norm_num [signVal]
  simp_rw [fourierCoeff_empty, hval]
  rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, expect_chi]
  simp [Finset.univ_nonempty.ne_empty]

/-- Under the uniform randomized assignment `g ≡ 0`, any nonempty `F₂`-linear equation (`paritySem`)
is satisfied with probability `1 / 2` [O'Donnell, Exercise 7.20(b)][ODonnell2014]. -/
theorem satProb_paritySem_zero {c : Constraint Bool V} (hne : c.scope ≠ []) :
    c.satProb CSP.paritySem 0 = 1 / 2 := by
  rw [satProb_zero]
  cases hlen : c.scope.length with
  | zero => exact (hne (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ n => exact fourierCoeff_paritySem_empty c.rel n

end Constraint

namespace CSP

/-- **Uniform randomized assignment lower bound** [O'Donnell, Exercise 7.20(d)][ODonnell2014]: if
every constraint predicate in `F` has empty Fourier coefficient at least `ν ≤ 1`, then the uniform
randomized assignment `g ≡ 0` achieves expected value at least `ν`. -/
theorem le_expectedSatFraction_zero (sem : Rel → List Bool → Bool) {F : CSP Rel V} {ν : ℝ}
    (hν1 : ν ≤ 1)
    (hν : ∀ c ∈ F, ν ≤ fourierCoeff
      (fun a : Fin c.scope.length → Bool => if sem c.rel (List.ofFn a) then 1 else 0) ∅) :
    ν ≤ F.expectedSatFraction sem 0 := by
  rcases eq_or_ne F [] with rfl | hF
  · simpa using hν1
  · have hpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hF)
    rw [expectedSatFraction_of_ne_nil sem 0 hF, le_div_iff₀ hpos]
    have hle : (F.length : ℝ) * ν ≤ (F.map (Constraint.satProb sem 0)).sum := by
      simpa [nsmul_eq_mul] using List.length_nsmul_le_sum (F.map (Constraint.satProb sem 0)) ν
        (fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          rw [c.satProb_zero sem]
          exact hν c hc)
    linarith

/-- The minimum empty Fourier coefficient `ν = min_{R} ψ̂_R(∅)` of a finite Boolean constraint
language [O'Donnell, Exercise 7.20(d)][ODonnell2014]. -/
noncomputable def minEmptyFourierCoeff [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun R =>
    fourierCoeff (fun a : Fin (arity R) → Bool => if sem R (List.ofFn a) then 1 else 0) ∅

/-- Unfolding lemma for `minEmptyFourierCoeff`. -/
theorem minEmptyFourierCoeff_def [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    minEmptyFourierCoeff arity sem =
      Finset.univ.inf' Finset.univ_nonempty fun R =>
        fourierCoeff (fun a : Fin (arity R) → Bool => if sem R (List.ofFn a) then 1 else 0) ∅ := by
  rw [minEmptyFourierCoeff]

/-- `c ≤ minEmptyFourierCoeff arity sem` iff every predicate's empty Fourier coefficient is at
least `c`. -/
theorem le_minEmptyFourierCoeff_iff [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) {c : ℝ} :
    c ≤ minEmptyFourierCoeff arity sem ↔
      ∀ R : Rel, c ≤ fourierCoeff
        (fun a : Fin (arity R) → Bool => if sem R (List.ofFn a) then 1 else 0) ∅ := by
  simp [minEmptyFourierCoeff, Finset.le_inf'_iff]

/-- `minEmptyFourierCoeff` is at most `1`. -/
theorem minEmptyFourierCoeff_le_one [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    minEmptyFourierCoeff arity sem ≤ 1 := by
  obtain ⟨R⟩ := ‹Nonempty Rel›
  refine (Finset.inf'_le _ (Finset.mem_univ R)).trans ?_
  rw [fourierCoeff_empty]
  exact (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun a _ => by
    split_ifs <;> norm_num).trans_eq (Finset.expect_const Finset.univ_nonempty 1)

private theorem fourierCoeff_empty_eq_of_eq (sem : Rel → List Bool → Bool) (R : Rel)
    {m n : ℕ} (h : m = n) :
    fourierCoeff (fun a : Fin m → Bool => if sem R (List.ofFn a) then (1 : ℝ) else 0) ∅ =
      fourierCoeff (fun a : Fin n → Bool => if sem R (List.ofFn a) then (1 : ℝ) else 0) ∅ := by
  subst h
  rfl

/-- **Exercise 7.20(d)** [O'Donnell, Exercise 7.20(d)][ODonnell2014]: on every well-formed instance
of a finite Boolean constraint language, the uniform randomized assignment `g ≡ 0` achieves value
at least `ν = min_{R} ψ̂_R(∅)`. -/
theorem minEmptyFourierCoeff_le_expectedSatFraction_zero [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) {F : CSP Rel V} (hwf : F.WellFormed arity) :
    minEmptyFourierCoeff arity sem ≤ F.expectedSatFraction sem 0 := by
  refine le_expectedSatFraction_zero sem (minEmptyFourierCoeff_le_one arity sem) fun c hc => ?_
  have hle : minEmptyFourierCoeff arity sem ≤
      fourierCoeff (fun a : Fin (arity c.rel) → Bool =>
        if sem c.rel (List.ofFn a) then 1 else 0) ∅ :=
    Finset.inf'_le _ (Finset.mem_univ c.rel)
  exact hle.trans_eq (fourierCoeff_empty_eq_of_eq sem c.rel (hwf c hc).symm)

/-- **Exercise 7.20(b) for Max-E3-Sat** [O'Donnell, Exercise 7.20(b)][ODonnell2014]: the uniform
randomized assignment `g ≡ 0` achieves value at least `7 / 8` on every Max-E3-Sat instance
(every clause has width `3`). -/
theorem seven_eighths_le_expectedSatFraction_clauseSem_zero {F : CSP (List Bool) V}
    (h3 : ∀ c ∈ F, c.rel.length = 3 ∧ c.scope.length = 3) :
    7 / 8 ≤ F.expectedSatFraction MaxCSP.clauseSem 0 := by
  refine le_expectedSatFraction_zero MaxCSP.clauseSem (by norm_num) fun c hc => ?_
  rw [← c.satProb_zero MaxCSP.clauseSem]
  obtain ⟨hr, hs⟩ := h3 c hc
  rw [c.satProb_clauseSem_zero (le_of_eq (hs.trans hr.symm)), hs]
  norm_num

/-- **Exercise 7.20(b) for Max-3-Lin** [O'Donnell, Exercise 7.20(b)][ODonnell2014]: the uniform
randomized assignment `g ≡ 0` achieves value at least `1 / 2` on every linear-equation CSP
instance whose constraints have nonempty scopes (including Max-3-Lin and Max-E3-Lin). -/
theorem half_le_expectedSatFraction_paritySem_zero {F : CSP Bool V}
    (hne : ∀ c ∈ F, c.scope ≠ []) :
    1 / 2 ≤ F.expectedSatFraction paritySem 0 := by
  refine le_expectedSatFraction_zero paritySem (by norm_num) fun c hc => ?_
  rw [← c.satProb_zero paritySem, c.satProb_paritySem_zero (hne c hc)]

end CSP

/-! ### Exercise 7.21: Deterministic method of conditional expectations -/

namespace Constraint

/-- Exact executable rational probability that constraint `c` is satisfied under rational means
`g : V → ℚ`, computed by summing over `BitString.enumList c.scope.length`. -/
@[expose] def satProbQ (sem : Rel → List Bool → Bool) (g : V → ℚ) (c : Constraint Rel V) : ℚ :=
  let μs := c.scope.map g
  ((enumList c.scope.length).map fun a =>
    if sem c.rel a then
      ((μs.zip a).map fun p => (1 + (if p.2 then (-1 : ℚ) else 1) * p.1) / 2).prod
    else 0).sum

/-- Casting `Constraint.satProbQ` from `ℚ` to `ℝ` recovers `Constraint.satProb`. -/
theorem cast_satProbQ (sem : Rel → List Bool → Bool) (g : V → ℚ) (c : Constraint Rel V) :
    ((c.satProbQ sem g : ℚ) : ℝ) = c.satProb sem (fun v => (g v : ℝ)) := by
  rw [satProbQ, satProb_def, enumList_eq_map_ofFn]
  dsimp only
  rw [List.map_map, Rat.cast_list_sum, List.map_map]
  have hsum : ∀ (l : List (Fin c.scope.length → Bool)) (f : (Fin c.scope.length → Bool) → ℝ),
      l.Nodup → (∀ a, a ∈ l) → (l.map f).sum = ∑ a, f a := fun l f hnd hmem => by
    rw [← List.sum_toFinset _ hnd]
    exact Finset.sum_congr (Finset.ext fun a => by simp [hmem a]) fun _ _ => rfl
  rw [hsum (enum c.scope.length) _ (nodup_enum _) (mem_enum c.scope.length)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, apply_ite, Rat.cast_zero, mul_one, mul_zero]
  split_ifs with h
  · rw [Rat.cast_list_prod, List.map_map, meanWeight_def]
    have hzip : ((c.scope.map g).zip (List.ofFn a)) =
        List.ofFn fun i : Fin c.scope.length => (g c.scope[i], a i) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [List.getElem_zip]
    rw [hzip, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hai : a i <;> simp [hai, signVal]
  · rfl

end Constraint

namespace CSP

/-- Effective real mean of variable `v` given initial means `g : V → ℝ` and partial Boolean
assignment `s : List (V × Bool)`. -/
private noncomputable def partialMeanReal [DecidableEq V] (g : V → ℝ) (s : List (V × Bool))
    (v : V) : ℝ :=
  match s.lookup v with
  | some b => signVal b
  | none => g v

/-- Expected number of violated constraints of `F` under rational means `g : V → ℚ`. -/
@[expose] def expectedUnsatQ (sem : Rel → List Bool → Bool) (g : V → ℚ) (F : CSP Rel V) : ℚ :=
  (F.map fun c => 1 - c.satProbQ sem g).sum

private theorem cast_expectedUnsatQ (sem : Rel → List Bool → Bool) (g : V → ℚ) (F : CSP Rel V) :
    ((F.expectedUnsatQ sem g : ℚ) : ℝ) =
      (F.map fun c => 1 - c.satProb sem (fun v => (g v : ℝ))).sum := by
  rw [expectedUnsatQ, Rat.cast_list_sum, List.map_map]
  exact congrArg List.sum <| List.map_congr_left fun c _ => by
    simp [Function.comp_apply, Constraint.cast_satProbQ]

/-- Relation between `expectedUnsatQ` and `expectedSatFraction`. -/
theorem expectedSatFraction_eq_one_sub_expectedUnsatQ (sem : Rel → List Bool → Bool)
    (g : V → ℚ) (F : CSP Rel V) :
    F.expectedSatFraction sem (fun v => (g v : ℝ)) =
      1 - (F.expectedUnsatQ sem g : ℝ) / F.length := by
  rw [expectedSatFraction_def, cast_expectedUnsatQ]

/-- Effective rational mean of variable `v` given initial means `g : V → ℚ` and partial Boolean
assignment `s : List (V × Bool)`: fixed variables take sign `-1` (`true`) or `1` (`false`). -/
@[expose] def partialMean [BEq V] (g : V → ℚ) (s : List (V × Bool)) (v : V) : ℚ :=
  match s.lookup v with
  | some b => if b then -1 else 1
  | none => g v

private theorem cast_partialMean [DecidableEq V] (g : V → ℚ) (s : List (V × Bool)) (v : V) :
    ((partialMean g s v : ℚ) : ℝ) = partialMeanReal (fun u => (g u : ℝ)) s v := by
  unfold partialMean partialMeanReal
  cases s.lookup v with
  | none => rfl
  | some b => cases b <;> simp [signVal]

private def DerandInv [DecidableEq V] (F : CSP Rel V) (rem : List V)
    (s : List (V × Bool)) : Prop :=
  rem.Nodup ∧ (∀ v ∈ rem, s.lookup v = none) ∧
    (∀ v ∈ F.vars, v ∈ rem ∨ (s.lookup v).isSome)

private theorem derandInv_init [DecidableEq V] (F : CSP Rel V) :
    DerandInv F F.distinctVars [] := by
  refine ⟨?_, fun _ _ => rfl, fun _ hv => .inl (mem_distinctVars.2 hv)⟩
  rw [← distinctVars_varCNF]
  exact CNF.nodup_distinctVars F.varCNF

private theorem derandInv_branch [DecidableEq V] {F : CSP Rel V} (v : V) (rs : List V)
    (s : List (V × Bool)) (b : Bool) (h : DerandInv F (v :: rs) s) :
    DerandInv F rs ((v, b) :: s) := by
  obtain ⟨hnd, hfresh, hcov⟩ := h
  obtain ⟨hv_rs, hnd_rs⟩ := List.nodup_cons.1 hnd
  refine ⟨hnd_rs, fun w hw => ?_, fun u hu => ?_⟩
  · have hwne : (w == v) = false := beq_false_of_ne fun heq => hv_rs (heq ▸ hw)
    simpa [List.lookup_cons, hwne] using hfresh w (List.mem_cons_of_mem v hw)
  · rcases hcov u hu with hu' | hu'
    · rcases List.mem_cons.1 hu' with rfl | hrs
      · exact .inr (by simp)
      · exact .inl hrs
    · by_cases huv : u = v
      · subst huv
        exact .inr (by simp)
      · exact .inr (by simpa [List.lookup_cons, beq_false_of_ne huv] using hu')

private theorem partialMeanReal_cons [DecidableEq V] (g : V → ℝ) (s : List (V × Bool))
    (v : V) (b : Bool) :
    partialMeanReal g ((v, b) :: s) = Function.update (partialMeanReal g s) v (signVal b) := by
  funext u
  by_cases huv : u = v
  · subst huv
    simp [partialMeanReal]
  · simp [partialMeanReal, List.lookup_cons, beq_false_of_ne huv, huv]

/-- Executable association list produced by running `PessimisticEstimator.greedy` over
`F.distinctVars` with the exact rational expected-unsatisfied-count estimator `expectedUnsatQ`
[O'Donnell, Exercise 7.21][ODonnell2014]. -/
@[expose] def derandomizeState [DecidableEq V] (sem : Rel → List Bool → Bool) (g : V → ℚ)
    (F : CSP Rel V) : List (V × Bool) :=
  greedy (fun v b s => (v, b) :: s) (fun s => F.expectedUnsatQ sem (partialMean g s))
    F.distinctVars []

/-- Executable Boolean assignment produced by `derandomizeState`
[O'Donnell, Exercise 7.21][ODonnell2014]. -/
@[expose] def derandomize [DecidableEq V] (sem : Rel → List Bool → Bool) (g : V → ℚ)
    (F : CSP Rel V) (v : V) : Bool :=
  ((F.derandomizeState sem g).lookup v).getD false

/-- **Exercise 7.21 (executable rational derandomization)**
[O'Donnell, Exercise 7.21][ODonnell2014]: for any rational randomized assignment `g : V → ℚ` with
`|g v| ≤ 1` and any CSP instance `F` with distinct-variable scopes, `F.derandomize sem g` is a
deterministic assignment achieving at least `F.expectedSatFraction sem (fun v => (g v : ℝ))`. -/
theorem expectedSatFraction_le_satFraction_derandomize [DecidableEq V]
    (sem : Rel → List Bool → Bool) {g : V → ℚ} (hg : ∀ v, |g v| ≤ 1)
    {F : CSP Rel V} (hnd : ∀ c ∈ F, c.scope.Nodup) :
    F.expectedSatFraction sem (fun v => (g v : ℝ)) ≤ F.satFraction sem (F.derandomize sem g) := by
  let gR : V → ℝ := fun v => (g v : ℝ)
  let Φ : List (V × Bool) → ℚ := fun s => F.expectedUnsatQ sem (partialMean g s)
  have hΦ (s : List (V × Bool)) :
      (Φ s : ℝ) = (F.map fun c => 1 - c.satProb sem (partialMeanReal gR s)).sum := by
    rw [cast_expectedUnsatQ]
    simp_rw [cast_partialMean]
    rfl
  have hmin : ∀ v rs s, DerandInv F (v :: rs) s →
      min (Φ ((v, true) :: s)) (Φ ((v, false) :: s)) ≤ Φ s := by
    intro v rs s hinv
    have hgv : partialMeanReal gR s v = gR v := by
      simp [partialMeanReal, hinv.2.1 v List.mem_cons_self]
    have htrue : Function.update (partialMeanReal gR s) v (-1) =
        partialMeanReal gR ((v, true) :: s) := (partialMeanReal_cons gR s v true).symm
    have hfalse : Function.update (partialMeanReal gR s) v 1 =
        partialMeanReal gR ((v, false) :: s) := (partialMeanReal_cons gR s v false).symm
    have hconv := expectedUnsat_eq_convex_update sem (partialMeanReal gR s) hnd v
    rw [hgv, htrue, hfalse, ← hΦ s, ← hΦ ((v, true) :: s), ← hΦ ((v, false) :: s)] at hconv
    have hgv_le : -1 ≤ gR v ∧ gR v ≤ 1 :=
      abs_le.1 (show |(g v : ℝ)| ≤ 1 by exact_mod_cast hg v)
    rcases le_total (Φ ((v, true) :: s)) (Φ ((v, false) :: s)) with hle | hle
    · rw [min_eq_left hle, ← Rat.cast_le (K := ℝ)]
      have hleR : (Φ ((v, true) :: s) : ℝ) ≤ (Φ ((v, false) :: s) : ℝ) := Rat.cast_le.2 hle
      nlinarith
    · rw [min_eq_right hle, ← Rat.cast_le (K := ℝ)]
      have hleR : (Φ ((v, false) :: s) : ℝ) ≤ (Φ ((v, true) :: s) : ℝ) := Rat.cast_le.2 hle
      nlinarith
  obtain ⟨hinv_end, hΦ_le⟩ :=
    greedy_spec (fun v b s => (v, b) :: s) Φ (DerandInv F) derandInv_branch hmin
      F.distinctVars [] (derandInv_init F)
  set s := greedy (fun v b s => (v, b) :: s) Φ F.distinctVars []
  have hΦ_leR : (Φ s : ℝ) ≤ (Φ [] : ℝ) := Rat.cast_le.2 hΦ_le
  rw [hΦ s, hΦ []] at hΦ_leR
  have hinit : partialMeanReal gR [] = gR := funext fun _ => rfl
  have hterm : F.expectedSatFraction sem (partialMeanReal gR s) =
      F.satFraction sem (F.derandomize sem g) := by
    rw [← expectedSatFraction_signVal]
    refine expectedSatFraction_congr fun v hv => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((hinv_end.2.2 v hv).resolve_left List.not_mem_nil)
    have hds : F.derandomizeState sem g = s := rfl
    simp [partialMeanReal, derandomize, hds, hb]
  rw [← hterm, expectedSatFraction_def, expectedSatFraction_def, ← hinit]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hΦ_leR (by positivity)) 1

end CSP

/-! ### General finite-domain randomized assignments (`μ : V → PMF D`) -/

section FiniteDomain

open Cslib.Probability Cslib.Algorithms.Lean.PessimisticEstimator

/-- Satisfaction probability of constraint `c` under a general finite-domain randomized assignment
`μ : V → PMF D`, drawing each scope position independently from its variable's distribution
[O'Donnell, Exercise 7.20][ODonnell2014]. -/
noncomputable def Constraint.satProbPMF [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) (c : Constraint Rel V) : ℝ :=
  ∑ a : Fin c.scope.length → D,
    (∏ i, (μ c.scope[i] (a i)).toReal) * if sem c.rel (List.ofFn a) then 1 else 0

/-- Unfolding lemma for `Constraint.satProbPMF`. -/
theorem Constraint.satProbPMF_def [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) (c : Constraint Rel V) :
    c.satProbPMF sem μ =
      ∑ a : Fin c.scope.length → D,
        (∏ i, (μ c.scope[i] (a i)).toReal) * if sem c.rel (List.ofFn a) then 1 else 0 := by
  rw [satProbPMF]

/-- Expected satisfaction fraction of a CSP instance `F` under a general finite-domain randomized
assignment `μ : V → PMF D` [O'Donnell, Exercise 7.20][ODonnell2014]. -/
noncomputable def CSP.expectedSatFractionPMF [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) (F : CSP Rel V) : ℝ :=
  1 - (F.map fun c => 1 - c.satProbPMF sem μ).sum / F.length

/-- Unfolding lemma for `CSP.expectedSatFractionPMF`. -/
theorem CSP.expectedSatFractionPMF_def [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) (F : CSP Rel V) :
    F.expectedSatFractionPMF sem μ =
      1 - (F.map fun c => 1 - c.satProbPMF sem μ).sum / F.length := by
  rw [expectedSatFractionPMF]

/-- The empty instance has `expectedSatFractionPMF = 1`. -/
@[simp] theorem CSP.expectedSatFractionPMF_nil [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) :
    CSP.expectedSatFractionPMF sem μ ([] : CSP Rel V) = 1 := by
  simp [expectedSatFractionPMF]

/-- On a nonempty instance, `expectedSatFractionPMF` is the average of `satProbPMF`. -/
theorem CSP.expectedSatFractionPMF_of_ne_nil [Fintype D] (sem : Rel → List D → Bool)
    (μ : V → PMF D) {F : CSP Rel V} (hF : F ≠ []) :
    F.expectedSatFractionPMF sem μ = (F.map (Constraint.satProbPMF sem μ)).sum / F.length := by
  rw [expectedSatFractionPMF, one_sub_map_one_sub_sum_div hF]

/-- The Boolean probability mass function whose sign (`signVal`) has mean `m ∈ [-1, 1]`,
assigning `true` probability `(1 - m) / 2` and `false` probability `(1 + m) / 2`
[O'Donnell, Exercise 7.20(c)][ODonnell2014]. -/
noncomputable def meanPMF (m : ℝ) (hm : |m| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal ((1 + signVal b * m) / 2)) <| by
    have h1 : 0 ≤ (1 - m) / 2 := by linarith [(abs_le.1 hm).2]
    have h2 : 0 ≤ (1 + m) / 2 := by linarith [(abs_le.1 hm).1]
    rw [Fintype.sum_bool]
    simp only [signVal_true, signVal_false, neg_one_mul, one_mul, ← sub_eq_add_neg]
    rw [← ENNReal.ofReal_add h1 h2, show (1 - m) / 2 + (1 + m) / 2 = 1 by ring, ENNReal.ofReal_one]

/-- The point probabilities of `meanPMF m hm` are `(1 + signVal b * m) / 2`. -/
@[simp]
theorem meanPMF_toReal {m : ℝ} (hm : |m| ≤ 1) (b : Bool) :
    (meanPMF m hm b).toReal = (1 + signVal b * m) / 2 := by
  rw [meanPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  cases b <;> simp [signVal] <;> linarith [(abs_le.1 hm).1, (abs_le.1 hm).2]

/-- **Bridge between Boolean and `PMF` constraint probabilities**: evaluating `satProbPMF` at
`meanPMF (g v) (hg v)` recovers `Constraint.satProb sem g`. -/
theorem Constraint.satProbPMF_meanPMF (sem : Rel → List Bool → Bool) {g : V → ℝ}
    (hg : ∀ v, |g v| ≤ 1) (c : Constraint Rel V) :
    c.satProbPMF sem (fun v => meanPMF (g v) (hg v)) = c.satProb sem g := by
  simp only [satProbPMF, satProb_def, meanWeight_def, meanPMF_toReal]

/-- **Bridge between Boolean and `PMF` instance values**: evaluating `expectedSatFractionPMF` at
`meanPMF (g v) (hg v)` recovers `CSP.expectedSatFraction sem g`. -/
theorem CSP.expectedSatFractionPMF_meanPMF (sem : Rel → List Bool → Bool) {g : V → ℝ}
    (hg : ∀ v, |g v| ≤ 1) (F : CSP Rel V) :
    F.expectedSatFractionPMF sem (fun v => meanPMF (g v) (hg v)) = F.expectedSatFraction sem g := by
  simp only [expectedSatFractionPMF, expectedSatFraction_def, Constraint.satProbPMF_meanPMF]

/-- **Independent sampling of a constraint over a general finite domain `D`**
[O'Donnell, Exercise 7.20(a)][ODonnell2014]: under `PMF.pi μ`, a distinct-variable constraint `c`
is satisfied with probability `c.satProbPMF sem μ`. -/
theorem Constraint.sum_pi_mul_eval [Fintype V] [DecidableEq V] [Fintype D]
    (sem : Rel → List D → Bool) (μ : V → PMF D) {c : Constraint Rel V} (hnd : c.scope.Nodup) :
    ∑ σ : V → D, (PMF.pi μ σ).toReal * (if c.eval sem σ then 1 else 0) = c.satProbPMF sem μ := by
  simp only [satProbPMF_def, PMF.pi_apply, ENNReal.toReal_prod]
  exact sum_prodWeight_mul_eval sem (fun v d => (μ v d).toReal) (fun v => PMF.sum_toReal (μ v)) hnd

/-- **Exercise 7.20(a) over an arbitrary finite domain `D`**
[O'Donnell, Exercise 7.20(a)][ODonnell2014]: sampling an ordinary assignment `σ : V → D` from the
independent product distribution `PMF.pi μ` achieves `F.expectedSatFractionPMF sem μ` in
expectation whenever every constraint scope consists of distinct variables. -/
theorem CSP.sum_pi_mul_satFraction [Fintype V] [DecidableEq V] [Fintype D]
    (sem : Rel → List D → Bool) (μ : V → PMF D) {F : CSP Rel V}
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    ∑ σ : V → D, (PMF.pi μ σ).toReal * F.satFraction sem σ = F.expectedSatFractionPMF sem μ := by
  rw [expectedSatFractionPMF_def]
  exact sum_weight_mul_satFraction sem (fun σ => (PMF.pi μ σ).toReal) (PMF.sum_toReal (PMF.pi μ))
    (Constraint.satProbPMF sem μ) fun c hc => c.sum_pi_mul_eval sem μ (hnd c hc)

/-- **Exercise 7.21 over an arbitrary finite domain `D`** [O'Donnell, Exercise 7.21][ODonnell2014]:
deterministic conditional-expectations derandomizer for a finite-domain randomized assignment
`μ : V → PMF D`, instantiated via `ProductDerandomizer`. -/
noncomputable def CSP.derandomizePMF {V D : Type} [Fintype V] [Fintype D]
    (sem : Rel → List D → Bool) (μ : V → PMF D) (F : CSP Rel V) : V → D :=
  open Classical in
  let P : ProductDerandomizer V (fun _ => D) ℝ :=
    { choices := fun _ => (Finset.univ : Finset D).toList
      condExp := PMF.condExpect μ (fun σ => -F.satFraction sem σ) }
  P.derandomize (Finset.univ : Finset V).toList (fun v => (μ v).support_nonempty.choose)

/-- **Exercise 7.21 (general finite domain `D`)** [O'Donnell, Exercise 7.21][ODonnell2014]:
derandomizing a finite-domain randomized assignment `μ : V → PMF D` via conditional expectations
outputs a deterministic assignment of value at least `F.expectedSatFractionPMF sem μ`. -/
theorem CSP.expectedSatFractionPMF_le_satFraction_derandomizePMF {V D : Type}
    [Fintype V] [Fintype D] (sem : Rel → List D → Bool) (μ : V → PMF D) {F : CSP Rel V}
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    F.expectedSatFractionPMF sem μ ≤ F.satFraction sem (F.derandomizePMF sem μ) := by
  classical
  let P : ProductDerandomizer V (fun _ => D) ℝ :=
    { choices := fun _ => (Finset.univ : Finset D).toList
      condExp := PMF.condExpect μ (fun σ => -F.satFraction sem σ) }
  have hspec := P.derandomize_spec μ (fun σ => -F.satFraction sem σ) (toReal := id)
    monotone_id (fun _ _ => rfl) (fun _ a _ => Finset.mem_toList.2 (Finset.mem_univ a))
    (Finset.univ : Finset V).toList (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (fun v => (μ v).support_nonempty.choose)
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hspec
  rw [← F.sum_pi_mul_satFraction sem μ hnd]
  exact hspec

private theorem satProbPMF_pmap [Fintype D] (sem : Rel → List D → Bool) (μ : V → PMF D)
    {W : Type*} (f : W → V) (c : Constraint Rel W) :
    c.satProbPMF sem (fun w => μ (f w)) =
      (Constraint.mk c.rel (c.scope.map f)).satProbPMF sem μ := by
  have hlen : (c.scope.map f).length = c.scope.length := List.length_map f
  have hsp : ∀ (n : ℕ) (hn : n = c.scope.length) (l : List V) (hl : l.length = n)
      (hget : ∀ j : Fin n, l[j.val]'(hl.symm ▸ j.isLt) = f (c.scope[j.val]'(hn.symm ▸ j.isLt))),
      ∑ a : Fin n → D, (∏ j, (μ (l[j.val]'(hl.symm ▸ j.isLt)) (a j)).toReal) *
          (if sem c.rel (List.ofFn a) then 1 else 0) =
        c.satProbPMF sem (fun w => μ (f w)) := by
    rintro _ rfl l hl hget
    rw [Constraint.satProbPMF]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (· * _) (Finset.prod_congr rfl fun j _ => by simp [hget j])
  exact (hsp (c.scope.map f).length hlen (c.scope.map f) rfl fun j => by simp).symm

/-- **Exercise 7.20(a) over the occurring variables** [O'Donnell, Exercise 7.20(a)][ODonnell2014]:
sampling `σ` independently from `μ` on the finite set `F.vars.toFinset` of occurring variables and
extending it to an ordinary assignment `ext σ : V → D` (any extension agreeing with `σ` on
`F.vars.toFinset`) achieves `F.expectedSatFractionPMF sem μ` in expectation whenever every
constraint scope consists of distinct variables. -/
theorem CSP.sum_pi_vars_mul_satFraction [DecidableEq V] [Fintype D]
    (sem : Rel → List D → Bool) (μ : V → PMF D) {F : CSP Rel V}
    (hnd : ∀ c ∈ F, c.scope.Nodup) (ext : (F.vars.toFinset → D) → V → D)
    (hext : ∀ σ (w : F.vars.toFinset), ext σ w.val = σ w) :
    ∑ σ : F.vars.toFinset → D, (PMF.pi (fun w : F.vars.toFinset => μ w.val) σ).toReal *
      F.satFraction sem (ext σ) = F.expectedSatFractionPMF sem μ := by
  let W := F.vars.toFinset
  let liftC : {c : Constraint Rel V // c ∈ F} → Constraint Rel W := fun ⟨c, hc⟩ =>
    ⟨c.rel, c.scope.pmap (fun v hv => ⟨v, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, hv⟩)⟩)
      (fun _ hv => hv)⟩
  let F' : CSP Rel W := F.attach.map liftC
  have hmapC (x : {c : Constraint Rel V // c ∈ F}) :
      Constraint.mk (liftC x).rel ((liftC x).scope.map Subtype.val) = x.val := by
    cases x with
    | mk c hc => simp [liftC]
  have hnd' : ∀ c' ∈ F', c'.scope.Nodup := by
    rintro c' hc'
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hc'
    have hsc : (liftC x).scope.map Subtype.val = x.val.scope := congrArg Constraint.scope (hmapC x)
    exact List.Nodup.of_map Subtype.val (hsc ▸ hnd x.val x.property)
  have hexp : F'.expectedSatFractionPMF sem (fun w : W => μ w.val) =
      F.expectedSatFractionPMF sem μ := by
    simp only [expectedSatFractionPMF, F', List.length_map, List.length_attach, List.map_map]
    congr 2
    refine congrArg List.sum (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hi' : i < F.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
    rw [satProbPMF_pmap sem μ Subtype.val (liftC ⟨F[i]'hi', List.getElem_mem hi'⟩)]
    exact congrArg (1 - Constraint.satProbPMF sem μ ·) (hmapC ⟨F[i]'hi', List.getElem_mem hi'⟩)
  have hsf (σ : W → D) : F.satFraction sem (ext σ) = F'.satFraction sem σ := by
    simp only [satFraction_def, F', List.length_map, List.length_attach, List.countP_map]
    congr 2
    rw [← List.countP_attach (l := F)]
    refine congrArg Nat.cast (List.countP_congr fun (x : {c : Constraint Rel V // c ∈ F}) _ => ?_)
    simp only [Function.comp_apply, Constraint.eval, ← congrArg Constraint.scope (hmapC x),
      List.map_map, show (liftC x).rel = x.val.rel from rfl]
    rw [List.map_congr_left (f := ext σ ∘ Subtype.val) (g := σ) fun w _ => hext σ w]
  rw [← hexp, ← F'.sum_pi_mul_satFraction sem (fun w : W => μ w.val) hnd']
  exact Finset.sum_congr rfl fun σ _ => by rw [hsf σ]

/-- For any finite-domain randomized assignment `μ : V → PMF D` on a distinct-variable CSP
instance over an arbitrary variable type `V`, `F.expectedSatFractionPMF sem μ ≤ F.optVal sem`
[O'Donnell, Exercise 7.20(a)][ODonnell2014]. -/
theorem CSP.expectedSatFractionPMF_le_optVal [Fintype D]
    (sem : Rel → List D → Bool) (μ : V → PMF D) {F : CSP Rel V}
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    F.expectedSatFractionPMF sem μ ≤ F.optVal sem := by
  classical
  let W := F.vars.toFinset
  have hAssign (σ : W → D) : ∃ τ : V → D, ∀ w : W, τ w.val = σ w := by
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      obtain ⟨d₀, _⟩ := (μ v₀).support_nonempty
      exact ⟨fun v => if h : v ∈ W then σ ⟨v, h⟩ else d₀, fun w => by simp⟩
    · exact ⟨fun v => (hV ⟨v⟩).elim, fun w => (hV ⟨w.val⟩).elim⟩
  rw [← F.sum_pi_vars_mul_satFraction sem μ hnd (fun σ => (hAssign σ).choose)
    fun σ => (hAssign σ).choose_spec]
  calc ∑ σ : W → D, (PMF.pi (fun w : W => μ w.val) σ).toReal *
        F.satFraction sem (hAssign σ).choose
      ≤ ∑ σ : W → D, (PMF.pi (fun w : W => μ w.val) σ).toReal * F.optVal sem :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (F.satFraction_le_optVal sem _) ENNReal.toReal_nonneg
    _ = F.optVal sem := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- **Exercise 7.20(a) optimality inequality** [O'Donnell, Exercise 7.20(a)][ODonnell2014]:
for any randomized assignment `g : V → ℝ` in `[-1, 1]` and any CSP instance `F` with
distinct-variable scopes, `Val_𝒫(g) ≤ Opt(𝒫)` (derived from `expectedSatFractionPMF_le_optVal` via
`meanPMF`). -/
theorem CSP.expectedSatFraction_le_optVal (sem : Rel → List Bool → Bool)
    {g : V → ℝ} (hg : ∀ v, |g v| ≤ 1) {F : CSP Rel V} (hnd : ∀ c ∈ F, c.scope.Nodup) :
    F.expectedSatFraction sem g ≤ F.optVal sem := by
  rw [← F.expectedSatFractionPMF_meanPMF sem hg]
  exact F.expectedSatFractionPMF_le_optVal sem (fun v => meanPMF (g v) (hg v)) hnd

/-- Every well-formed finite-language CSP instance with distinct-variable scopes has optimum value
at least `ν = min_{R} ψ̂_R(∅)` [O'Donnell, Exercise 7.20(d)][ODonnell2014]. -/
theorem CSP.minEmptyFourierCoeff_le_optVal [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) {F : CSP Rel V}
    (hwf : F.WellFormed arity) (hnd : ∀ c ∈ F, c.scope.Nodup) :
    minEmptyFourierCoeff arity sem ≤ F.optVal sem :=
  (minEmptyFourierCoeff_le_expectedSatFraction_zero arity sem hwf).trans
    (expectedSatFraction_le_optVal sem (fun _ => by norm_num) hnd)

/-- Every Max-E3-Sat instance with distinct-variable clauses has optimum value at least `7 / 8`
[O'Donnell, Exercise 7.20(b)][ODonnell2014]. -/
theorem CSP.seven_eighths_le_optVal_clauseSem {F : CSP (List Bool) V}
    (h3 : ∀ c ∈ F, c.rel.length = 3 ∧ c.scope.length = 3) (hnd : ∀ c ∈ F, c.scope.Nodup) :
    7 / 8 ≤ F.optVal MaxCSP.clauseSem :=
  (seven_eighths_le_expectedSatFraction_clauseSem_zero h3).trans
    (expectedSatFraction_le_optVal MaxCSP.clauseSem (fun _ => by norm_num) hnd)

/-- Every linear-equation CSP instance with nonempty distinct-variable scopes (including Max-3-Lin)
has optimum value at least `1 / 2` [O'Donnell, Exercise 7.20(b)][ODonnell2014]. -/
theorem CSP.half_le_optVal_paritySem {F : CSP Bool V}
    (hne : ∀ c ∈ F, c.scope ≠ []) (hnd : ∀ c ∈ F, c.scope.Nodup) :
    1 / 2 ≤ F.optVal paritySem :=
  (half_le_expectedSatFraction_paritySem_zero hne).trans
    (expectedSatFraction_le_optVal paritySem (fun _ => by norm_num) hnd)

end FiniteDomain

end Cslib.Logic.PL
