/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.PolyTime.CSP.Derandomize
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `(α, β)`-approximation, `(α, β)`-distinguishing, and `(1, 1)`-search-to-decision for Max-CSP

Formalizes [O'Donnell, Definition 7.31 (p. 188) and Exercises 7.10 (p. 196) and 7.20 (pp. 198–199)]
[ODonnell2014] for `Max-CSP(Ψ)` on `Cslib.Logic.PL.CSP` with multi-tape Turing polynomial-time
certificates (`ComputableInPolyTime`):

1. **Definition 7.31 (Approximation and distinguishing algorithms for `Max-CSP(Ψ)`):**
   `IsApproxAlg` packages deterministic polynomial-time `(α, β)`-approximation algorithms outputting
   explicit variable assignments `List (ℕ × D)` over an arbitrary domain `D`;
   `IsExpectedApprox` is the expected-value guarantee `expectedVal ≥ α` for a family of output
   distributions `PMF (ℕ → D)`;
   `IsDistinguishAlg` packages polynomial-time `(α, β)`-distinguishing algorithms (bridged to
   `PromiseP` via `GapCSP`).
2. **Exercise 7.10(a) (`(α, β)`-approximation implies `(α, β)`-distinguishing):**
   `distinguishOfApprox` evaluates the assignment produced by an `(α, β)`-approximation algorithm
   and checks whether its satisfaction fraction is at least `α`. For every rational `α ≤ 1`
   (including exact `α = β`), `isDistinguishAlg_distinguishOfApprox` yields a polynomial-time
   `(α, β)`-distinguishing algorithm; `exists_isDistinguishAlg_of_isApproxAlg` covers any strict
   real gap `α' < α`.
3. **Exercise 7.10(b) (`(1, 1)`-distinguishing implies `(1, 1)`-approximation under restriction
   closure):**
   For any `RestrictionSystem` closed under single-variable restrictions to nonconstant predicates,
   `searchOfDistinguish` iteratively fixes each variable `v ∈ F.distinctVars` by querying a
   `(1, 1)`-distinguisher on each restricted subinstance (`isApproxAlg_one_searchOfDistinguish`).
   `clauseRestrictionSystem` instantiates this on `Max-k-Sat` (in particular Max-3-Sat).
4. **Exercise 7.20 (Randomized CSP assignments and uniform `(ν, β)`-approximation):**
   `assignPMF` converts any per-variable randomized assignment `μ : ℕ → PMF D` into a distribution
   over ordinary assignments with matching expected value
   (`expectedVal_assignPMF_eq_expectedSatFractionPMF`, Exercise 7.20(a)), yielding
   `IsExpectedApprox` guarantees and deterministic polynomial-time `IsApproxAlg` certificates for
   Max-E3-Sat (`7 / 8`), Max-3-Lin (`1 / 2`), and arbitrary finite Boolean `Max-CSP(Ψ)` at
   `ν = minEmptyFourierCoeff arity sem` (`derandomizeUniformCSP`, Exercise 7.20(b),(d)).

## Scope

All polynomial-time statements are about deterministic multi-tape Turing machines. Randomized
algorithms are modelled only distributionally: `IsExpectedApprox` constrains output distributions
and has no notion of random coins or running time, so it carries no efficiency content. The
polynomial-time content of Exercise 7.20 is the deterministic derandomizations, and randomized
distinguishing algorithms (Exercise 7.10 for randomized approximation algorithms) are not
formalized.

## Main definitions

* `Cslib.Complexity.CSP.encSemInput`, `Cslib.Complexity.CSP.lookupAssign`: relation-input
  encoding and assignment lookup (reusing `Cslib.Complexity.CSP.encAssign`).
* `Cslib.Complexity.CSP.expectedVal`, `Cslib.Complexity.CSP.assignPMF`: expected value of a
  distribution over assignments and independent sampling over `F.vars.toFinset`.
* `Cslib.Complexity.CSP.IsApproxAlg`, `Cslib.Complexity.CSP.IsExpectedApprox`,
  `Cslib.Complexity.CSP.IsDistinguishAlg`, `Cslib.Complexity.CSP.GapCSP`: Definition 7.31 and
  Exercise 7.10(a) interfaces.
* `Cslib.Complexity.CSP.distinguishOfApprox`: Exercise 7.10(a) reduction from approximation to
  distinguishing.
* `Cslib.Complexity.CSP.RestrictOutcome`, `Cslib.Complexity.CSP.RestrictionSystem`,
  `Cslib.Complexity.CSP.searchOfDistinguish`, `Cslib.Complexity.CSP.clauseRestrictionSystem`:
  Exercise 7.10(b) self-reduction and its `Max-k-Sat` / Max-3-Sat instantiation.
* `Cslib.Complexity.CSP.derandomizeUniformCSP`: deterministic polynomial-time `(ν, β)`-approximation
  for arbitrary finite Boolean `Max-CSP(Ψ)`.

## Main results

* `Cslib.Complexity.CSP.isDistinguishAlg_distinguishOfApprox`,
  `Cslib.Complexity.CSP.exists_isDistinguishAlg_of_isApproxAlg`: Exercise 7.10(a).
* `Cslib.Complexity.CSP.isApproxAlg_one_searchOfDistinguish`,
  `Cslib.Complexity.CSP.exists_isApproxAlg_one_maxKSat_of_distinguish`: Exercise 7.10(b).
* `Cslib.Complexity.CSP.isExpectedApprox_of_randomizedAssignment`,
  `Cslib.Complexity.CSP.isExpectedApprox_uniform_minEmptyFourierCoeff`,
  `Cslib.Complexity.CSP.isApproxAlg_derandomizeUniformCSP`: Exercise 7.20(a),(b),(d).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.3 (Definition 7.31, p. 188) and §7.5
  (Exercises 7.10, p. 196 and 7.20, pp. 198–199)][ODonnell2014]
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Computability Cslib.BitString Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

section Definitions

variable {Rel D : Type}

/-- Framed pair encoding of a relation tag paired with an argument tuple `(r, vs)` for
evaluating constraint semantics `sem : Rel → List D → Bool`. -/
abbrev encSemInput (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool) :
    Rel × List D ↪ List Bool :=
  encProd encRel (encList encD)

/-- Read a variable's value from an association list `asgn : List (ℕ × D)`, defaulting to `d₀` for
unlisted variables. -/
@[expose] def lookupAssign (d₀ : D) (asgn : List (ℕ × D)) (v : ℕ) : D :=
  (asgn.lookup v).getD d₀

/-- Expected CSP satisfaction fraction of a probability distribution `μ : PMF (ℕ → D)` over
assignments. -/
noncomputable def expectedVal (sem : Rel → List D → Bool) (F : CSP Rel ℕ)
    (μ : PMF (ℕ → D)) : ℝ :=
  ∑' σ, (μ σ).toReal * F.satFraction sem σ

/-- Unfolding lemma for `expectedVal`: the `μ`-weighted series of satisfaction fractions. -/
theorem expectedVal_def (sem : Rel → List D → Bool) (F : CSP Rel ℕ) (μ : PMF (ℕ → D)) :
    expectedVal sem F μ = ∑' σ, (μ σ).toReal * F.satFraction sem σ := by
  unfold expectedVal
  rfl

/-- Summability of the weighted satisfaction-fraction series defining `expectedVal`. -/
theorem summable_expectedVal (sem : Rel → List D → Bool) (F : CSP Rel ℕ) (μ : PMF (ℕ → D)) :
    Summable fun σ => (μ σ).toReal * F.satFraction sem σ :=
  Summable.of_nonneg_of_le
    (fun σ => mul_nonneg ENNReal.toReal_nonneg (F.satFraction_mem_Icc sem σ).1)
    (fun σ => mul_le_of_le_one_right ENNReal.toReal_nonneg (F.satFraction_mem_Icc sem σ).2)
    (PMF.summable_toReal μ)

/-- The expected satisfaction fraction of any assignment distribution is nonnegative. -/
theorem expectedVal_nonneg (sem : Rel → List D → Bool) (F : CSP Rel ℕ) (μ : PMF (ℕ → D)) :
    0 ≤ expectedVal sem F μ :=
  tsum_nonneg fun σ => mul_nonneg ENNReal.toReal_nonneg (F.satFraction_mem_Icc sem σ).1

/-- The expected satisfaction fraction of a point mass is that assignment's satisfaction
fraction. -/
theorem expectedVal_pure (sem : Rel → List D → Bool) (F : CSP Rel ℕ) (σ : ℕ → D) :
    expectedVal sem F (PMF.pure σ) = F.satFraction sem σ := by
  classical
  rw [expectedVal_def, tsum_eq_single σ]
  · simp [PMF.pure_apply]
  · intro τ hτ
    simp [PMF.pure_apply, hτ]

/-- The expected satisfaction fraction of any assignment distribution is at most the optimum. -/
theorem expectedVal_le_optVal (sem : Rel → List D → Bool) (F : CSP Rel ℕ)
    (μ : PMF (ℕ → D)) :
    expectedVal sem F μ ≤ F.optVal sem := by
  calc expectedVal sem F μ
      ≤ ∑' σ, (μ σ).toReal * F.optVal sem :=
        (summable_expectedVal sem F μ).tsum_le_tsum
          (fun σ => mul_le_mul_of_nonneg_left (F.satFraction_le_optVal sem σ)
            ENNReal.toReal_nonneg)
          ((PMF.summable_toReal μ).mul_right _)
    _ = (∑' σ, (μ σ).toReal) * F.optVal sem := tsum_mul_right
    _ = F.optVal sem := by rw [PMF.tsum_toReal, one_mul]

/-- **Definition 7.31 (Deterministic polynomial-time `(α, β)`-approximation algorithm for
`Max-CSP(Ψ)`)** [O'Donnell, Definition 7.31, p. 188][ODonnell2014]: `A` runs in polynomial time
and, on every admissible instance `F` (`P F`) with `F.optVal sem ≥ β`, outputs an assignment of
value at least `α`. -/
structure IsApproxAlg (sem : Rel → List D → Bool) (encRel : Rel ↪ List Bool)
    (encD : D ↪ List Bool) (d₀ : D) (P : CSP Rel ℕ → Prop) (α β : ℝ)
    (A : CSP Rel ℕ → List (ℕ × D)) : Prop where
  polyTime : ComputableInPolyTime A (encCSP encRel encNat) (encAssign encD)
  approx : ∀ F, P F → β ≤ F.optVal sem → α ≤ F.satFraction sem (lookupAssign d₀ (A F))

/-- **Expected `(α, β)`-approximation guarantee for a family of assignment distributions**
(the value condition of [O'Donnell, Definition 7.31, p. 188][ODonnell2014] for randomized
algorithms): on every admissible instance `F` (`P F`) with `F.optVal sem ≥ β`, the distribution
`A F : PMF (ℕ → D)` has expected satisfaction fraction at least `α`. This is a predicate on output
distributions only: it does not model a randomized algorithm, its random coins, or any running-time
cost, so it carries no efficiency content. The polynomial-time content of Exercise 7.20 is carried
by the deterministic `IsApproxAlg` derandomizations. -/
structure IsExpectedApprox (sem : Rel → List D → Bool) (P : CSP Rel ℕ → Prop)
    (α β : ℝ) (A : CSP Rel ℕ → PMF (ℕ → D)) : Prop where
  approx : ∀ F, P F → β ≤ F.optVal sem → α ≤ expectedVal sem F (A F)

/-- Every deterministic `(α, β)`-approximation algorithm yields point-mass output distributions
satisfying the expected `(α, β)`-approximation guarantee `IsExpectedApprox`. -/
theorem IsApproxAlg.toExpectedApprox {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {d₀ : D} {P : CSP Rel ℕ → Prop} {α β : ℝ}
    {A : CSP Rel ℕ → List (ℕ × D)} (hA : IsApproxAlg sem encRel encD d₀ P α β A) :
    IsExpectedApprox sem P α β (fun F => PMF.pure (lookupAssign d₀ (A F))) :=
  ⟨fun F hP hβ => by
    rw [expectedVal_pure]
    exact hA.approx F hP hβ⟩

/-- **Exercise 7.10(a) (Polynomial-time `(α, β)`-distinguishing algorithm for `Max-CSP(Ψ)`)**
[O'Donnell, Exercise 7.10(a), p. 196][ODonnell2014]: `dec` runs in polynomial time, outputs `true`
on every admissible instance with `F.optVal sem ≥ β`, and outputs `false` on every admissible
instance with `F.optVal sem < α`. -/
structure IsDistinguishAlg (sem : Rel → List D → Bool) (encRel : Rel ↪ List Bool)
    (P : CSP Rel ℕ → Prop) (α β : ℝ) (dec : CSP Rel ℕ → Bool) : Prop where
  polyTime : ComputableInPolyTime dec (encCSP encRel encNat) encBool
  yes : ∀ F, P F → β ≤ F.optVal sem → dec F = true
  no : ∀ F, P F → F.optVal sem < α → dec F = false

/-- The `(β, α)` promise problem for admissible `Max-CSP(Ψ)` instances: yes-instances satisfy
`β ≤ F.optVal sem` and no-instances satisfy `F.optVal sem < α`. Unlike `PromiseProblem.gapMax`,
the no-side threshold is strict and instances are restricted by an admissibility predicate `P`. -/
@[expose] def GapCSP (sem : Rel → List D → Bool) (P : CSP Rel ℕ → Prop) (β α : ℝ)
    (hαβ : α ≤ β) : PromiseProblem (CSP Rel ℕ) where
  yes := {F | P F ∧ β ≤ F.optVal sem}
  no := {F | P F ∧ F.optVal sem < α}
  disjoint := Set.disjoint_left.2 fun _ hY hN => by linarith [hY.2, hN.2]

/-- Yes-instances of `GapCSP sem P β α` are the admissible instances of optimum at least `β`. -/
@[simp] theorem mem_yes_GapCSP {sem : Rel → List D → Bool} {P : CSP Rel ℕ → Prop} {β α : ℝ}
    {hαβ : α ≤ β} {F : CSP Rel ℕ} :
    F ∈ (GapCSP sem P β α hαβ).yes ↔ P F ∧ β ≤ F.optVal sem :=
  Iff.rfl

/-- No-instances of `GapCSP sem P β α` are the admissible instances of optimum below `α`. -/
@[simp] theorem mem_no_GapCSP {sem : Rel → List D → Bool} {P : CSP Rel ℕ → Prop} {β α : ℝ}
    {hαβ : α ≤ β} {F : CSP Rel ℕ} :
    F ∈ (GapCSP sem P β α hαβ).no ↔ P F ∧ F.optVal sem < α :=
  Iff.rfl

/-- Every polynomial-time `(α, β)`-distinguishing algorithm places `GapCSP sem P β α` in
`PromiseP`. -/
theorem IsDistinguishAlg.mem_PromiseP {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {P : CSP Rel ℕ → Prop} {α β : ℝ} {dec : CSP Rel ℕ → Bool} (hαβ : α ≤ β)
    (hdec : IsDistinguishAlg sem encRel P α β dec) :
    GapCSP sem P β α hαβ ∈ PromiseP (encCSP encRel encNat) :=
  mem_PromiseP_iff.2 ⟨dec, hdec.polyTime, fun F hY => hdec.yes F hY.1 hY.2,
    fun F hN => hdec.no F hN.1 hN.2⟩

end Definitions

/-! ### Exercise 7.10(a): `(α, β)`-approximation implies `(α, β)`-distinguishing -/

section ApproxToDistinguish

variable {Rel D : Type}

/-- Number of constraints of `F` satisfied by the association-list assignment `asgn` (with default
`d₀`). -/
@[expose] def satCount (sem : Rel → List D → Bool) (d₀ : D) (F : CSP Rel ℕ)
    (asgn : List (ℕ × D)) : ℕ :=
  F.countP fun c => c.eval sem (lookupAssign d₀ asgn)

/-- On a nonempty instance, the satisfaction fraction of an association-list assignment is its
satisfied-constraint count divided by the number of constraints. -/
theorem satFraction_eq_satCount_div (sem : Rel → List D → Bool) (d₀ : D) {F : CSP Rel ℕ}
    (hF : F ≠ []) (asgn : List (ℕ × D)) :
    F.satFraction sem (lookupAssign d₀ asgn) = (satCount sem d₀ F asgn : ℝ) / F.length :=
  F.satFraction_of_ne_nil sem (lookupAssign d₀ asgn) hF

/-- `satCount` is polynomial-time computable from a polynomial-time predicate semantics. -/
theorem computableInPolyTime_satCount (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (sem : Rel → List D → Bool) (d₀ : D)
    (hsem : ComputableInPolyTime (fun p : Rel × List D => sem p.1 p.2)
      (encSemInput encRel encD) encBool) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × List (ℕ × D) => satCount sem d₀ p.1 p.2)
      (encProd (encCSP encRel encNat) (encAssign encD)) encNat := by
  have heval : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (ℕ × D)) × Constraint Rel ℕ =>
        p.2.eval sem (lookupAssign d₀ p.1.2))
      (encProd (encProd (encCSP encRel encNat) (encAssign encD)) (encConstraint encRel encNat))
      encBool := by
    have hvals : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List (ℕ × D)) × Constraint Rel ℕ =>
          p.2.scope.map (lookupAssign d₀ p.1.2))
        (encProd (encProd (encCSP encRel encNat) (encAssign encD)) (encConstraint encRel encNat))
        (encList encD) := by
      unfold lookupAssign
      polytime
    unfold Constraint.eval
    polytime
  have hcount := countPWith heval
    (id' (encIn := encProd (encCSP encRel encNat) (encAssign encD)))
    (fst (encCSP encRel encNat) (encAssign encD))
  exact unary_to_binary.comp hcount

/-- **Exercise 7.10(a) distinguisher from an approximation algorithm**: runs `A F` and checks
whether its satisfaction fraction is at least the rational threshold `α ≥ 0` (using cross-multiplied
natural arithmetic `α.num.toNat * F.length ≤ α.den * satCount`). -/
@[expose] def distinguishOfApprox (sem : Rel → List D → Bool) (d₀ : D)
    (A : CSP Rel ℕ → List (ℕ × D)) (α : ℚ) (F : CSP Rel ℕ) : Bool :=
  decide (α.num.toNat * F.length ≤ α.den * satCount sem d₀ F (A F))

/-- `distinguishOfApprox` is polynomial-time computable whenever `A` and the predicate semantics
are. -/
theorem computableInPolyTime_distinguishOfApprox (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (sem : Rel → List D → Bool) (d₀ : D) {A : CSP Rel ℕ → List (ℕ × D)} (α : ℚ)
    (hsem : ComputableInPolyTime (fun p : Rel × List D => sem p.1 p.2)
      (encSemInput encRel encD) encBool)
    (hA : ComputableInPolyTime A (encCSP encRel encNat) (encAssign encD)) :
    ComputableInPolyTime (distinguishOfApprox sem d₀ A α)
      (encCSP encRel encNat) encBool := by
  have hlen : ComputableInPolyTime (fun F : CSP Rel ℕ => F.length)
      (encCSP encRel encNat) encNat := length_list_binary _
  have hsat : ComputableInPolyTime (fun F : CSP Rel ℕ => satCount sem d₀ F (A F))
      (encCSP encRel encNat) encNat :=
    (computableInPolyTime_satCount encRel encD sem d₀ hsem).comp (id'.prod hA)
  unfold distinguishOfApprox
  polytime

/-- **Exercise 7.10(a) (Exact rational `(α, β)`-approximation implies `(α, β)`-distinguishing)**
[O'Donnell, Exercise 7.10(a), p. 196][ODonnell2014]: for every rational `α ≤ 1` and real `β`,
if `A` is a polynomial-time `(α, β)`-approximation algorithm for `Max-CSP(Ψ)` (over any
domain `D`), then `distinguishOfApprox sem d₀ A α` is a polynomial-time `(α, β)`-distinguishing
algorithm (covering both `α < β` and the exact threshold case `α = β`). -/
theorem isDistinguishAlg_distinguishOfApprox {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {d₀ : D} {P : CSP Rel ℕ → Prop}
    {α : ℚ} {β : ℝ} {A : CSP Rel ℕ → List (ℕ × D)} (hα1 : α ≤ 1)
    (hsem : ComputableInPolyTime (fun p : Rel × List D => sem p.1 p.2)
      (encSemInput encRel encD) encBool)
    (hA : IsApproxAlg sem encRel encD d₀ P (α : ℝ) β A) :
    IsDistinguishAlg sem encRel P (α : ℝ) β (distinguishOfApprox sem d₀ A α) := by
  have : Nonempty D := ⟨d₀⟩
  have hden : (0 : ℝ) < α.den := Nat.cast_pos.2 α.pos
  have hαeq (hα0 : 0 ≤ α) : (α : ℝ) = (α.num.toNat : ℝ) / α.den := by
    have hnum : (α.num.toNat : ℝ) = (α.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hα0)
    rw [hnum, Rat.cast_def]
  refine ⟨computableInPolyTime_distinguishOfApprox encRel encD sem d₀ α hsem hA.polyTime,
    fun F hP hβ => ?_, fun F hP hlt => ?_⟩
  · unfold distinguishOfApprox
    refine decide_eq_true ?_
    rcases lt_or_ge α 0 with hα0 | hα0
    · simp [Int.toNat_eq_zero.2 (Rat.num_neg.2 hα0).le]
    rcases F with _ | ⟨c, tl⟩
    · simp
    · have hne : c :: tl ≠ [] := List.cons_ne_nil _ _
      have hlen : (0 : ℝ) < (c :: tl).length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
      have hval := hA.approx (c :: tl) hP hβ
      rw [satFraction_eq_satCount_div sem d₀ hne, hαeq hα0, div_le_div_iff₀ hden hlen,
        mul_comm (satCount sem d₀ (c :: tl) (A (c :: tl)) : ℝ)] at hval
      exact_mod_cast hval
  · have hα0 : 0 ≤ α := by
      have h0 : (0 : ℝ) ≤ α := (CSP.optVal_mem_Icc sem F).1.trans hlt.le
      exact_mod_cast h0
    unfold distinguishOfApprox
    refine decide_eq_false fun hle => ?_
    rcases F with _ | ⟨c, tl⟩
    · rw [CSP.optVal_nil] at hlt
      exact not_lt.2 (by exact_mod_cast hα1 : (α : ℝ) ≤ 1) hlt
    · have hne : c :: tl ≠ [] := List.cons_ne_nil _ _
      have hlen : (0 : ℝ) < (c :: tl).length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
      have hopt := CSP.satFraction_le_optVal sem (lookupAssign d₀ (A (c :: tl))) (c :: tl)
      rw [satFraction_eq_satCount_div sem d₀ hne] at hopt
      have hleR : (α.num.toNat : ℝ) * (c :: tl).length ≤
          (α.den : ℝ) * satCount sem d₀ (c :: tl) (A (c :: tl)) := by
        exact_mod_cast hle
      have hdiv : (α : ℝ) ≤ (satCount sem d₀ (c :: tl) (A (c :: tl)) : ℝ) / (c :: tl).length := by
        rw [hαeq hα0, div_le_div_iff₀ hden hlen]
        linarith
      linarith

/-- **Exercise 7.10(a) (Arbitrary real gap form)**: for any real thresholds `α' < α`, a
polynomial-time `(α, β)`-approximation algorithm implies a polynomial-time `(α', β)`-distinguishing
algorithm (and `GapCSP sem P β α' ∈ PromiseP`). When `α > 1` no admissible instance has optimum at
least `β`, and the constant-`false` decider suffices. -/
theorem exists_isDistinguishAlg_of_isApproxAlg {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {d₀ : D} {P : CSP Rel ℕ → Prop}
    {α' α β : ℝ} {A : CSP Rel ℕ → List (ℕ × D)} (hα'α : α' < α)
    (hsem : ComputableInPolyTime (fun p : Rel × List D => sem p.1 p.2)
      (encSemInput encRel encD) encBool)
    (hA : IsApproxAlg sem encRel encD d₀ P α β A) :
    ∃ dec, IsDistinguishAlg sem encRel P α' β dec := by
  rcases lt_or_ge 1 α with hα1 | hα1
  · refine ⟨fun _ => false, const false, fun F hP hβ => absurd (hA.approx F hP hβ) ?_,
      fun _ _ _ => rfl⟩
    exact not_le.2 (lt_of_le_of_lt (F.satFraction_mem_Icc sem _).2 hα1)
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn hα'α
  have hq1 : q ≤ 1 := by exact_mod_cast (hhi.le.trans hα1 : (q : ℝ) ≤ 1)
  have hAq : IsApproxAlg sem encRel encD d₀ P (q : ℝ) β A :=
    ⟨hA.polyTime, fun F hP hβ => hhi.le.trans (hA.approx F hP hβ)⟩
  have hdec := isDistinguishAlg_distinguishOfApprox hq1 hsem hAq
  exact ⟨_, hdec.polyTime, hdec.yes, fun F hP hlt => hdec.no F hP (hlt.trans hlo)⟩

end ApproxToDistinguish

/-! ### Exercise 7.10(b): `(1, 1)`-distinguishing implies `(1, 1)`-approximation under
restrictions -/

section DistinguishToSearch

variable {Rel D : Type}

/-- Result of restricting a single constraint `c` by fixing one variable `v := d`. -/
inductive RestrictOutcome (Rel V : Type*) where
  /-- The restricted constraint is always satisfied. -/
  | tautology
  /-- The restricted constraint is never satisfied. -/
  | contradiction
  /-- The restricted constraint is equivalent to the residual constraint `c`. -/
  | reduced (c : Constraint Rel V)
  deriving DecidableEq

/-- Check whether a restriction outcome is `.contradiction`. -/
@[expose] def RestrictOutcome.isContradiction {Rel V : Type*} : RestrictOutcome Rel V → Bool
  | .contradiction => true
  | _ => false

/-- Extract the reduced constraint from a restriction outcome, dropping tautologies and
contradictions. -/
@[expose] def RestrictOutcome.toConstraint? {Rel V : Type*} :
    RestrictOutcome Rel V → Option (Constraint Rel V)
  | .reduced c => some c
  | _ => none

/-- Equivalence between `RestrictOutcome Rel V` and `Option (Option (Constraint Rel V))`, used to
derive its binary encoding. -/
@[expose] def RestrictOutcome.equivOption {Rel V : Type*} :
    RestrictOutcome Rel V ≃ Option (Option (Constraint Rel V)) where
  toFun
    | .contradiction => none
    | .tautology => some none
    | .reduced c => some (some c)
  invFun
    | none => .contradiction
    | some none => .tautology
    | some (some c) => .reduced c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | c <;> rfl

/-- Binary encoding of `RestrictOutcome Rel V` via `encSilentOption`. -/
@[expose] def encRestrictOutcome {V : Type} (encRel : Rel ↪ List Bool) (encV : V ↪ List Bool) :
    RestrictOutcome Rel V ↪ List Bool :=
  encOfEquiv RestrictOutcome.equivOption
    (encSilentOption (encSilentOption (encConstraint encRel encV)))

/-- Restrict every constraint of `F` by `v := d`, returning `none` if any constraint becomes a
contradiction and otherwise `some F'` with all tautologies removed. -/
@[expose] def restrictInstance (restrict : Constraint Rel ℕ → ℕ → D → RestrictOutcome Rel ℕ)
    (F : CSP Rel ℕ) (v : ℕ) (d : D) : Option (CSP Rel ℕ) :=
  let outs := F.map fun c => restrict c v d
  if outs.any RestrictOutcome.isContradiction then none
  else some (outs.filterMap RestrictOutcome.toConstraint?)

/-- Every constraint in `F'` returned by `restrictInstance` comes from a `.reduced` outcome of some
constraint in `F`. -/
theorem mem_restrictInstance_some {restrict : Constraint Rel ℕ → ℕ → D → RestrictOutcome Rel ℕ}
    {F F' : CSP Rel ℕ} {v : ℕ} {d : D}
    (hres : restrictInstance restrict F v d = some F') {c' : Constraint Rel ℕ} (hc' : c' ∈ F') :
    ∃ c ∈ F, restrict c v d = .reduced c' := by
  unfold restrictInstance at hres
  dsimp only at hres
  split_ifs at hres with hany
  rw [Option.some.injEq] at hres
  subst hres
  obtain ⟨o, ho, htc⟩ := List.mem_filterMap.1 hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ho
  cases hr : restrict c v d with
  | tautology => simp [hr, RestrictOutcome.toConstraint?] at htc
  | contradiction => simp [hr, RestrictOutcome.toConstraint?] at htc
  | reduced c'' =>
    simp only [hr, RestrictOutcome.toConstraint?, Option.some.injEq] at htc
    exact ⟨c, hc, htc ▸ hr⟩

private theorem computableInPolyTime_equivOption {V : Type} (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (RestrictOutcome.equivOption (Rel := Rel) (V := V))
      (encRestrictOutcome encRel encV)
      (encSilentOption (encSilentOption (encConstraint encRel encV))) :=
  (id' (encIn := encRestrictOutcome encRel encV)).of_enc_eq (fun _ => rfl)

private theorem computableInPolyTime_isContradiction {V : Type} (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (RestrictOutcome.isContradiction (Rel := Rel) (V := V))
      (encRestrictOutcome encRel encV) encBool := by
  have h1 : ComputableInPolyTime
      (fun x : RestrictOutcome Rel V => (RestrictOutcome.equivOption x).isNone)
      (encRestrictOutcome encRel encV) encBool :=
    (optionIsNone id').comp (computableInPolyTime_equivOption encRel encV)
  have heq : (fun x : RestrictOutcome Rel V => (RestrictOutcome.equivOption x).isNone) =
      RestrictOutcome.isContradiction := funext fun x => by cases x <;> rfl
  exact heq ▸ h1

private theorem computableInPolyTime_toConstraint? {V : Type} (encRel : Rel ↪ List Bool)
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (RestrictOutcome.toConstraint? (Rel := Rel) (V := V))
      (encRestrictOutcome encRel encV) (encSilentOption (encConstraint encRel encV)) := by
  have h1 : ComputableInPolyTime
      (fun x : RestrictOutcome Rel V => (RestrictOutcome.equivOption x).elim none fun y => y)
      (encRestrictOutcome encRel encV) (encSilentOption (encConstraint encRel encV)) :=
    (optionElimWithInput
      (body := fun (_ : Option (Option (Constraint Rel V))) (y : Option (Constraint Rel V)) => y)
      id' (const none) (snd _ _)).comp
      (computableInPolyTime_equivOption encRel encV)
  have heq : (fun x : RestrictOutcome Rel V =>
      (RestrictOutcome.equivOption x).elim none fun y => y) =
      RestrictOutcome.toConstraint? := funext fun x => by cases x <;> rfl
  exact heq ▸ h1

/-- Polynomial-time certificate for `restrictInstance` from a polynomial-time constraint-level
restriction operator. -/
theorem computableInPolyTime_restrictInstance (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    {restrict : Constraint Rel ℕ → ℕ → D → RestrictOutcome Rel ℕ}
    (hres : ComputableInPolyTime
      (fun ((c, v), d) => restrict c v d : (Constraint Rel ℕ × ℕ) × D → RestrictOutcome Rel ℕ)
      (encProd (encProd (encConstraint encRel encNat) encNat) encD)
      (encRestrictOutcome encRel encNat)) :
    ComputableInPolyTime
      (fun ((F, v), d) => restrictInstance restrict F v d :
        (CSP Rel ℕ × ℕ) × D → Option (CSP Rel ℕ))
      (encProd (encProd (encCSP encRel encNat) encNat) encD)
      (encSilentOption (encCSP encRel encNat)) := by
  have hic := computableInPolyTime_isContradiction encRel encNat
  have htc := computableInPolyTime_toConstraint? encRel encNat
  have htoList : ComputableInPolyTime
      (fun o : RestrictOutcome Rel ℕ => o.toConstraint?.toList)
      (encRestrictOutcome encRel encNat) (encCSP encRel encNat) := by
    have h1 := optionElimWithInput
      (body := fun (_ : RestrictOutcome Rel ℕ) (c : Constraint Rel ℕ) => [c])
      htc (const []) (by polytime)
    have heq : (fun o : RestrictOutcome Rel ℕ => o.toConstraint?.elim [] fun c => [c]) =
        fun o => o.toConstraint?.toList := funext fun o => by cases o.toConstraint? <;> rfl
    exact heq ▸ h1
  have houts : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × ℕ) × D => p.1.1.map fun c => restrict c p.1.2 p.2)
      (encProd (encProd (encCSP encRel encNat) encNat) encD)
      (encList (encRestrictOutcome encRel encNat)) := by
    polytime
  have hany : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × ℕ) × D =>
        (p.1.1.map fun c => restrict c p.1.2 p.2).any RestrictOutcome.isContradiction)
      (encProd (encProd (encCSP encRel encNat) encNat) encD) encBool :=
    (anyWith (hic.comp (snd _ _)) id' id').comp houts
  have hfm_list : ComputableInPolyTime
      (fun l : List (RestrictOutcome Rel ℕ) => l.filterMap RestrictOutcome.toConstraint?)
      (encList (encRestrictOutcome encRel encNat)) (encCSP encRel encNat) := by
    have hfl := flatMapWith (htoList.comp (snd _ _)) id' id'
    have heq : (fun l : List (RestrictOutcome Rel ℕ) =>
        l.flatMap fun o => o.toConstraint?.toList) =
        fun l => l.filterMap RestrictOutcome.toConstraint? := funext fun l => by
      induction l with
      | nil => rfl
      | cons o tl ih =>
        simp only [List.flatMap_cons, List.filterMap_cons, ih]
        cases o.toConstraint? <;> simp
    exact heq ▸ hfl
  unfold restrictInstance
  exact ComputableInPolyTime.ite hany (const none) ((optionSome _).comp (hfm_list.comp houts))

/-- A constraint language `(Rel, sem)` over a finite domain `D` that is closed under single-variable
restrictions to nonconstant predicates, with polynomial-time restriction operator
[O'Donnell, Exercise 7.10(b), p. 196][ODonnell2014]. -/
structure RestrictionSystem (Rel D : Type) (sem : Rel → List D → Bool)
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool) (P : CSP Rel ℕ → Prop) where
  /-- Exhaustive finite enumeration of the domain `D`. -/
  elems : List D
  /-- Fallback domain value used if the distinguisher rejects every branch. -/
  defaultVal : D
  /-- `elems` lists every domain value. -/
  mem_elems : ∀ d : D, d ∈ elems
  /-- Single-variable restriction operator on constraints. -/
  restrict : Constraint Rel ℕ → ℕ → D → RestrictOutcome Rel ℕ
  /-- The restriction operator is polynomial-time computable. -/
  restrict_polyTime : ComputableInPolyTime
    (fun ((c, v), d) => restrict c v d : (Constraint Rel ℕ × ℕ) × D → RestrictOutcome Rel ℕ)
    (encProd (encProd (encConstraint encRel encNat) encNat) encD)
    (encRestrictOutcome encRel encNat)
  /-- A tautology outcome is satisfied by every assignment with `σ v = d`. -/
  eval_tautology : ∀ c v d σ, σ v = d → restrict c v d = .tautology → c.eval sem σ = true
  /-- A contradiction outcome is falsified by every assignment with `σ v = d`. -/
  eval_contradiction : ∀ c v d σ, σ v = d → restrict c v d = .contradiction → c.eval sem σ = false
  /-- A reduced outcome agrees with the original constraint on assignments with `σ v = d`. -/
  eval_reduced : ∀ c v d c' σ, σ v = d → restrict c v d = .reduced c' →
    c'.eval sem σ = c.eval sem σ
  /-- A reduced constraint's scope is a sublist of the original scope that omits `v`. -/
  scope_sublist : ∀ c v d c', restrict c v d = .reduced c' →
    c'.scope.Sublist c.scope ∧ v ∉ c'.scope
  /-- The admissibility predicate `P` is closed under `restrictInstance`. -/
  closed_P : ∀ F v d F', P F → restrictInstance restrict F v d = some F' → P F'
  /-- Uniform upper bound on newly introduced relation-code lengths under restriction. -/
  relBound : ℕ
  /-- Restriction does not grow relation codes beyond `relBound`. -/
  rel_enc_le : ∀ c v d c', restrict c v d = .reduced c' →
    (encRel c'.rel).length ≤ max (encRel c.rel).length relBound

/-- Semantic characterization of `restrictInstance`: when `σ v = d`, `σ` satisfies `F` iff
`restrictInstance` returns `some F'` and `σ` satisfies `F'`. -/
theorem eval_iff_restrictInstance {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P)
    {F : CSP Rel ℕ} {v : ℕ} {d : D} {σ : ℕ → D} (hσv : σ v = d) :
    F.eval sem σ = true ↔
      ∃ F', restrictInstance R.restrict F v d = some F' ∧ F'.eval sem σ = true := by
  simp only [CSP.eval, List.all_eq_true]
  constructor
  · intro hsat
    have hno : (F.map fun c => R.restrict c v d).any RestrictOutcome.isContradiction = false := by
      rw [List.any_eq_false]
      intro o ho
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ho
      cases hres : R.restrict c v d with
      | tautology => simp [RestrictOutcome.isContradiction]
      | contradiction =>
        have h1 := hsat c hc
        have h0 := R.eval_contradiction c v d σ hσv hres
        simp [h0] at h1
      | reduced _ => simp [RestrictOutcome.isContradiction]
    have hres_eq : restrictInstance R.restrict F v d =
        some ((F.map fun c => R.restrict c v d).filterMap RestrictOutcome.toConstraint?) := by
      simp [restrictInstance, hno]
    refine ⟨_, hres_eq, fun c' hc' => ?_⟩
    obtain ⟨c, hc, hred⟩ := mem_restrictInstance_some hres_eq hc'
    rw [R.eval_reduced c v d c' σ hσv hred]
    exact hsat c hc
  · rintro ⟨F', hEq, hsat'⟩ c hc
    unfold restrictInstance at hEq
    dsimp only at hEq
    split_ifs at hEq with hany
    rw [Option.some.injEq] at hEq
    subst hEq
    cases hres : R.restrict c v d with
    | tautology => exact R.eval_tautology c v d σ hσv hres
    | contradiction =>
      exfalso
      exact hany (List.any_eq_true.2 ⟨.contradiction, List.mem_map.2 ⟨c, hc, hres⟩, rfl⟩)
    | reduced c' =>
      rw [← R.eval_reduced c v d c' σ hσv hres]
      exact hsat' c' (List.mem_filterMap.2 ⟨.reduced c', List.mem_map.2 ⟨c, hc, hres⟩, rfl⟩)

/-- Try each domain value in `ds` for variable `v`, returning the first `(d, F')` where restricting
`F` by `v := d` produces a subinstance `F'` accepted by `dec`. -/
@[expose] def findValidVal {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    (F : CSP Rel ℕ) (v : ℕ) : List D → Option (D × CSP Rel ℕ)
  | [] => none
  | d :: ds =>
    match restrictInstance R.restrict F v d with
    | some F' => if dec F' then some (d, F') else findValidVal R dec F v ds
    | none => findValidVal R dec F v ds

/-- One step of the Exercise 7.10(b) self-reduction on state `(F_cur, asgn)` and variable `v`. -/
@[expose] def searchStep {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    (st : CSP Rel ℕ × List (ℕ × D)) (v : ℕ) : CSP Rel ℕ × List (ℕ × D) :=
  match findValidVal R dec st.1 v R.elems with
  | some (d, F') => (F', (v, d) :: st.2)
  | none => (st.1, (v, R.defaultVal) :: st.2)

/-- **Exercise 7.10(b) self-reduction**: given a `(1, 1)`-distinguisher `dec` for a
restriction-closed `Max-CSP(Ψ)`, iteratively finds a satisfying assignment across `F.distinctVars`.
-/
@[expose] def searchOfDistinguish {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    (F : CSP Rel ℕ) : List (ℕ × D) :=
  (F.distinctVars.foldl (searchStep R dec) (F, [])).2

private theorem findValidVal_some {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    {F : CSP Rel ℕ} {v : ℕ} {ds : List D} {d : D} {F' : CSP Rel ℕ}
    (h : findValidVal R dec F v ds = some (d, F')) :
    d ∈ ds ∧ restrictInstance R.restrict F v d = some F' ∧ dec F' = true := by
  induction ds with
  | nil => simp [findValidVal] at h
  | cons a tl ih =>
    unfold findValidVal at h
    cases hr : restrictInstance R.restrict F v a with
    | none =>
      simp only [hr] at h
      obtain ⟨hmem, hres, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hmem, hres, hd⟩
    | some G =>
      simp only [hr] at h
      by_cases hG : dec G = true
      · simp only [hG, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨List.mem_cons_self, hr, hG⟩
      · simp only [hG, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hmem, hres, hd⟩ := ih h
        exact ⟨List.mem_cons_of_mem a hmem, hres, hd⟩

/-- `findValidVal` succeeds whenever some value in `ds` yields an accepted restriction. -/
private theorem findValidVal_isSome_of_exists {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    {F : CSP Rel ℕ} {v : ℕ} {ds : List D}
    (hex : ∃ d ∈ ds, ∃ F', restrictInstance R.restrict F v d = some F' ∧ dec F' = true) :
    (findValidVal R dec F v ds).isSome := by
  induction ds with
  | nil =>
    obtain ⟨_, h, _⟩ := hex
    cases h
  | cons a tl ih =>
    unfold findValidVal
    cases hr : restrictInstance R.restrict F v a with
    | none =>
      apply ih
      obtain ⟨d, hd, F', hres, hdec⟩ := hex
      rcases List.mem_cons.1 hd with rfl | htl
      · simp [hr] at hres
      · exact ⟨d, htl, F', hres, hdec⟩
    | some G =>
      by_cases hG : dec G = true
      · simp [hG]
      · simp only [hG, Bool.false_eq_true, ↓reduceIte]
        apply ih
        obtain ⟨d, hd, F', hres, hdec⟩ := hex
        rcases List.mem_cons.1 hd with rfl | htl
        · rw [hr, Option.some.injEq] at hres
          subst hres
          exact absurd hdec hG
        · exact ⟨d, htl, F', hres, hdec⟩

/-- `findValidVal` over a fixed value list is polynomial-time computable. -/
private theorem computableInPolyTime_findValidVal {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) {dec : CSP Rel ℕ → Bool}
    (hdec : ComputableInPolyTime dec (encCSP encRel encNat) encBool) (ds : List D) :
    ComputableInPolyTime (fun p : CSP Rel ℕ × ℕ => findValidVal R dec p.1 p.2 ds)
      (encProd (encCSP encRel encNat) encNat)
      (encSilentOption (encProd encD (encCSP encRel encNat))) := by
  have hri := computableInPolyTime_restrictInstance encRel encD R.restrict_polyTime
  induction ds with
  | nil => exact const none
  | cons d tl ih =>
    have hstep : ComputableInPolyTime
        (fun p : CSP Rel ℕ × ℕ => restrictInstance R.restrict p.1 p.2 d)
        (encProd (encCSP encRel encNat) encNat) (encSilentOption (encCSP encRel encNat)) := by
      polytime
    have hbranch : ComputableInPolyTime
        (fun q : (CSP Rel ℕ × ℕ) × CSP Rel ℕ =>
          if dec q.2 then some (d, q.2) else findValidVal R dec q.1.1 q.1.2 tl)
        (encProd (encProd (encCSP encRel encNat) encNat) (encCSP encRel encNat))
        (encSilentOption (encProd encD (encCSP encRel encNat))) := by
      polytime
    have helim := optionElimWithInput
      (body := fun (p : CSP Rel ℕ × ℕ) (F' : CSP Rel ℕ) =>
        if dec F' then some (d, F') else findValidVal R dec p.1 p.2 tl)
      hstep ih hbranch
    have heq : (fun p : CSP Rel ℕ × ℕ =>
        (restrictInstance R.restrict p.1 p.2 d).elim (findValidVal R dec p.1 p.2 tl)
          fun F' => if dec F' then some (d, F') else findValidVal R dec p.1 p.2 tl) =
        (fun p : CSP Rel ℕ × ℕ => findValidVal R dec p.1 p.2 (d :: tl)) :=
      funext fun p => by
        rw [findValidVal]
        cases restrictInstance R.restrict p.1 p.2 d <;> rfl
    exact heq ▸ helim

/-- One step of the self-reduction, `searchStep`, is polynomial-time computable. -/
private theorem computableInPolyTime_searchStep {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) {dec : CSP Rel ℕ → Bool}
    (hdec : ComputableInPolyTime dec (encCSP encRel encNat) encBool) :
    ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (ℕ × D)) × ℕ => searchStep R dec p.1 p.2)
      (encProd (encProd (encCSP encRel encNat) (encAssign encD)) encNat)
      (encProd (encCSP encRel encNat) (encAssign encD)) := by
  let encSt := encProd (encCSP encRel encNat) (encAssign encD)
  have hfv : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (ℕ × D)) × ℕ => findValidVal R dec p.1.1 p.2 R.elems)
      (encProd encSt encNat) (encSilentOption (encProd encD (encCSP encRel encNat))) :=
    (computableInPolyTime_findValidVal R hdec R.elems).comp
      ((fst encSt encNat).fst'.prod (snd encSt encNat))
  have hnone : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (ℕ × D)) × ℕ => (p.1.1, (p.2, R.defaultVal) :: p.1.2))
      (encProd encSt encNat) encSt := by
    polytime
  have hsome : ComputableInPolyTime
      (fun q : ((CSP Rel ℕ × List (ℕ × D)) × ℕ) × (D × CSP Rel ℕ) =>
        (q.2.2, (q.1.2, q.2.1) :: q.1.1.2))
      (encProd (encProd encSt encNat) (encProd encD (encCSP encRel encNat))) encSt := by
    polytime
  have helim := optionElimWithInput
    (body := fun (p : (CSP Rel ℕ × List (ℕ × D)) × ℕ) (res : D × CSP Rel ℕ) =>
      (res.2, (p.2, res.1) :: p.1.2))
    hfv hnone hsome
  have heq : (fun p : (CSP Rel ℕ × List (ℕ × D)) × ℕ =>
      (findValidVal R dec p.1.1 p.2 R.elems).elim (p.1.1, (p.2, R.defaultVal) :: p.1.2)
        fun res => (res.2, (p.2, res.1) :: p.1.2)) =
      (fun p : (CSP Rel ℕ × List (ℕ × D)) × ℕ => searchStep R dec p.1 p.2) :=
    funext fun p => by
      unfold searchStep
      cases findValidVal R dec p.1.1 p.2 R.elems <;> rfl
  exact heq ▸ helim

private def SearchSizeInv {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P)
    (F : CSP Rel ℕ) (consumed : List ℕ) (st : CSP Rel ℕ × List (ℕ × D)) : Prop :=
  st.1.length ≤ F.length ∧
  (∀ c' ∈ st.1, ∃ c ∈ F,
    (encRel c'.rel).length ≤ max (encRel c.rel).length R.relBound ∧ c'.scope.Sublist c.scope) ∧
  st.2.length = consumed.length ∧
  (∀ p ∈ st.2, p.1 ∈ F.distinctVars ∧ p.2 ∈ R.elems)

private theorem searchSizeInv_preserve {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) (dec : CSP Rel ℕ → Bool)
    {F : CSP Rel ℕ} {consumed : List ℕ} {st : CSP Rel ℕ × List (ℕ × D)} {v : ℕ}
    (hp : consumed ++ [v] <+: F.distinctVars) (hinv : SearchSizeInv R F consumed st) :
    SearchSizeInv R F (consumed ++ [v]) (searchStep R dec st v) := by
  have hv : v ∈ F.distinctVars := hp.subset (by simp)
  rcases hinv with ⟨hlen, hsub, hasgn_len, hasgn_mem⟩
  unfold searchStep
  cases hfv : findValidVal R dec st.1 v R.elems with
  | none =>
    refine ⟨hlen, hsub, by simp [hasgn_len], fun p hp' => ?_⟩
    rcases List.mem_cons.1 hp' with rfl | htl
    · exact ⟨hv, R.mem_elems _⟩
    · exact hasgn_mem p htl
  | some res =>
    rcases res with ⟨d, F'⟩
    obtain ⟨hd_mem, hres, _⟩ := findValidVal_some R dec hfv
    have hF'len : F'.length ≤ F.length := by
      unfold restrictInstance at hres
      dsimp only at hres
      split_ifs at hres with hany
      rw [Option.some.injEq] at hres
      subst hres
      exact (List.length_filterMap_le _ _).trans (by simpa using hlen)
    refine ⟨hF'len, fun c' hc' => ?_, by simp [hasgn_len], fun p hp' => ?_⟩
    · obtain ⟨c₁, hc₁, hr⟩ := mem_restrictInstance_some hres hc'
      obtain ⟨c₀, hc₀, hrel₀, hsc₀⟩ := hsub c₁ hc₁
      have hrel₁ := R.rel_enc_le c₁ v d c' hr
      exact ⟨c₀, hc₀, by omega, (R.scope_sublist c₁ v d c' hr).1.trans hsc₀⟩
    · rcases List.mem_cons.1 hp' with rfl | htl
      · exact ⟨hv, hd_mem⟩
      · exact hasgn_mem p htl

private theorem searchSizeInv_bound {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P)
    {F : CSP Rel ℕ} {consumed : List ℕ} {st : CSP Rel ℕ × List (ℕ × D)}
    (hp : consumed <+: F.distinctVars) (hinv : SearchSizeInv R F consumed st) :
    (encProd (encCSP encRel encNat) (encAssign encD) st).length ≤
      let n := (encCSP encRel encNat F).length
      let m := (encList encNat F.distinctVars).length
      let Dmax := (R.elems.map fun d => (encD d).length).sum
      2 * (n * (2 * (4 * (n + R.relBound) + 4) + 1) +
        m * (2 * (4 * (m + Dmax) + 4) + 1)) + 4 := by
  rcases hinv with ⟨hlen, hsub, hasgn_len, hasgn_mem⟩
  have hF'_le : (encCSP encRel encNat st.1).length ≤
      (encCSP encRel encNat F).length *
        (2 * (4 * ((encCSP encRel encNat F).length + R.relBound) + 4) + 1) := by
    refine (length_encList_le (encConstraint encRel encNat) _ (b :=
        4 * ((encCSP encRel encNat F).length + R.relBound) + 4) fun c' hc' => ?_).trans
      (Nat.mul_le_mul_right _ (hlen.trans (length_le_length_encList _ F)))
    obtain ⟨c₀, hc₀, hrel, hsc⟩ := hsub c' hc'
    have hc₀_le : (encConstraint encRel encNat c₀).length ≤ (encCSP encRel encNat F).length :=
      SizedListEncoding.length_elem_le F c₀ hc₀
    have hprod_le : (encRel c₀.rel).length ≤
        (encProd encRel (encList encNat) (c₀.rel, c₀.scope)).length := by enc_len
    have hprod_sc : (encList encNat c₀.scope).length ≤
        (encProd encRel (encList encNat) (c₀.rel, c₀.scope)).length := by enc_len
    have hrel₀ : (encRel c₀.rel).length ≤ (encCSP encRel encNat F).length :=
      hprod_le.trans (encConstraint_apply encRel encNat c₀ ▸ hc₀_le)
    have hsc₀ : (encList encNat c₀.scope).length ≤ (encCSP encRel encNat F).length :=
      hprod_sc.trans (encConstraint_apply encRel encNat c₀ ▸ hc₀_le)
    have hsc' : (encList encNat c'.scope).length ≤ (encCSP encRel encNat F).length :=
      (length_encList_sublist encNat hsc).trans hsc₀
    rw [encConstraint_apply]
    enc_len
  have hasgn_le : (encAssign encD st.2).length ≤
      (encList encNat F.distinctVars).length *
        (2 * (4 * ((encList encNat F.distinctVars).length +
          (R.elems.map fun d => (encD d).length).sum) + 4) + 1) := by
    refine (length_encList_le (encProd encNat encD) _ (b :=
        4 * ((encList encNat F.distinctVars).length +
          (R.elems.map fun d => (encD d).length).sum) + 4) fun p hp' => ?_).trans
      (Nat.mul_le_mul_right _ (by
        rw [hasgn_len]
        exact hp.length_le.trans (length_le_length_encList _ F.distinctVars)))
    have hv : (encNat p.1).length ≤ (encList encNat F.distinctVars).length :=
      SizedListEncoding.length_elem_le F.distinctVars p.1 (hasgn_mem p hp').1
    have hd : (encD p.2).length ≤ (R.elems.map fun d => (encD d).length).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨p.2, (hasgn_mem p hp').2, rfl⟩)
    enc_len
  enc_len

/-- **Exercise 7.10(b) polynomial-time certificate**: `searchOfDistinguish R dec` runs in polynomial
time whenever `dec` runs in polynomial time. -/
theorem computableInPolyTime_searchOfDistinguish {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) {dec : CSP Rel ℕ → Bool}
    (hdec : ComputableInPolyTime dec (encCSP encRel encNat) encBool) :
    ComputableInPolyTime (searchOfDistinguish R dec)
      (encCSP encRel encNat) (encAssign encD) := by
  have hvars : ComputableInPolyTime (fun F : CSP Rel ℕ => F.distinctVars)
      (encCSP encRel encNat) (encList encNat) := by fun_prop
  have hinit : ComputableInPolyTime (fun F : CSP Rel ℕ => (F, ([] : List (ℕ × D))))
      (encCSP encRel encNat) (encProd (encCSP encRel encNat) (encAssign encD)) := by
    polytime
  let M := R.relBound
  let Dmax := (R.elems.map fun d => (encD d).length).sum
  have hsize : PolyBounded (fun F : CSP Rel ℕ => (encCSP encRel encNat F).length)
      (fun F => 2 * ((encCSP encRel encNat F).length *
          (2 * (4 * ((encCSP encRel encNat F).length + M) + 4) + 1) +
        (encList encNat F.distinctVars).length *
          (2 * (4 * ((encList encNat F.distinctVars).length + Dmax) + 4) + 1)) + 4) := by
    growth_poly [hvars]
  have hfold := (foldl_spec hvars hinit (computableInPolyTime_searchStep R hdec) (SearchSizeInv R)
    (fun F => ⟨le_rfl, fun c hc => ⟨c, hc, le_max_left _ _, List.Sublist.refl _⟩, rfl,
      fun _ h => by cases h⟩)
    (fun _ _ _ _ hp hinv => searchSizeInv_preserve R dec hp hinv)
    hsize (fun _ _ _ hp hinv => searchSizeInv_bound R hp hinv)).1
  unfold searchOfDistinguish
  polytime

/-- Semantic invariant preserved across steps of `searchOfDistinguish`. -/
private def SearchSemInv (sem : Rel → List D → Bool) (P : CSP Rel ℕ → Prop)
    (F : CSP Rel ℕ) (consumed : List ℕ) (st : CSP Rel ℕ × List (ℕ × D)) : Prop :=
  P st.1 ∧
  st.1.Satisfiable sem ∧
  (∀ c ∈ st.1, ∀ u ∈ c.scope, u ∈ F.distinctVars ∧ u ∉ consumed) ∧
  (∀ v ∈ consumed, ∃ d, st.2.lookup v = some d) ∧
  (∀ σ : ℕ → D, (∀ v ∈ consumed, st.2.lookup v = some (σ v)) →
    (F.eval sem σ = true ↔ st.1.eval sem σ = true))

/-- `searchStep` preserves `SearchSemInv` when consuming a fresh variable `v`. -/
private theorem searchSemInv_step {sem : Rel → List D → Bool} {encRel : Rel ↪ List Bool}
    {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) {dec : CSP Rel ℕ → Bool}
    (hdec : IsDistinguishAlg sem encRel P 1 1 dec)
    {F : CSP Rel ℕ} {consumed : List ℕ} {st : CSP Rel ℕ × List (ℕ × D)} {v : ℕ}
    (hv_notin : v ∉ consumed) (hinv : SearchSemInv sem P F consumed st) :
    SearchSemInv sem P F (consumed ++ [v]) (searchStep R dec st v) := by
  have : Nonempty D := ⟨R.defaultVal⟩
  rcases hinv with ⟨hP, ⟨σ₀, hσ₀⟩, hscope, hbound, hequiv⟩
  have hex : ∃ d ∈ R.elems, ∃ F',
      restrictInstance R.restrict st.1 v d = some F' ∧ dec F' = true := by
    obtain ⟨F', hres, hF'sat⟩ := (eval_iff_restrictInstance R (v := v) (d := σ₀ v) rfl).1 hσ₀
    exact ⟨σ₀ v, R.mem_elems _, F', hres, hdec.yes F' (R.closed_P st.1 v _ F' hP hres)
      ((CSP.optVal_eq_one_iff sem F').2 ⟨σ₀, hF'sat⟩).ge⟩
  obtain ⟨⟨d, F'⟩, hfv⟩ := Option.isSome_iff_exists.1 (findValidVal_isSome_of_exists R dec hex)
  obtain ⟨_, hres, hdecF'⟩ := findValidVal_some R dec hfv
  have hPF' := R.closed_P st.1 v d F' hP hres
  have hF'sat : F'.Satisfiable sem := by
    by_contra hunsat
    have hle1 : F'.optVal sem ≤ 1 := (CSP.optVal_mem_Icc sem F').2
    have hlt1 : F'.optVal sem < 1 :=
      lt_of_le_of_ne hle1 fun h1 => hunsat ((CSP.optVal_eq_one_iff sem F').1 h1)
    simp [hdec.no F' hPF' hlt1] at hdecF'
  rw [show searchStep R dec st v = (F', (v, d) :: st.2) by simp [searchStep, hfv]]
  refine ⟨hPF', hF'sat, fun c' hc' u hu => ?_, fun u hu => ?_, fun σ hσ => ?_⟩
  · obtain ⟨c₁, hc₁, hr⟩ := mem_restrictInstance_some hres hc'
    obtain ⟨hsub, hvnot⟩ := R.scope_sublist c₁ v d c' hr
    have ⟨hin, hnotc⟩ := hscope c₁ hc₁ u (hsub.subset hu)
    refine ⟨hin, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnotc, fun h => hvnot (h ▸ hu)⟩
  · rcases List.mem_append.1 hu with huc | huv
    · have hbeq : (u == v) = false := beq_eq_false_iff_ne.2 fun h => hv_notin (h ▸ huc)
      simpa [List.lookup_cons, hbeq] using hbound u huc
    · rw [List.mem_singleton.1 huv]
      exact ⟨d, by simp⟩
  · have hσv : σ v = d := by
      have h1 := hσ v (by simp)
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h1
      exact h1.symm
    have hσc : ∀ u ∈ consumed, st.2.lookup u = some (σ u) := fun u hu => by
      have hbeq : (u == v) = false := beq_eq_false_iff_ne.2 fun h => hv_notin (h ▸ hu)
      simpa [List.lookup_cons, hbeq] using hσ u (List.mem_append_left _ hu)
    rw [hequiv σ hσc, eval_iff_restrictInstance R hσv]
    exact ⟨fun ⟨_, hEq, hs⟩ => (Option.some.inj (hres.symm.trans hEq)) ▸ hs,
      fun hs => ⟨F', hres, hs⟩⟩

/-- **Exercise 7.10(b) (`(1, 1)`-distinguishing implies `(1, 1)`-approximation under restrictions)**
[O'Donnell, Exercise 7.10(b), p. 196][ODonnell2014]: if `dec` is a polynomial-time
`(1, 1)`-distinguishing algorithm for `(sem, P)` and `R` witnesses closure of `(sem, P)` under
single-variable restrictions, then `searchOfDistinguish R dec` is a polynomial-time
`(1, 1)`-approximation algorithm for `(sem, P)`. -/
theorem isApproxAlg_one_searchOfDistinguish {sem : Rel → List D → Bool}
    {encRel : Rel ↪ List Bool} {encD : D ↪ List Bool} {P : CSP Rel ℕ → Prop}
    (R : RestrictionSystem Rel D sem encRel encD P) {dec : CSP Rel ℕ → Bool}
    (hdec : IsDistinguishAlg sem encRel P 1 1 dec) :
    IsApproxAlg sem encRel encD R.defaultVal P 1 1 (searchOfDistinguish R dec) := by
  have : Nonempty D := ⟨R.defaultVal⟩
  refine ⟨computableInPolyTime_searchOfDistinguish R hdec.polyTime, fun F hP hopt => ?_⟩
  have hle1 : F.optVal sem ≤ 1 := (CSP.optVal_mem_Icc sem F).2
  have hsatF : F.Satisfiable sem :=
    (CSP.optVal_eq_one_iff sem F).1 (le_antisymm hle1 hopt)
  have hbase : SearchSemInv sem P F [] (F, []) :=
    ⟨hP, hsatF, fun c hc u hu => ⟨CSP.mem_distinctVars.2 (List.mem_flatMap.2 ⟨c, hc, hu⟩), by simp⟩,
      (fun _ h => by cases h), fun _ _ => Iff.rfl⟩
  have hfold : ∀ (l₁ l₂ : List ℕ) (st : CSP Rel ℕ × List (ℕ × D)),
      (l₁ ++ l₂).Nodup → SearchSemInv sem P F l₁ st →
      SearchSemInv sem P F (l₁ ++ l₂) (l₂.foldl (searchStep R dec) st) := by
    intro l₁ l₂
    induction l₂ generalizing l₁ with
    | nil =>
      intro st _ hinv
      simpa using hinv
    | cons v tl ih =>
      intro st hnd hinv
      have hv_notin : v ∉ l₁ := fun hv =>
        (List.nodup_append.1 hnd).2.2 v hv v List.mem_cons_self rfl
      have hstep := searchSemInv_step R hdec hv_notin hinv
      have heq : (l₁ ++ [v]) ++ tl = l₁ ++ v :: tl := by simp
      simpa [heq] using ih (l₁ ++ [v]) (searchStep R dec st v) (heq ▸ hnd) hstep
  have hndF : F.distinctVars.Nodup := by
    rw [← CSP.distinctVars_varCNF]
    exact CNF.nodup_distinctVars F.varCNF
  have hfin := hfold [] F.distinctVars (F, []) (by simpa using hndF) hbase
  simp only [List.nil_append] at hfin
  rcases hfin with ⟨_, ⟨σ₀, hσ₀⟩, hscope_fin, hbound_fin, hequiv_fin⟩
  set asgn := searchOfDistinguish R dec F
  have hagree : ∀ v ∈ F.distinctVars, asgn.lookup v = some (lookupAssign R.defaultVal asgn v) := by
    intro v hv
    obtain ⟨d, hd⟩ := hbound_fin v hv
    simp [asgn, searchOfDistinguish, lookupAssign, hd]
  have hsat_out : F.eval sem (lookupAssign R.defaultVal asgn) = true := by
    rw [hequiv_fin (lookupAssign R.defaultVal asgn) hagree]
    simp only [CSP.eval, List.all_eq_true] at hσ₀ ⊢
    intro c hc
    have hnil : c.scope = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu =>
      (hscope_fin c hc u hu).2 (hscope_fin c hc u hu).1
    simpa [Constraint.eval, hnil] using hσ₀ c hc
  have hval1 : F.satFraction sem (lookupAssign R.defaultVal asgn) = 1 := by
    rcases F with _ | ⟨c, tl⟩
    · simp [CSP.satFraction_def]
    · have hne : c :: tl ≠ [] := List.cons_ne_nil _ _
      rw [CSP.satFraction_of_ne_nil sem _ hne,
        List.countP_eq_length.2 (List.all_eq_true.1 hsat_out),
        div_self (Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hne).ne')]
  exact hval1.ge

/-! #### Concrete instantiation of Exercise 7.10(b): `Max-k-Sat` / Max-3-Sat -/

/-- Single-variable restriction of a clause constraint `⟨pols, scope⟩` under `MaxCSP.clauseSem`. -/
@[expose] def restrictClause (c : Constraint (List Bool) ℕ) (v : ℕ) (b : Bool) :
    RestrictOutcome (List Bool) ℕ :=
  let pairs := c.rel.zip c.scope
  if pairs.any fun p => decide (p.2 = v) && (p.1 == b) then .tautology
  else
    let rem := pairs.filter fun p => decide (p.2 ≠ v)
    if rem.isEmpty then .contradiction
    else .reduced ⟨rem.map Prod.fst, rem.map Prod.snd⟩

private theorem eval_clauseSem_eq_any_zip (c : Constraint (List Bool) ℕ) (σ : ℕ → Bool) :
    c.eval MaxCSP.clauseSem σ = (c.rel.zip c.scope).any (fun p => p.1 == σ p.2) := by
  unfold Constraint.eval MaxCSP.clauseSem
  have hzip : ∀ (l₁ : List Bool) (l₂ : List ℕ),
      l₁.zip (l₂.map σ) = (l₁.zip l₂).map fun p => (p.1, σ p.2) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂
      simp
    | cons a l₁ ih =>
      intro l₂
      cases l₂ with
      | nil => simp
      | cons u l₂ => simp [ih l₂]
  rw [hzip, List.any_map]
  rfl

/-- `restrictClause` is polynomial-time computable. -/
theorem computableInPolyTime_restrictClause :
    ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool => restrictClause p.1.1 p.1.2 p.2)
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool)
      (encRestrictOutcome (encList encBool) encNat) := by
  have htaut : ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        (p.1.1.rel.zip p.1.1.scope).any fun q => decide (q.2 = p.1.2) && (q.1 == p.2))
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool) encBool := by
    polytime
  have hrem : ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        (p.1.1.rel.zip p.1.1.scope).filter fun q => decide (q.2 ≠ p.1.2))
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool)
      (encList (encProd encBool encNat)) := by
    polytime
  have hisEmpty : ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        ((p.1.1.rel.zip p.1.1.scope).filter fun q => decide (q.2 ≠ p.1.2)).isEmpty)
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool) encBool :=
    (listIsEmpty' (encProd encBool encNat)).comp hrem
  have hred : ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        let rem := (p.1.1.rel.zip p.1.1.scope).filter fun q => decide (q.2 ≠ p.1.2)
        (⟨rem.map Prod.fst, rem.map Prod.snd⟩ : Constraint (List Bool) ℕ))
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool)
      (encConstraint (encList encBool) encNat) := by
    polytime
  have hinner := ComputableInPolyTime.ite hisEmpty
    (const (none : Option (Option (Constraint (List Bool) ℕ))))
    ((optionSome _).comp ((optionSome _).comp hred))
  have htoOpt : ComputableInPolyTime
      (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        RestrictOutcome.equivOption (restrictClause p.1.1 p.1.2 p.2))
      (encProd (encProd (encConstraint (encList encBool) encNat) encNat) encBool)
      (encSilentOption (encSilentOption (encConstraint (encList encBool) encNat))) := by
    have hite := ComputableInPolyTime.ite htaut (const (some none)) hinner
    have heq : (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
        if (p.1.1.rel.zip p.1.1.scope).any (fun q => decide (q.2 = p.1.2) && (q.1 == p.2)) then
          some none
        else if ((p.1.1.rel.zip p.1.1.scope).filter fun q => decide (q.2 ≠ p.1.2)).isEmpty then
          none
        else
          some (some (let rem := (p.1.1.rel.zip p.1.1.scope).filter fun q => decide (q.2 ≠ p.1.2)
            (⟨rem.map Prod.fst, rem.map Prod.snd⟩ : Constraint (List Bool) ℕ)))) =
        (fun p : (Constraint (List Bool) ℕ × ℕ) × Bool =>
          RestrictOutcome.equivOption (restrictClause p.1.1 p.1.2 p.2)) :=
      funext fun p => by
        unfold restrictClause
        dsimp only
        split_ifs <;> rfl
    exact heq ▸ hite
  exact htoOpt.of_enc_eq fun _ => rfl

private theorem zip_map_sublist_left {α β : Type*} (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map Prod.fst).Sublist l₁ := by
  rw [List.zip_eq_zip_take_min, List.map_fst_zip (by simp)]
  exact List.take_sublist _ _

private theorem zip_map_sublist_right {α β : Type*} (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map Prod.snd).Sublist l₂ := by
  rw [List.zip_eq_zip_take_min, List.map_snd_zip (by simp)]
  exact List.take_sublist _ _

private theorem restrictClause_reduced_spec {c : Constraint (List Bool) ℕ} {v : ℕ} {b : Bool}
    {c' : Constraint (List Bool) ℕ} (h : restrictClause c v b = .reduced c') :
    let rem := (c.rel.zip c.scope).filter fun p => decide (p.2 ≠ v)
    (c.rel.zip c.scope).any (fun p => decide (p.2 = v) && (p.1 == b)) = false ∧
      rem ≠ [] ∧ c' = ⟨rem.map Prod.fst, rem.map Prod.snd⟩ := by
  unfold restrictClause at h
  dsimp only at h
  split_ifs at h with h1 h2
  exact ⟨Bool.eq_false_iff.2 h1, fun hemp => h2 (List.isEmpty_iff.2 hemp),
    (RestrictOutcome.reduced.inj h).symm⟩

/-- A `.tautology` outcome of `restrictClause c v b` is satisfied whenever `σ v = b`. -/
theorem restrictClause_eval_tautology (c : Constraint (List Bool) ℕ) (v : ℕ) (b : Bool)
    (σ : ℕ → Bool) (hσv : σ v = b) (htaut : restrictClause c v b = .tautology) :
    c.eval MaxCSP.clauseSem σ = true := by
  unfold restrictClause at htaut
  dsimp only at htaut
  split_ifs at htaut with h1
  obtain ⟨p, hp, hcond⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rw [eval_clauseSem_eq_any_zip]
  exact List.any_eq_true.2 ⟨p, hp, by simp [hcond.1, hσv, hcond.2]⟩

/-- A `.contradiction` outcome of `restrictClause c v b` is falsified whenever `σ v = b`. -/
theorem restrictClause_eval_contradiction (c : Constraint (List Bool) ℕ) (v : ℕ)
    (b : Bool) (σ : ℕ → Bool) (hσv : σ v = b) (hcon : restrictClause c v b = .contradiction) :
    c.eval MaxCSP.clauseSem σ = false := by
  unfold restrictClause at hcon
  dsimp only at hcon
  split_ifs at hcon with h1 h2
  rw [eval_clauseSem_eq_any_zip, List.any_eq_false]
  intro p hp
  by_cases hpv : p.2 = v
  · have hnot : ¬ (decide (p.2 = v) && (p.1 == b)) = true := fun h =>
      h1 (List.any_eq_true.2 ⟨p, hp, h⟩)
    simp only [hpv, decide_true, Bool.true_and, beq_iff_eq] at hnot
    simp [hpv, hσv, hnot]
  · exfalso
    have hmem : p ∈ (c.rel.zip c.scope).filter fun q => decide (q.2 ≠ v) :=
      List.mem_filter.2 ⟨hp, decide_eq_true hpv⟩
    rw [List.isEmpty_iff.1 h2] at hmem
    cases hmem

/-- A `.reduced c'` outcome of `restrictClause c v b` agrees with `c` whenever `σ v = b`. -/
theorem restrictClause_eval_reduced (c : Constraint (List Bool) ℕ) (v : ℕ) (b : Bool)
    (c' : Constraint (List Bool) ℕ) (σ : ℕ → Bool) (hσv : σ v = b)
    (hred : restrictClause c v b = .reduced c') :
    c'.eval MaxCSP.clauseSem σ = c.eval MaxCSP.clauseSem σ := by
  obtain ⟨hno, _, rfl⟩ := restrictClause_reduced_spec hred
  rw [eval_clauseSem_eq_any_zip, eval_clauseSem_eq_any_zip, ← List.unzip_fst, ← List.unzip_snd,
    List.zip_unzip]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun ⟨p, ⟨hp, _⟩, hs⟩ => ⟨p, hp, hs⟩, fun ⟨p, hp, hs⟩ => ⟨p, ⟨hp, fun hpv => ?_⟩, hs⟩⟩
  have hbad := List.any_eq_false.1 hno p hp
  simp [hpv, hσv, hs] at hbad

/-- A reduced clause has a sublist scope of the original that omits the fixed variable. -/
theorem restrictClause_scope_sublist (c : Constraint (List Bool) ℕ) (v : ℕ) (b : Bool)
    (c' : Constraint (List Bool) ℕ) (hred : restrictClause c v b = .reduced c') :
    c'.scope.Sublist c.scope ∧ v ∉ c'.scope := by
  obtain ⟨_, _, rfl⟩ := restrictClause_reduced_spec hred
  refine ⟨((List.filter_sublist).map Prod.snd).trans (zip_map_sublist_right _ _), ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and]
  rintro p ⟨_, hne⟩ rfl
  exact hne rfl

/-- Distinct-variable nonempty clause instances of width `1..k` (with matching polarity lists) are
closed under `restrictInstance restrictClause`. -/
theorem restrictClause_closed_P (k : ℕ) (F : CSP (List Bool) ℕ) (v : ℕ) (b : Bool)
    (F' : CSP (List Bool) ℕ)
    (hP : ∀ c ∈ F, c.rel.length = c.scope.length ∧ 1 ≤ c.scope.length ∧ c.scope.length ≤ k ∧
      c.scope.Nodup)
    (hres : restrictInstance restrictClause F v b = some F') :
    ∀ c' ∈ F', c'.rel.length = c'.scope.length ∧ 1 ≤ c'.scope.length ∧ c'.scope.length ≤ k ∧
      c'.scope.Nodup := by
  intro c' hc'
  obtain ⟨c, hc, hr⟩ := mem_restrictInstance_some hres hc'
  obtain ⟨_, _, hle, hnd⟩ := hP c hc
  have hsub := (restrictClause_scope_sublist c v b c' hr).1
  obtain ⟨_, hne, rfl⟩ := restrictClause_reduced_spec hr
  have hlen : ((c.rel.zip c.scope).filter fun p => decide (p.2 ≠ v)).length ≤ c.scope.length :=
    (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact Nat.min_le_right _ _)
  have hpos : 1 ≤ ((c.rel.zip c.scope).filter fun p => decide (p.2 ≠ v)).length :=
    Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hne)
  exact ⟨by simp, by simpa using hpos, by simpa using hlen.trans hle, hsub.nodup hnd⟩

/-- Restricting a clause never lengthens the encoding of its polarity list. -/
theorem restrictClause_rel_enc_le (c : Constraint (List Bool) ℕ) (v : ℕ) (b : Bool)
    (c' : Constraint (List Bool) ℕ) (hred : restrictClause c v b = .reduced c') :
    (encList encBool c'.rel).length ≤ max (encList encBool c.rel).length 0 := by
  obtain ⟨_, _, rfl⟩ := restrictClause_reduced_spec hred
  have hsub : (((c.rel.zip c.scope).filter fun p => decide (p.2 ≠ v)).map Prod.fst).Sublist
      c.rel := ((List.filter_sublist).map Prod.fst).trans (zip_map_sublist_left _ _)
  exact (length_encList_sublist encBool hsub).trans (le_max_left _ _)

/-- `Max-k-Sat` (distinct-variable clauses of width `1..k`, in particular Max-3-Sat for `k = 3`,
matching Definition 7.24 and §7.3) forms a `RestrictionSystem`
[O'Donnell, Exercise 7.10(b), p. 196][ODonnell2014]. -/
@[expose] def clauseRestrictionSystem (k : ℕ) :
    RestrictionSystem (List Bool) Bool MaxCSP.clauseSem (encList encBool) encBool
      (fun F => ∀ c ∈ F, c.rel.length = c.scope.length ∧ 1 ≤ c.scope.length ∧
        c.scope.length ≤ k ∧ c.scope.Nodup) where
  elems := [false, true]
  defaultVal := false
  mem_elems b := by cases b <;> simp
  restrict := restrictClause
  restrict_polyTime := computableInPolyTime_restrictClause
  eval_tautology := restrictClause_eval_tautology
  eval_contradiction := restrictClause_eval_contradiction
  eval_reduced := restrictClause_eval_reduced
  scope_sublist := restrictClause_scope_sublist
  closed_P := restrictClause_closed_P k
  relBound := 0
  rel_enc_le := restrictClause_rel_enc_le

/-- **Exercise 7.10(b) for `Max-k-Sat` (in particular Max-3-Sat when `k = 3`)**
[O'Donnell, Exercise 7.10(b), p. 196][ODonnell2014]: any polynomial-time `(1, 1)`-distinguisher for
distinct-variable `Max-k-Sat` (clauses of width `1..k`, Definition 7.24 / §7.3) yields a
polynomial-time `(1, 1)`-approximation algorithm for the same class. -/
theorem exists_isApproxAlg_one_maxKSat_of_distinguish (k : ℕ)
    {dec : CSP (List Bool) ℕ → Bool}
    (hdec : IsDistinguishAlg MaxCSP.clauseSem (encList encBool)
      (fun F => ∀ c ∈ F, c.rel.length = c.scope.length ∧ 1 ≤ c.scope.length ∧
        c.scope.length ≤ k ∧ c.scope.Nodup) 1 1 dec) :
    ∃ A, IsApproxAlg MaxCSP.clauseSem (encList encBool) encBool false
      (fun F => ∀ c ∈ F, c.rel.length = c.scope.length ∧ 1 ≤ c.scope.length ∧
        c.scope.length ≤ k ∧ c.scope.Nodup) 1 1 A :=
  ⟨searchOfDistinguish (clauseRestrictionSystem k) dec,
    isApproxAlg_one_searchOfDistinguish (clauseRestrictionSystem k) hdec⟩

end DistinguishToSearch

/-! ### Exercise 7.20: Randomized CSP assignments and uniform `(ν, β)`-approximation -/

section RandomizedAssignments

variable {Rel D : Type}

/-- Embed a finite assignment on `W : Finset ℕ` into `ℕ → D` using default value `d₀`. -/
private def embedAssign (d₀ : D) (W : Finset ℕ) (τ : W → D) : ℕ → D :=
  fun v => if hv : v ∈ W then τ ⟨v, hv⟩ else d₀

/-- Sample independent values `d ← μ v` for each variable `v ∈ F.vars.toFinset`, defaulting all
other variables to `d₀` [O'Donnell, Exercise 7.20(a), p. 198][ODonnell2014]. -/
noncomputable def assignPMF [Fintype D] (d₀ : D) (F : CSP Rel ℕ) (μ : ℕ → PMF D) :
    PMF (ℕ → D) :=
  (Cslib.Probability.PMF.pi fun w : F.vars.toFinset => μ w.val).map
    (embedAssign d₀ F.vars.toFinset)

/-- Expected satisfaction fraction of a pushforward of a distribution on a finite type. -/
theorem expectedVal_map {α : Type*} [Fintype α] (sem : Rel → List D → Bool)
    (F : CSP Rel ℕ) (p : PMF α) (f : α → (ℕ → D)) :
    expectedVal sem F (p.map f) = ∑ a : α, (p a).toReal * F.satFraction sem (f a) := by
  classical
  unfold expectedVal
  have hmap : ∀ σ, (p.map f σ).toReal * F.satFraction sem σ =
      ∑ a : α, if σ = f a then (p a).toReal * F.satFraction sem (f a) else 0 := fun σ => by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ => by split_ifs <;> simp [PMF.apply_ne_top], Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by split_ifs with h <;> simp [h]
  simp_rw [hmap]
  rw [Summable.tsum_finsetSum fun a _ =>
    summable_of_ne_finset_zero (s := {f a}) fun σ hσ => by simp [Finset.mem_singleton.not.1 hσ]]
  exact Finset.sum_congr rfl fun a _ => by
    rw [tsum_eq_single (f a)]
    · simp
    · intro σ hσ
      simp [hσ]

/-- **Exercise 7.20(a) exact expectation identity** [O'Donnell, Exercise 7.20(a), p. 198]
[ODonnell2014]: sampling independently from a per-variable randomized assignment `μ : ℕ → PMF D`
over `F.vars.toFinset` produces a distribution over ordinary assignments whose expected value equals
`F.expectedSatFractionPMF sem μ` on every distinct-variable CSP instance `F`. -/
theorem expectedVal_assignPMF_eq_expectedSatFractionPMF [Fintype D]
    (sem : Rel → List D → Bool) (d₀ : D) (μ : ℕ → PMF D) {F : CSP Rel ℕ}
    (hnd : ∀ c ∈ F, c.scope.Nodup) :
    expectedVal sem F (assignPMF d₀ F μ) = F.expectedSatFractionPMF sem μ := by
  rw [assignPMF, expectedVal_map sem F]
  exact F.sum_pi_vars_mul_satFraction sem μ hnd (embedAssign d₀ F.vars.toFinset)
    fun _ w => by simp [embedAssign, w.property]

/-- **Exercise 7.20(a) (Randomized assignment to expected approximation, distributional form)**
[O'Donnell, Exercise 7.20(a), p. 198][ODonnell2014]: any map `A` sending an admissible
distinct-variable instance `F` of optimum at least `β` to a per-variable randomized assignment
`A F : ℕ → PMF D` of value at least `α` yields, via `assignPMF`, distributions over ordinary
assignments satisfying the expected `(α, β)`-approximation guarantee `IsExpectedApprox` (no
sampling or running-time cost is modelled). -/
theorem isExpectedApprox_of_randomizedAssignment [Fintype D]
    {sem : Rel → List D → Bool} {P : CSP Rel ℕ → Prop} {α β : ℝ}
    (d₀ : D) {A : CSP Rel ℕ → ℕ → PMF D}
    (hnd : ∀ F, P F → ∀ c ∈ F, c.scope.Nodup)
    (hA : ∀ F, P F → β ≤ F.optVal sem → α ≤ F.expectedSatFractionPMF sem (A F)) :
    IsExpectedApprox sem P α β (fun F => assignPMF d₀ F (A F)) :=
  ⟨fun F hP hβ => by
    rw [expectedVal_assignPMF_eq_expectedSatFractionPMF sem d₀ (A F) (hnd F hP)]
    exact hA F hP hβ⟩

private theorem uniformOfFintype_bool_eq_meanPMF_zero :
    Cslib.Probability.PMF.uniformOfFintype Bool = meanPMF 0 (by norm_num : |(0 : ℝ)| ≤ 1) := by
  ext b
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ b),
    meanPMF_toReal]
  cases b <;> simp

/-- **Exercise 7.20(b) (Uniform random assignment: expected `(7 / 8, β)`-approximation for
Max-E3-Sat, distributional form)** [O'Donnell, Exercise 7.20(b), p. 199][ODonnell2014]. -/
theorem isExpectedApprox_uniform_maxE3Sat (β : ℝ) :
    IsExpectedApprox MaxCSP.clauseSem
      (fun F : CSP (List Bool) ℕ => ∀ c ∈ F, c.rel.length = 3 ∧ c.scope.length = 3 ∧ c.scope.Nodup)
      (7 / 8) β
      (fun F => assignPMF false F (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool)) := by
  refine isExpectedApprox_of_randomizedAssignment false
    (fun _ hF c hc => (hF c hc).2.2) fun F hF _ => ?_
  rw [show (fun _ : ℕ => Cslib.Probability.PMF.uniformOfFintype Bool) =
      fun _ => meanPMF 0 (by norm_num) from funext fun _ => uniformOfFintype_bool_eq_meanPMF_zero,
    F.expectedSatFractionPMF_meanPMF MaxCSP.clauseSem (fun _ => by norm_num)]
  exact CSP.seven_eighths_le_expectedSatFraction_clauseSem_zero
    fun c hc => ⟨(hF c hc).1, (hF c hc).2.1⟩

/-- **Exercise 7.20(b) (Uniform random assignment: expected `(1 / 2, β)`-approximation for
Max-3-Lin, distributional form)** [O'Donnell, Exercise 7.20(b), p. 199][ODonnell2014]. -/
theorem isExpectedApprox_uniform_max3Lin (β : ℝ) :
    IsExpectedApprox CSP.paritySem
      (fun F : CSP Bool ℕ => ∀ c ∈ F, c.scope ≠ [] ∧ c.scope.length ≤ 3 ∧ c.scope.Nodup)
      (1 / 2) β
      (fun F => assignPMF false F (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool)) := by
  refine isExpectedApprox_of_randomizedAssignment false
    (fun _ hF c hc => (hF c hc).2.2) fun F hF _ => ?_
  rw [show (fun _ : ℕ => Cslib.Probability.PMF.uniformOfFintype Bool) =
      fun _ => meanPMF 0 (by norm_num) from funext fun _ => uniformOfFintype_bool_eq_meanPMF_zero,
    F.expectedSatFractionPMF_meanPMF CSP.paritySem (fun _ => by norm_num)]
  exact CSP.half_le_expectedSatFraction_paritySem_zero fun c hc => (hF c hc).1

/-- Deterministic polynomial-time `(ν, β)`-approximation algorithm for any bounded-arity Boolean
`Max-CSP(Ψ)` obtained by derandomizing the uniform randomized assignment `f ≡ 0`
[O'Donnell, Exercises 7.20(d) and 7.21][ODonnell2014]. -/
@[expose] def derandomizeUniformCSP (k : ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) : List (ℕ × Bool) :=
  derandomizeCSP k sem (F, [])

/-- **Exercise 7.20(d) (Expected `(ν, β)`-approximation for arbitrary finite Boolean
`Max-CSP(Ψ)`, distributional form)** [O'Donnell, Exercise 7.20(d), p. 199][ODonnell2014]: the
uniform randomized assignment `f ≡ 0` satisfies the expected `(ν, β)`-approximation guarantee for
every `β`, where `ν = minEmptyFourierCoeff arity sem`. -/
theorem isExpectedApprox_uniform_minEmptyFourierCoeff [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (β : ℝ) :
    IsExpectedApprox sem
      (fun F : CSP Rel ℕ => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup)
      (CSP.minEmptyFourierCoeff arity sem) β
      (fun F => assignPMF false F (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool)) := by
  refine isExpectedApprox_of_randomizedAssignment false (fun _ hF => hF.2) fun F hF _ => ?_
  rw [show (fun _ : ℕ => Cslib.Probability.PMF.uniformOfFintype Bool) =
      fun _ => meanPMF 0 (by norm_num) from funext fun _ => uniformOfFintype_bool_eq_meanPMF_zero,
    F.expectedSatFractionPMF_meanPMF sem (fun _ => by norm_num)]
  exact CSP.minEmptyFourierCoeff_le_expectedSatFraction_zero arity sem hF.1

/-- `sem` restricted to argument words of length at most `k`, returning `false` beyond. -/
private def capSem (k : ℕ) (sem : Rel → List Bool → Bool) (r : Rel) (a : List Bool) : Bool :=
  if a ∈ (List.range (k + 1)).flatMap enumList then sem r a else false

/-- Over a finite relation alphabet, restricting `sem` to a fixed finite word list `W` gives a
polynomial-time semantics (a finite case split on the word, then a finite lookup on `Rel`). -/
private theorem computableInPolyTime_ite_mem [Finite Rel] (encRel : Rel ↪ List Bool)
    (sem : Rel → List Bool → Bool) (W : List (List Bool)) :
    ComputableInPolyTime (fun p : Rel × List Bool => if p.2 ∈ W then sem p.1 p.2 else false)
      (encSemInput encRel encBool) encBool := by
  induction W with
  | nil =>
    simpa using (const false : ComputableInPolyTime (fun _ : Rel × List Bool => false)
      (encSemInput encRel encBool) encBool)
  | cons w W ih =>
    have hw : ComputableInPolyTime (fun p : Rel × List Bool => sem p.1 w)
        (encSemInput encRel encBool) encBool :=
      (of_finite (fun r : Rel => sem r w) : ComputableInPolyTime _ encRel encBool).comp
        (fst _ _)
    have heq : (fun p : Rel × List Bool =>
        if decide (p.2 = w) then sem p.1 w else if p.2 ∈ W then sem p.1 p.2 else false) =
        fun p => if p.2 ∈ w :: W then sem p.1 p.2 else false :=
      funext fun p => by by_cases h : p.2 = w <;> simp [h]
    exact heq ▸ ComputableInPolyTime.ite (decide_eq' (snd _ _) (const w)) hw ih

/-- The capped derandomizer only queries `sem` on words of length at most `k`, so replacing `sem`
by `capSem k sem` does not change its output. -/
private theorem derandomizeCSP_capSem (k : ℕ) (sem : Rel → List Bool → Bool) :
    derandomizeCSP k (capSem k sem) = derandomizeCSP k sem := by
  have h (g : ℕ → ℚ) (c : Constraint Rel ℕ) :
      constraintSatProbBoundedQ k (capSem k sem) g c = constraintSatProbBoundedQ k sem g c := by
    simp only [constraintSatProbBoundedQ]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    have hlen : a.length ≤ k := by
      rw [enumListCapped, mem_enumList] at ha
      omega
    have hmem : a ∈ (List.range (k + 1)).flatMap enumList :=
      List.mem_flatMap.2 ⟨a.length, List.mem_range.2 (by omega), mem_enumList.2 rfl⟩
    simp only [capSem, hmem, ↓reduceIte]
  funext input
  simp only [derandomizeCSP, cspDerandomizeGreedyInput, expectedUnsatBoundedQ, h]

/-- **Exercise 7.20(d) (Deterministic polynomial-time `(ν, β)`-approximation for arbitrary finite
Boolean `Max-CSP(Ψ)`)** [O'Donnell, Exercises 7.20(d) and 7.21][ODonnell2014]: derandomizing the
uniform assignment `f ≡ 0` yields a certified polynomial-time `(ν, β)`-approximation algorithm for
every finite Boolean constraint language `(Rel, arity, sem)` and every `β`, where
`ν = minEmptyFourierCoeff arity sem`. No computability assumption on `sem` is needed: `Rel` is
finite and only words of length at most the maximum arity are queried. -/
theorem isApproxAlg_derandomizeUniformCSP [Fintype Rel] [Nonempty Rel]
    (arity : Rel → ℕ) (encRel : Rel ↪ List Bool) (sem : Rel → List Bool → Bool) (β : ℝ) :
    IsApproxAlg sem encRel encBool false
      (fun F : CSP Rel ℕ => F.WellFormed arity ∧ ∀ c ∈ F, c.scope.Nodup)
      (CSP.minEmptyFourierCoeff arity sem) β
      (derandomizeUniformCSP (Finset.univ.sup arity) sem) := by
  set k := Finset.univ.sup arity
  have hcapSem : ComputableInPolyTime (fun p : Rel × List Bool => capSem k sem p.1 p.2)
      (encProd encRel (encList encBool)) encBool :=
    computableInPolyTime_ite_mem encRel sem _
  have hpt := computableInPolyTime_derandomizeCSP k encRel (capSem k sem) hcapSem
  rw [derandomizeCSP_capSem] at hpt
  refine ⟨hpt.comp (id'.prod (const [])), fun F hF _ =>
    (CSP.minEmptyFourierCoeff_le_expectedSatFraction_zero arity sem hF.1).trans
      (expectedSatFraction_zero_le_satFraction_derandomizeCSP sem fun c hc =>
        ⟨(hF.1 c hc).le.trans (Finset.le_sup (f := arity) (Finset.mem_univ c.rel)), hF.2 c hc⟩)⟩

/-- **Exercise 7.20(b) deterministic polynomial-time `(7 / 8, β)`-approximation for Max-E3-Sat**
packaged as an `IsApproxAlg` [O'Donnell, Definition 7.31 and Exercise 7.20(b)][ODonnell2014]. -/
theorem isApproxAlg_derandomizeMaxE3Sat (β : ℝ) :
    IsApproxAlg MaxCSP.clauseSem (encList encBool) encBool false
      (fun F : CSP (List Bool) ℕ => ∀ c ∈ F, c.rel.length = 3 ∧ c.scope.length = 3 ∧ c.scope.Nodup)
      (7 / 8) β derandomizeMaxE3Sat :=
  ⟨derandomizeMaxE3Sat_polyTime_spec.1, fun F hF _ => derandomizeMaxE3Sat_polyTime_spec.2 F hF⟩

/-- **Exercise 7.20(b) deterministic polynomial-time `(1 / 2, β)`-approximation for Max-3-Lin**
packaged as an `IsApproxAlg` [O'Donnell, Definition 7.31 and Exercise 7.20(b)][ODonnell2014]. -/
theorem isApproxAlg_derandomizeMax3Lin (β : ℝ) :
    IsApproxAlg CSP.paritySem encBool encBool false
      (fun F : CSP Bool ℕ => ∀ c ∈ F, c.scope ≠ [] ∧ c.scope.length ≤ 3 ∧ c.scope.Nodup)
      (1 / 2) β derandomizeMax3Lin :=
  ⟨derandomizeMax3Lin_polyTime_spec.1, fun F hF _ => derandomizeMax3Lin_polyTime_spec.2 F hF⟩

end RandomizedAssignments

end Cslib.Complexity.CSP
