/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis
import CslibFrontier.Computability.Complexity.Problems.CSP.Hardness

/-!
# Satisfiability Hypothesis lower bound for hard Boolean constraint languages

For a fixed finite Boolean constraint language on the hard side of Schaefer's dichotomy, SH is
equivalent to a lower bound measured in occurring variables. The deterministic and bounded-error
versions use the same linear-size reduction from 3SAT. The converse compiles constraints into
bounded-width CNF without introducing variables and uses the corresponding fixed-width Weak ETH
equivalence.

## Main results

* `Cslib.Complexity.SH_iff_CSPSAT_numVars`: the variable-count formulation of SH for hard
  Boolean constraint languages.
* `Cslib.Complexity.rSH_iff_CSPSAT_numVars`: the bounded-error variable-count formulation.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, §4,
  Corollary 4.1.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

private theorem exists_schaefer_reduction_from_threeSAT {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hHard : ¬ CSP.HasSchaeferPolymorphism arity sem) :
    ∃ (f : CNF ℕ → CSP Rel ℕ) (C : ℕ),
      ComputableInPolyTime f encCNF (encCSP encRel encNat) ∧
      (∀ φ, φ ∈ KSAT 3 ↔ f φ ∈ CSPSAT arity sem) ∧
      (∀ φ, (f φ).numVars ≤ C * (φ.numVars + φ.length) + C) := by
  obtain ⟨f, C, hf, hmem, hsize⟩ :=
    CSPSAT.exists_linear_size_reduction_from_threeSAT encRel arity sem hHard
  refine ⟨f, C, hf, ?_, ?_⟩
  · simpa only [KSAT_three] using hmem
  · intro φ
    calc
      (f φ).numVars ≤ C * φ.length := (Nat.le_add_right _ _).trans (hsize φ)
      _ ≤ C * (φ.numVars + φ.length) + C :=
        (Nat.mul_le_mul_left C (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

private theorem exists_schaefer_reduction_to_ksat {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ∃ (f : CSP Rel ℕ → CNF ℕ) (k : ℕ), 3 ≤ k ∧
      ComputableInPolyTime f (encCSP encRel encNat) encCNF ∧
      (∀ F, F ∈ CSPSAT arity sem ↔ f F ∈ KSAT k) ∧
      (∀ F, (f F).numVars ≤ F.numVars) := by
  obtain ⟨f, k, hpoly, hmem, hvars, hwidth⟩ :=
    CSPSAT.exists_boundedWidth_reduction_toSAT encRel arity sem
  exact ⟨f, max 3 k, le_max_left 3 k, hpoly, fun F =>
    ⟨fun hF => ⟨fun c hc => (hwidth F c hc).trans (le_max_right 3 k), (hmem F).mp hF⟩,
      fun hF => (hmem F).mpr hF.2⟩, hvars⟩

/-- Schaefer SAT lower bounds [MITHardnessGroup2026SH, v2, §4, Corollary 4.1].
For a fixed finite Boolean constraint language outside the six Schaefer cases, SH is
equivalent to ruling out every fixed power saving in the exponent measured in occurring
variables for exact-arity satisfiability. The deterministic multitape model uses binary
variable labels, allows polynomial overhead in the encoded input length, and rejects malformed
constraint scopes. -/
theorem SH_iff_CSPSAT_numVars {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hHard : ¬ CSP.HasSchaeferPolymorphism arity sem) :
    SH ↔ ∀ p : ℝ, 0 < p → p < 1 →
      ¬DecidableInPowerExpTime (CSPSAT arity sem) (encCSP encRel encNat) CSP.numVars p := by
  constructor
  · intro hSH p hp hp₁ hsolver
    obtain ⟨f, C, hpoly, hmem, hsize⟩ :=
      exists_schaefer_reduction_from_threeSAT encRel arity sem hHard
    exact (SH_iff_KSAT le_rfl).mp hSH p hp hp₁
      (hsolver.of_polyTime_linear_reduction hpoly hmem (K := C) hsize hp.le)
  · intro h
    obtain ⟨f, k, hk, hpoly, hmem, hvars⟩ := exists_schaefer_reduction_to_ksat encRel arity sem
    apply (SH_iff_WeakKETH hk).mpr
    intro p hp hp₁ hsolver
    exact h p hp hp₁ (hsolver.of_polyTime_linear_reduction hpoly hmem (K := 1)
      (fun F => (hvars F).trans (by simp)) hp.le)

/-- The randomized counterpart of the Schaefer variable-count equivalence. Both reductions
preserve the bounded-error threshold through a single solver call. The hypothesis is on a fixed
finite Boolean language outside the six Schaefer cases, and the size parameter counts only
occurring variables. -/
theorem rSH_iff_CSPSAT_numVars {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hHard : ¬ CSP.HasSchaeferPolymorphism arity sem) :
    rSH ↔ ∀ p : ℝ, 0 < p → p < 1 →
      ¬SolvesWithErrorInPowerExpTime (ofSet (CSPSAT arity sem)) (encCSP encRel encNat)
        ErrorModel.bounded CSP.numVars p := by
  constructor
  · intro hSH p hp hp₁ hsolver
    obtain ⟨f, C, hpoly, hmem, hsize⟩ :=
      exists_schaefer_reduction_from_threeSAT encRel arity sem hHard
    exact (rSH_iff_KSAT le_rfl).mp hSH p hp hp₁
      (hsolver.of_polyTime_linear_reduction hpoly hmem (K := C) hsize hp.le)
  · intro h
    obtain ⟨f, k, hk, hpoly, hmem, hvars⟩ := exists_schaefer_reduction_to_ksat encRel arity sem
    apply (rSH_iff_WeakRKETH hk).mpr
    intro p hp hp₁ hsolver
    exact h p hp hp₁ (hsolver.of_polyTime_linear_reduction hpoly hmem (K := 1)
      (fun F => (hvars F).trans (by simp)) hp.le)

end Cslib.Complexity
