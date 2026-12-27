/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.FineGrained.ThreeOccurrenceReduction

/-!
# Bounded-occurrence counting lower bounds under deterministic and randomized #SH

The parsimonious occurrence splitter has linear output size in both the number of occurring
variables and the number of clauses. Precomposing a counter with the splitter transfers the
fixed-width counting lower bounds to formulas with at most three occurrences per variable.
The reduction preserves the exact count and uses a single call to the counter.

## Main results

* `Cslib.Complexity.SharpSH.not_computableInPowerExpTime_sharpThreeSATThree_numVars`:
  the bound measured in occurring variables.
* `Cslib.Complexity.SharpSH.not_computableInPowerExpTime_sharpThreeSATThree_length`:
  the bound measured in clauses.
* `Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_numVars`
  and `Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_length`:
  the bounded-error exact-output bounds in the same two measures.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private theorem sharpThreeSATThree_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) {μ : CNF ℕ → ℕ} {K : ℕ}
    (hsize : ∀ φ, μ (toThreeSATThree φ) ≤ K * φ.length + K) :
    (SharpSH → ¬ComputableInPowerExpTime SharpThreeSATThree encCNF encNat μ p) ∧
    (rSharpSH → ¬ComputesWithErrorInPowerExpTime SharpThreeSATThree encCNF encNat (1 / 3) μ p) := by
  have hcomp : SharpThreeSATThree ∘ toThreeSATThree = SharpKSAT 3 := by
    rw [SharpKSAT_three]
    exact funext sharpThreeSATThree_toThreeSATThree
  have hbound (φ : CNF ℕ) : (μ (toThreeSATThree φ) + 1 : ℝ) ≤
      (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hn : μ (toThreeSATThree φ) + 1 ≤ (K + 1) * (φ.numVars + φ.length + 1) := by
      calc
        _ ≤ K * (φ.length + 1) + 1 := by
          simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add_right (hsize φ) 1
        _ ≤ K * (φ.numVars + φ.length + 1) + (φ.numVars + φ.length + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left K (by omega)) (by omega)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    exact_mod_cast hn
  constructor
  · intro h hsolver
    apply (SharpSH_iff_SharpKSAT (k := 3) le_rfl).mp h p hp hp1
    simpa only [hcomp, one_mul] using
      hsolver.comp_polyTime computableInPolyTime_toThreeSATThree (K := K) hbound zero_le_one hp.le
  · intro h hsolver
    apply (rSharpSH_iff_SharpKSAT (k := 3) le_rfl).mp h p hp hp1
    simpa only [hcomp, one_mul] using
      hsolver.of_polyTime_reduction computableInPolyTime_toThreeSATThree
        (K := K) hbound zero_le_one hp.le

private theorem sharpThreeSATThree_numVars_bound (φ : CNF ℕ) :
    (toThreeSATThree φ).numVars ≤ 3 * φ.length + 3 :=
  (numVars_toThreeSATThree_le_mul_length φ).trans (Nat.le_add_right _ 3)

private theorem sharpThreeSATThree_length_bound (φ : CNF ℕ) :
    (toThreeSATThree φ).length ≤ 4 * φ.length + 4 :=
  (length_toThreeSATThree_le_mul_length φ).trans (by omega)

/-- Under #SH, exact model counting in width-three SAT with at most three literal occurrences
per variable admits no fixed power saving in the exponent measured in occurring variables. -/
theorem SharpSH.not_computableInPowerExpTime_sharpThreeSATThree_numVars (h : SharpSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬ComputableInPowerExpTime SharpThreeSATThree encCNF encNat CNF.numVars p :=
  (sharpThreeSATThree_lower_bounds hp hp1 sharpThreeSATThree_numVars_bound).1 h

/-- Under #SH, exact model counting in width-three SAT with at most three literal occurrences
per variable admits no fixed power saving in the exponent measured in clauses. -/
theorem SharpSH.not_computableInPowerExpTime_sharpThreeSATThree_length (h : SharpSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬ComputableInPowerExpTime SharpThreeSATThree encCNF encNat List.length p :=
  (sharpThreeSATThree_lower_bounds hp hp1 sharpThreeSATThree_length_bound).1 h

/-- Under randomized #SH, a native multitape counter that returns the exact binary count with
probability at least two thirds on each input has no fixed positive exponent power below one
in the number of occurring variables of width-three formulas with at most three literal
occurrences per variable. -/
theorem rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_numVars
    (h : rSharpSH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ComputesWithErrorInPowerExpTime SharpThreeSATThree encCNF encNat (1 / 3) CNF.numVars p :=
  (sharpThreeSATThree_lower_bounds hp hp1 sharpThreeSATThree_numVars_bound).2 h

/-- Under randomized #SH, the same bounded-error exact-count lower bound holds in the number
of clauses. Both bounds include seed preparation and apply on every seed. -/
theorem rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_length
    (h : rSharpSH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ComputesWithErrorInPowerExpTime SharpThreeSATThree encCNF encNat (1 / 3) List.length p :=
  (sharpThreeSATThree_lower_bounds hp hp1 sharpThreeSATThree_length_bound).2 h

private example (h : rSharpSH) :
    ¬ComputesWithErrorInPowerExpTime SharpThreeSATThree encCNF encNat (1 / 3) List.length (3 / 4) :=
  h.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_length (by norm_num) (by norm_num)

end Cslib.Complexity
