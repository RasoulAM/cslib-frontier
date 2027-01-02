/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Qubits
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# The `n`-qubit GHZ state

Defines the `n`-qubit Greenberger-Horne-Zeilinger (GHZ / cat) state
`|GHZ_n⟩ = (|0^n⟩ + |1^n⟩) / √2` in `Cslib.Quantum.Qubits n` (`Cslib.Quantum.ghzState`), together
with its coordinate formula (`Cslib.Quantum.ghzState_apply`) and unit-norm proof for `n ≥ 1`
(`Cslib.Quantum.norm_ghzState`).

## Main definitions

* `Cslib.Quantum.ghzState`: the `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`.

## Main results

* `Cslib.Quantum.ghzState_apply`: coordinate evaluation of `ghzState n`.
* `Cslib.Quantum.norm_ghzState`: `‖ghzState n‖ = 1` for all `n ≥ 1`.

## References

* Hoisted from `CslibFrontier/Computability/Circuit/Quantum/TopologicalDepthLB.lean`, originally
  authored by Johannes Bausch.
-/

public section

namespace Cslib.Quantum

/-- The `n`-qubit GHZ / cat state `(|0^n⟩ + |1^n⟩) / √2`. -/
noncomputable def ghzState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x =>
    if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- Coordinate evaluation of the `n`-qubit GHZ state `ghzState n`. -/
@[simp, scoped grind =]
theorem ghzState_apply (n : ℕ) (x : Fin n → Bool) :
    (ghzState n).ofLp x =
      if x = (fun _ => false) ∨ x = (fun _ => true) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [ghzState]

/-- For `n ≥ 1`, the `n`-qubit GHZ state has unit norm. -/
@[scoped grind =]
theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ {(fun _ => false), (fun _ => true)}) fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [ghzState_apply, hx.1, hx.2],
    Finset.sum_pair fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)]
  simp only [ghzState_apply, true_or, or_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Cslib.Quantum
