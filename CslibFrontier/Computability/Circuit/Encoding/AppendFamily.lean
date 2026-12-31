/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Algebra.BigOperators.Fin

/-!
# Shared-input parallel family concatenation (`Circuit.appendFamily`)

Bundles `k` shared-input circuits of uniform output width `m` into one `k * m`-output circuit
over an arbitrary `Signature`, together with its block-wise and list-flattened evaluation laws,
exact gate-count and depth bounds, and raw-code agreement with `Circuit.appendCodes`.

Extracted from `CslibFrontier.Computability.Circuit.Encoding.LogSpace` (which re-exports this
module) so circuit constructions outside logspace uniformity can reuse `Circuit.appendFamily`
without importing Turing-machine logspace infrastructure.

## Main definitions

* `Cslib.Circuits.Circuit.appendFamily`: bundle `k` shared-input circuits of `m` outputs into one
  `k * m`-output circuit.

## Main results

* `Cslib.Circuits.Circuit.block_eval_appendFamily`: block `j` of `appendFamily cs` evaluates to
  `(cs j).eval I x`.
* `Cslib.Circuits.Circuit.ofFn_eval_appendFamily`: `List.ofFn` evaluation flattens component
  outputs in order.
* `Cslib.Circuits.Circuit.size_appendFamily`, `Cslib.Circuits.Circuit.size_appendFamily_uniform`:
  exact gate count of `appendFamily cs`.
* `Cslib.Circuits.Circuit.depth_appendFamily_le`: depth bound from any uniform bound on components.
* `Cslib.Circuits.Circuit.code_appendFamily`: serialized code equals `appendCodes` of component
  codes.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Circuit

variable {σ : Signature} {U : Type*}

/-- Bundle `k` shared-input circuits of `m` outputs each into a single `k * m`-output circuit. -/
@[expose] def appendFamily {n m : ℕ} : {k : ℕ} → (Fin k → Circuit σ n m) → Circuit σ n (k * m)
  | 0, _ => wiring σ (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul m) i))
  | k + 1, cs =>
    (wiring σ (Fin.cast (Nat.succ_mul k m))).comp
      ((appendFamily (fun j => cs j.castSucc)).append (cs (Fin.last k)))

/-- Block `j` of `appendFamily cs` evaluates to `(cs j).eval I x`. -/
theorem block_eval_appendFamily (I : Interpretation σ U) {n m k : ℕ}
    (cs : Fin k → Circuit σ n m) (x : Fin n → U) (j : Fin k) :
    BitString.block ((appendFamily cs).eval I x) j = (cs j).eval I x := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    funext i
    simp only [BitString.block_apply, appendFamily, eval_comp, eval_wiring, eval_append,
      Function.comp_apply]
    refine j.lastCases ?_ fun j' => ?_
    · rw [show Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (Fin.last k, i)) =
          Fin.natAdd (k * m) i from Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]),
        Fin.append_right]
    · rw [show Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (j'.castSucc, i)) =
          Fin.castAdd m (finProdFinEquiv (j', i)) from Fin.ext (by simp [finProdFinEquiv]),
        Fin.append_left]
      exact congrFun (ih (fun t => cs t.castSucc) j') i

/-- Evaluating `appendFamily cs` concatenates the component output lists in order. -/
theorem ofFn_eval_appendFamily (I : Interpretation σ U) {n m k : ℕ}
    (cs : Fin k → Circuit σ n m) (x : Fin n → U) :
    List.ofFn ((appendFamily cs).eval I x) =
      (List.ofFn fun j => List.ofFn ((cs j).eval I x)).flatten := by
  rw [← BitString.blocksEquiv_symm_block ((appendFamily cs).eval I x),
    BitString.ofFn_blocksEquiv_symm]
  simp only [block_eval_appendFamily]

/-- The gate count of `appendFamily cs` is the sum of the component gate counts. -/
theorem size_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).size = ∑ j : Fin k, (cs j).size := by
  induction k with
  | zero => simp [appendFamily]
  | succ k ih =>
    simp only [appendFamily, size_comp, size_wiring, size_append, add_zero,
      ih (fun j => cs j.castSucc), Fin.sum_univ_castSucc]

/-- When every component has size `s`, `appendFamily cs` has `k * s` gates. -/
theorem size_appendFamily_uniform {n m k s : ℕ} (cs : Fin k → Circuit σ n m)
    (hs : ∀ j, (cs j).size = s) : (appendFamily cs).size = k * s := by
  simp [size_appendFamily, hs]

/-- The depth of `appendFamily cs` is bounded by any uniform bound on its components. -/
theorem depth_appendFamily_le {n m k D : ℕ} (cs : Fin k → Circuit σ n m)
    (hD : ∀ j, (cs j).depth ≤ D) : (appendFamily cs).depth ≤ D :=
  match k, cs, hD with
  | 0, _, _ => by simp [appendFamily]
  | k + 1, cs, hD => (depth_comp_le _ _).trans <| by
      simpa [depth_wiring] using (depth_append_le _ _).trans
        (max_le (depth_appendFamily_le (fun j => cs j.castSucc) fun j => hD j.castSucc)
          (hD (Fin.last k)))

/-- The serialized code of `appendFamily cs` equals `appendCodes` of the component codes. -/
theorem code_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).code = appendCodes n (List.ofFn fun j => (cs j).code) := by
  induction k with
  | zero => simp [appendFamily, code_wiring]
  | succ k ih =>
    rw [appendFamily, code_comp,
      show (wiring σ (Fin.cast (Nat.succ_mul k m))).code = ([], List.range ((k + 1) * m)) by
        simpa using code_wiring_eq_map (σ := σ) (f := Fin.cast (Nat.succ_mul k m))
          (g := _root_.id) fun _ => rfl,
      compCode_range_left n ((k + 1) * m) _ (by simp [Circuit.code, Nat.succ_mul]),
      code_append, ih (fun j => cs j.castSucc), List.ofFn_succ_last, appendCodes_append_singleton]

end Cslib.Circuits.Circuit
