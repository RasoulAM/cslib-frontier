/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
public import Mathlib.Algebra.Field.ZMod

/-!
# Explicit generator matrices

Definitions 6.3.4–5 and Exercise 6.9 of [GuruswamiRudraSudan2025]. Entries are natural-number
symbol labels. A machine sees the length too, so a single machine works across the family.
For Reed–Solomon codes use all elements of a prime field in residue order.
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {k : ℕ → ℕ}

/-- Generator-matrix version of explicitness. Unary length funds output of all the rows. -/
def IsExplicitGenerator (G : ∀ n, Fin (k n) → Fin n → ℕ) : Prop :=
  ComputableInPolyTime (fun n => List.ofFn fun i => List.ofFn (G n i))
    encUnary (encList (encList encNat))

/-- Strong explicitness. Length and both zero-based indices are binary. Invalid indices
may return any value. For `k n ≤ n` the input has logarithmic length. -/
def IsStronglyExplicitGenerator (G : ∀ n, Fin (k n) → Fin n → ℕ) : Prop :=
  ∃ f : ℕ × ℕ × ℕ → ℕ, ComputableInPolyTime f (encProd encNat (encProd encNat encNat)) encNat ∧
    ∀ n (i : Fin (k n)) (j : Fin n), f (n, i, j) = G n i j

/-- Enumerating the two index ranges converts random access into a full matrix when the
dimension is polynomial-time computable in unary. -/
theorem IsStronglyExplicitGenerator.explicit {G : ∀ n, Fin (k n) → Fin n → ℕ}
    (hg : IsStronglyExplicitGenerator G) (hk : ComputableInPolyTime k encUnary encUnary) :
    IsExplicitGenerator G := by
  obtain ⟨f, hf, h⟩ := hg
  have he : (fun n => List.ofFn fun i => List.ofFn (G n i)) =
      fun n => (List.range (k n)).map fun i => (List.range n).map fun j => f (n, i, j) := by
    funext n
    simp only [List.map_range_eq_ofFn, h]
  rw [IsExplicitGenerator, he]
  polytime

/-- One machine supplies all Vandermonde entries. Composite lengths use the same total
modular calculation, without claiming a field or distance guarantee. -/
theorem stronglyExplicitGenerator_powMod (k : ℕ → ℕ) :
    IsStronglyExplicitGenerator (k := k) (fun n i j => powMod n j i) := by
  refine ⟨fun p => powMod p.1 p.2.2 p.2.1, ?_, fun _ _ _ => rfl⟩
  apply computableInPolyTime_powMod <;> polytime

/-- Exercise 6.9 for full prime lengths. The machine output is the generator entry of
the chapter's polynomial encoder, obtained by encoding the corresponding basis vector. -/
theorem powMod_eq_reedSolomonEncode_single {p k : ℕ} [Fact p.Prime] (i : Fin k) (j : Fin p) :
    powMod p j i = (reedSolomonEncode (fun t : Fin p => (t.val : ZMod p)) k
      (Pi.single i 1) j).val := by
  rw [reedSolomonEncode_eval_eq_sum, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul, ← natCast_powMod (NeZero.ne p), ZMod.val_natCast,
      powMod_of_ne_zero (NeZero.ne p), Nat.mod_mod]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, zero_mul]
  · simp

end Cslib.Code
