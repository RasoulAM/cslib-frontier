/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.IdemAlg
public import Mathlib.Basic.Rel

/-!
# Congruences, Simplicity, and Cyclic Relations on Idempotent Algebras

Shared definitions and elementary shift lemmas used by both the simple absorption-free branch
(`CslibFrontier.Logics.Polymorphism.Cyclic.Affine`) and the main cyclic-term induction
(`CslibFrontier.Logics.Polymorphism.Cyclic`).

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsCong`: congruence relation on an idempotent algebra `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.IsSimple`: simplicity of an idempotent algebra `A`.
* `Cslib.Logic.Polymorphism.IdemAlg.rot`, `Cslib.Logic.Polymorphism.IdemAlg.rotTuple`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCyclicRel`: one-step cyclic shift and cyclic relations
  [Barto and Kozik][BartoKozik2012], Section 4.1 Definition 4.3 (p. 19).

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.rotTuple_iterate_apply`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCyclicRel.shift_mem`: iterated cyclic shift formula and
  closure of cyclic relations under arbitrary cyclic shifts.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
-/

public section

namespace Cslib.Logic.Polymorphism.IdemAlg

/-- Congruence predicate on an idempotent algebra `A`. -/
@[expose] def IsCong {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (θ : SetRel α α) : Prop :=
  Equivalence (fun a b => (a, b) ∈ θ) ∧ (A.prod A).IsSubalg θ

/-- `A` is simple if its only congruences are equality (`SetRel.id`) and `Set.univ`. -/
@[expose] def IsSimple {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) : Prop :=
  ∀ θ : SetRel α α, A.IsCong θ → θ = SetRel.id ∨ θ = Set.univ

/-- One-step cyclic successor on `Fin k`. -/
@[expose] def rot {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- One-step cyclic left shift of a `k`-tuple. -/
@[expose] def rotTuple {α : Type*} {k : ℕ} (x : Fin k → α) : Fin k → α :=
  fun i => x (rot i)

/-- A `k`-ary relation `R ⊆ Fin k → α` is cyclic if it is closed under `rotTuple`
[Barto and Kozik][BartoKozik2012], Section 4.1 Definition 4.3 (p. 19). -/
@[expose] def IsCyclicRel {α : Type*} {k : ℕ} (R : Set (Fin k → α)) : Prop :=
  ∀ x ∈ R, rotTuple x ∈ R

/-- Coordinate formula for the `m`-fold iterate of `rotTuple`. -/
theorem rotTuple_iterate_apply {α : Type*} {p : ℕ} (m : ℕ)
    (x : Fin p → α) (i : Fin p) :
    (rotTuple^[m] x) i = x ⟨(i.val + m) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  induction m generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', rotTuple, ih]
    refine congrArg x (Fin.ext ?_)
    simp only [rot, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc]

/-- A cyclic `p`-ary relation is closed under arbitrary cyclic shifts `i ↦ x ((i + k) % p)`. -/
theorem IsCyclicRel.shift_mem {α : Type*} {p : ℕ} {R : Set (Fin p → α)}
    (hcyc : IsCyclicRel R) (k : ℕ) {x : Fin p → α} (hx : x ∈ R) :
    (fun i : Fin p => x ⟨(i.val + k) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∈ R := by
  suffices rotTuple^[k] x ∈ R by
    rwa [show (fun i : Fin p => x ⟨(i.val + k) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) =
        rotTuple^[k] x from funext fun i => (rotTuple_iterate_apply k x i).symm]
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hcyc _ ih

end Cslib.Logic.Polymorphism.IdemAlg
