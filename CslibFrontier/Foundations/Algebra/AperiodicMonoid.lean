/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Aperiodic monoids

Defines aperiodic (group-free) monoids (`Cslib.IsAperiodicMonoid`)—monoids in which every
element's powers eventually stabilize (`m ^ (t + 1) = m ^ t`)—together with the power-stabilization
lemma `Cslib.pow_eq_of_pow_succ_eq`.

Shared between the Barrington–Thérien `AC⁰` characterization
(`CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic`) and Schützenberger's theorem
for star-free languages (`CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger`).

## Main definitions

* `Cslib.IsAperiodicMonoid`: a monoid in which every element satisfies `m ^ (t + 1) = m ^ t`
  for some `t : ℕ`.

## Main results

* `Cslib.pow_eq_of_pow_succ_eq`: once `m ^ (t + 1) = m ^ t`, every higher power `m ^ k`
  (`t ≤ k`) equals `m ^ t`.
* `Cslib.exists_idempotent_pow`: every element of a finite monoid has a positive idempotent power.

## References

* [M. P. Schützenberger, *On finite monoids having only trivial subgroups*][Schutzenberger1965]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of
  NC¹*][BarringtonTherien1988]
-/

public section

namespace Cslib

/-- A monoid `M` is *aperiodic* (group-free) if every element's powers eventually stabilize:
for every `m : M`, there exists `t : ℕ` with `m ^ (t + 1) = m ^ t`
[Schutzenberger1965] [BarringtonTherien1988]. -/
@[expose] def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ m : M, ∃ t : ℕ, m ^ (t + 1) = m ^ t

/-- Once the powers of `m` stabilize at exponent `t` (`m ^ (t + 1) = m ^ t`), every higher power
`m ^ k` (`t ≤ k`) equals `m ^ t`. -/
theorem pow_eq_of_pow_succ_eq {M : Type*} [Monoid M] {m : M} {t : ℕ}
    (h : m ^ (t + 1) = m ^ t) : ∀ k : ℕ, t ≤ k → m ^ k = m ^ t := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => rw [Nat.add_zero]
  | succ r ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]

/-- Every element of a finite monoid has a positive idempotent power
(`IsIdempotentElem (b ^ k)`, i.e. `b ^ k * b ^ k = b ^ k`). -/
theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (b : M) :
    ∃ k : ℕ, 0 < k ∧ IsIdempotentElem (b ^ k) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  let p : ℕ := j - i
  have hstep (n : ℕ) (hn : i + 1 ≤ n) : b ^ (n + p) = b ^ n := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show i + 1 + r + p = j + 1 + r by omega, pow_add, ← hij, ← pow_add]
  have hmul (t n : ℕ) (hn : i + 1 ≤ n) : b ^ (n + t * p) = b ^ n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hstep (n + t * p) (by omega), ih]
  refine ⟨(i + 1) * p, Nat.mul_pos (Nat.succ_pos i) (by omega), ?_⟩
  rw [IsIdempotentElem, ← pow_add]
  exact hmul (i + 1) ((i + 1) * p) (Nat.le_mul_of_pos_right (i + 1) (by omega))

end Cslib
