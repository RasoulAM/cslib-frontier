/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting complete weight words and transporting the forest

Two stable digit sorts order full unsigned words, without storing a
record ID alongside the full word. The resulting permutation maps
ranks to original slots. Walks are invariant under this renaming, even
in a strict weight prefix. This identifies forest membership slot by slot.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Weighted

open Multigraph

variable {n m B : ℕ} {wt : Fin m → ℕ} {ends : Fin m → Sym2 (Fin n)}

/-- Least significant digit, in the original order. -/
@[expose] def low (B : ℕ) (wt : Fin m → ℕ) (e : Fin m) : ℕ := wt e % B

/-- Most significant digit, read through the first permutation. -/
@[expose] noncomputable def high (B : ℕ) (wt : Fin m → ℕ) (i : Fin m) : ℕ :=
  wt (Tuple.sort (low B wt) i) / B

/-- The original record which occupies a given rank. -/
@[expose] noncomputable def order (B : ℕ) (wt : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  (Tuple.sort (high B wt)).trans (Tuple.sort (low B wt))

private theorem by_digits {x y : ℕ} (le : x / B ≤ y / B)
    (tie : x / B = y / B → x % B ≤ y % B) : x ≤ y := by
  rcases le.lt_or_eq with lt | eq
  · exact le_of_not_gt fun hy => lt.not_ge (Nat.div_le_div_right hy.le)
  · have h := Nat.add_le_add_right (tie eq) (B * (x / B))
    rw [Nat.mod_add_div, eq, Nat.mod_add_div] at h
    exact h

private theorem monotone_order (wt : Fin m → ℕ) : Monotone (wt ∘ order B wt) := by
  intro i j h
  apply by_digits (Tuple.monotone_sort (high B wt) h)
  intro tie
  exact Tuple.monotone_sort (low B wt) (Tuple.isStable_sort (high B wt) h tie)

theorem strict_order (inj : Function.Injective wt) :
    StrictMono (wt ∘ order B wt) :=
  (monotone_order (B := B) wt).strictMono_of_injective (inj.comp (order B wt).injective)

theorem joins_perm (p : Equiv.Perm (Fin m)) {S F : Set (Fin m)}
    (agree : ∀ e, e ∈ S ↔ p e ∈ F) (x y : Fin n) :
    Joins (ends ∘ p) S x y ↔ Joins ends F x y := by
  constructor
  · exact fun h => h.lift id (fun e he _ _ eq => Joins.of_mem ((agree e).1 he) eq)
  · intro h
    refine h.lift id ?_
    intro e he a b eq
    obtain ⟨i, rfl⟩ := p.surjective e
    exact Joins.of_mem ((agree i).2 he) eq

/-- At every rank, the original and ranked problems have exactly the same
lighter-edge connectivity and hence exactly the same greedy decision. -/
theorem mem_forest (p : Equiv.Perm (Fin m)) (sorted : StrictMono (wt ∘ p))
    (i : Fin m) :
    i ∈ msf (ends ∘ p) (fun j : Fin m => j.val) Finset.univ ↔
      p i ∈ msf ends wt Finset.univ := by
  induction h : ends (p i) using Sym2.ind with | _ x y =>
  rw [mem_msf_iff _ (show (ends ∘ p) i = s(x, y) from h), mem_msf_iff _ h]
  refine and_congr (by simp) (not_congr (joins_perm p ?_ _ _))
  intro j
  simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  exact sorted.lt_iff_lt.symm

end Cslib.PRAM.ComponentLabeling.Weighted
