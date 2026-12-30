/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableDoubling
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Computability.PRAM.BatchDoubling
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Assigning whole tables

A view extends each table to all natural numbers. After an assignment it is useful to
choose that extension anew, so subsequent computations can use total functions directly.
In particular pointer doubling on a closed table can use the original total pointer map.

## Main results

* `Tables.assign_spec` replaces one table with the values of a family of terms.
* `Tables.min_spec` replaces two tables with window minima and doubled pointers.
-/

public section

namespace Cslib.PRAM.Tables

open Function Cslib.FunctionalGraph

variable {ι : Type*} {len : ι → ℕ} {M P w : ℕ} {ρ : ι → ℕ → ℕ}
  {memory after : Memory M w} {T : Tables len M}

/-- A memory as a table view with zeros outside each table. -/
def read (T : Tables len M) (memory : Memory M w) (a : ι) (x : ℕ) : ℕ :=
  if hx : x < len a then (memory ((T.block a).cell ⟨x, hx⟩)).val else 0

/-- The view read from memory describes its entries. -/
theorem holds_read (T : Tables len M) (memory : Memory M w) : T.Holds (T.read memory) memory :=
  fun _ x => by rw [read, dite_eq_left x.isLt]

variable [DecidableEq ι]

/-- An assignment changing two tables can choose any extensions of their new contents. -/
theorem Holds.update₂ (h : T.Holds ρ memory) {a b : ι}
    (frame : Modifies (Set.range (T.block a).cell ∪ Set.range (T.block b).cell) memory after)
    {f g : ℕ → ℕ} (ha : ∀ i, (after ((T.block a).cell i)).val = f i)
    (hb : ∀ i, (after ((T.block b).cell i)).val = g i) :
    T.Holds (update (update ρ a f) b g) after := by
  intro c x
  by_cases hcb : c = b
  · subst c
    rw [update_self]
    exact hb x
  rw [update_of_ne hcb]
  by_cases hca : c = a
  · subst c
    rw [update_self]
    exact ha x
  rw [update_of_ne hca, frame.eqOn (Disjoint.union_left (T.disjoint (Ne.symm hca))
    (T.disjoint (Ne.symm hcb))) ⟨x, rfl⟩, h]

/-- Assign one table from terms evaluated on the previous snapshot. -/
def assign (T : Tables len M) (a : ι) (term : ℕ → TableTerm ι) : Program P :=
  .stage ((T.block a).write fun i => (term i).compile fun b => (T.block b).base)

/-- The cost of an assignment with one processor per entry. -/
@[expose] def assignLimit (n M steps registers : ℕ) : Usage :=
  ⟨steps + 3, 1 + n * (steps + 2), M + n * (registers + 1)⟩

/-- Assign a whole table. Values of `f` outside the table are unrestricted. -/
theorem assign_spec {a : ι} (h : T.Holds ρ memory) (lanes : len a ≤ P)
    (width : M ≤ 2 ^ w) {term : ℕ → TableTerm ι} {f : ℕ → ℕ} {t r : ℕ}
    (spec : ∀ i < len a, (term i).Safe len w ρ ∧ (term i).den ρ = f i ∧
      (term i).steps ≤ t ∧ (term i).registers ≤ r) (rule : WriteRule) :
    (T.assign a term : Program P).FramedSpec rule memory (Set.range (T.block a).cell)
      (assignLimit (len a) M t r) (T.Holds (update ρ a f)) := by
  have eval (i : Fin (len a)) :
      Evaluates memory ((term i).compile fun b => (T.block b).base) (f i) t r := by
    obtain ⟨safe, eq, ht, hr⟩ := spec i i.isLt
    rw [← eq]
    exact (h.evaluates width safe).mono ht hr
  refine ((T.block a).write_spec lanes (fun i => Fin.val_lt_of_le _ width) eval rule).withFrame.map
    ?_
  rintro m ⟨frame, values⟩
  simpa only [update_idem] using
    h.update₂ (a := a) (b := a) (f := f) (g := f) (by rwa [Set.union_self]) values values

/-- Minimum doubling with a fixed number of rounds. -/
def minima (T : Tables len M) (a b : ι) (R : ℕ) : Program P :=
  T.batches (List.replicate R (Batch.double len TableTerm.min a b))

/-- Cost of `R` rounds on two length-`n` tables. -/
@[expose] def minLimit (n M R : ℕ) : Usage :=
  ⟨R * 17, R * (1 + (n + n) * 16), M + (n + n) * 4⟩

/-- Simultaneously obtain the window minima and the iterated pointers in their own tables.
The pointer map need only preserve the common index range. -/
theorem min_spec {a b : ι} {n : ℕ} (h : T.Holds ρ memory) (hne : a ≠ b)
    (ha : len a = n) (hb : len b = n) (lanes : n + n ≤ P) (width : M ≤ 2 ^ w)
    (closed : ∀ x < n, ρ b x < n) (R : ℕ) (rule : WriteRule) :
    (T.minima a b R : Program P).FramedSpec rule memory
      (Set.range (T.block a).cell ∪ Set.range (T.block b).cell) (minLimit n M R)
      (T.Holds (update (update ρ a (Doubling.window min (ρ b) (ρ a) R)) b ((ρ b)^[2 ^ R]))) := by
  subst n
  have same : Batch.double len TableTerm.min a b =
      Batch.double (fun _ => len a) TableTerm.min a b := by simp only [Batch.double, hb]
  rw [minima, same]
  have run := Batch.reduce_min hne rfl hb ((T.block a).length_le.trans width) closed R
  refine (T.batches_spec lanes width h run rule (k := R) (by simp [Batch.reduce])).mono
    ?_ le_rfl (fun _ done => done)
  refine Set.iUnion₂_subset fun bs hs => targets_subset fun c hc => ?_
  rw [(List.mem_replicate.1 hs).2] at hc
  rcases List.mem_pair.1 hc with rfl | rfl
  exacts [Set.subset_union_left, Set.subset_union_right]

end Cslib.PRAM.Tables
