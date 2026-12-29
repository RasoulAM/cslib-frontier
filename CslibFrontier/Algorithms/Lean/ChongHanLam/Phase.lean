/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Requirements
import CslibFrontier.Foundations.Data.Finset.Lowest

/-!
# Chong–Han–Lam threads: a phase

A phase of a thread of [ChongHanLam2001] receives a set `I` of new forest edges and
turns the lists for the old forest into lists for the new one (§5.4, steps 1 to 3):

1. Lists are merged along the edges of `I` stored at both ends (`full`, `merged`). A
   merged list with more than `m` entries is dropped.
2. A merged list is dropped when it stores an edge of `I` at one end only (`Kept`).
   An entry is removed when its other entry is stored in a kept list, and that list is
   its own or a lighter edge is stored at both ends between the same two merged lists
   (`Redundant`).
   A list with no entry left below its threshold is dropped (`Survives`).
3. A list keeps entries with fewer than `c'` strictly lighter entries (`truncatedList`).
   This keeps at most `c'` entries when their weights are distinct. The threshold becomes
   the minimum of the old threshold and the lightest weight cut off (`newThreshold`).
   Entries at or above the new threshold are removed.

`step` is the resulting state. It is a function of the lists alone and does not mention
the forest. This file has the definitions and their membership and congruence lemmas;
that a phase preserves the requirements is proved in `Preservation.lean`.

The paper has `m = c ^ 2`, where `c` is the length bound before the phase. Here `m` is
a parameter, and `Preservation.lean` asks for `c ^ 2 ≤ m`, so that a program may test
against a larger bound.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.mergedList`: a list after merging.
* `Cslib.Algorithms.ChongHanLam.mergedThreshold`: the least threshold of the lists merged
  into it, the paper's `tmp-h`.
* `Cslib.Algorithms.ChongHanLam.cleanedList`: a merged list after step 2(b).
* `Cslib.Algorithms.ChongHanLam.step`: the lists after a phase.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §5.4.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph Finset

variable {V E W : Type*} [LinearOrder W]

section Step

variable (ends : E → Sym2 V) (w : E → W) (σ : State V E W) (I : Set E) (m c' : ℕ)

/-- The edges of `I` stored at both ends: the paper's full edges. -/
@[expose] def full : Set E :=
  {e | e ∈ I ∧ ∀ x ∈ ends e, (e, x) ∈ σ.darts}

/-- The groups after merging lists along full edges. -/
@[expose] def merged : Set E :=
  σ.group ∪ full ends σ I

omit [LinearOrder W] in
variable {ends σ} in
/-- With no new forest edge the groups stay. -/
theorem merged_empty : merged ends σ ∅ = σ.group :=
  Set.union_eq_self_of_subset_right fun _ h => absurd h.1 (Set.notMem_empty _)

open scoped Classical in
/-- The merged list of `u`. -/
noncomputable def mergedList (u : V) : Finset (E × V) :=
  {d ∈ σ.darts | Joins ends (merged ends σ I) u d.2}

/-- The least threshold at the stored ends of the merged list of `u`, and `⊤` for an
empty list: the paper's `tmp-h`. -/
@[expose] noncomputable def mergedThreshold (u : V) : WithTop W :=
  (mergedList ends σ I u).inf fun d => σ.threshold d.2

/-- The merged list of `u` has at most `m` entries and stores no edge of `I` at one end
only (steps 1(b) and 2(a)). -/
@[expose] def Kept (u : V) : Prop :=
  #(mergedList ends σ I u) ≤ m ∧ ∀ d ∈ mergedList ends σ I u, d.1 ∈ I → d.1 ∈ full ends σ I

/-- The entry `d` is removed in step 2(b): its other entry is stored in a kept list, and
either that list is its own, or a lighter edge is stored at both ends between the same
two merged lists. -/
@[expose] def Redundant (d : E × V) : Prop :=
  ∃ y, ends d.1 = s(d.2, y) ∧ (d.1, y) ∈ σ.darts ∧ Kept ends σ I m y ∧
    (Joins ends (merged ends σ I) d.2 y ∨
      ∃ e x' y', (e, x') ∈ σ.darts ∧ (e, y') ∈ σ.darts ∧ ends e = s(x', y') ∧
        Joins ends (merged ends σ I) d.2 x' ∧ Joins ends (merged ends σ I) y y' ∧
        w e < w d.1)

open scoped Classical in
/-- The merged list of `u` after step 2(b). -/
noncomputable def cleanedList (u : V) : Finset (E × V) :=
  {d ∈ mergedList ends σ I u | ¬Redundant ends w σ I m d}

/-- The merged list of `u` is kept and has an entry left below its threshold
(step 2(c)). -/
@[expose] def Survives (u : V) : Prop :=
  Kept ends σ I m u ∧
    ∃ d ∈ cleanedList ends w σ I m u, (w d.1 : WithTop W) < mergedThreshold ends σ I u

open scoped Classical in
/-- The entries of the cleaned list of `u` with fewer than `c'` lighter entries in it: its
`c'` lightest entries when its entries have distinct weights (step 3(a)). -/
noncomputable def truncatedList (u : V) : Finset (E × V) :=
  {d ∈ cleanedList ends w σ I m u |
    #{d' ∈ cleanedList ends w σ I m u | w d'.1 < w d.1} < c'}

open scoped Classical in
/-- The threshold after step 3(a). -/
@[expose] noncomputable def newThreshold (u : V) : WithTop W :=
  mergedThreshold ends σ I u ⊓
    (cleanedList ends w σ I m u \ truncatedList ends w σ I m c' u).inf
      fun d => (w d.1 : WithTop W)

open scoped Classical in
/-- The lists after a phase that receives the edges `I`, drops the merged lists with more
than `m` entries, and applies the rank cutoff `c'` and the new threshold. -/
@[expose] noncomputable def step : State V E W where
  darts := {d ∈ σ.darts | Survives ends w σ I m d.2 ∧
    d ∈ truncatedList ends w σ I m c' d.2 ∧
    (w d.1 : WithTop W) < newThreshold ends w σ I m c' d.2}
  group := merged ends σ I
  live := {u | Survives ends w σ I m u}
  threshold := newThreshold ends w σ I m c'

end Step

section Lists

variable {ends : E → Sym2 V} {w : E → W} {σ : State V E W} {I : Set E} {m c' : ℕ}

omit [LinearOrder W] in
/-- An edge of `I` is full when it is stored at both its ends. -/
theorem mem_full_iff {e : E} {p q : V} (h : ends e = s(p, q)) :
    e ∈ full ends σ I ↔ e ∈ I ∧ (e, p) ∈ σ.darts ∧ (e, q) ∈ σ.darts := by
  simp [full, h]

omit [LinearOrder W] in
/-- The merged list of `u` holds the entries stored at the vertices merged with `u`. -/
@[simp] theorem mem_mergedList {u : V} {d : E × V} :
    d ∈ mergedList ends σ I u ↔ d ∈ σ.darts ∧ Joins ends (merged ends σ I) u d.2 := by
  classical
  simp [mergedList]

omit [LinearOrder W] in
/-- Merged vertices have the same merged list. -/
theorem mergedList_congr {u v : V} (h : Joins ends (merged ends σ I) u v) :
    mergedList ends σ I u = mergedList ends σ I v := by
  ext d
  simp only [mem_mergedList]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

/-- Merged vertices have the same merged threshold. -/
theorem mergedThreshold_congr {u v : V} (h : Joins ends (merged ends σ I) u v) :
    mergedThreshold ends σ I u = mergedThreshold ends σ I v := by
  rw [mergedThreshold, mergedThreshold, mergedList_congr h]

/-- The merged threshold is at most the threshold at every stored end of the merged
list. -/
theorem mergedThreshold_le {u t : V} {f : E} (hd : (f, t) ∈ σ.darts)
    (h : Joins ends (merged ends σ I) u t) : mergedThreshold ends σ I u ≤ σ.threshold t :=
  Finset.inf_le (f := fun d : E × V => σ.threshold d.2) (b := (f, t))
    (mem_mergedList.2 ⟨hd, h⟩)

omit [LinearOrder W] in
/-- Merged vertices are kept together. -/
theorem kept_congr {u v : V} (h : Joins ends (merged ends σ I) u v)
    (hu : Kept ends σ I m u) : Kept ends σ I m v :=
  ⟨mergedList_congr h ▸ hu.1, mergedList_congr h ▸ hu.2⟩

/-- The cleaned list holds the entries of the merged list that step 2(b) leaves. -/
@[simp] theorem mem_cleanedList {u : V} {d : E × V} :
    d ∈ cleanedList ends w σ I m u ↔
      d ∈ mergedList ends σ I u ∧ ¬Redundant ends w σ I m d := by
  classical
  simp [cleanedList]

/-- Merged vertices have the same cleaned list. -/
theorem cleanedList_congr {u v : V} (h : Joins ends (merged ends σ I) u v) :
    cleanedList ends w σ I m u = cleanedList ends w σ I m v := by
  ext d
  simp only [mem_cleanedList, mergedList_congr h]

/-- The lists of merged vertices survive together. -/
theorem survives_congr {u v : V} (h : Joins ends (merged ends σ I) u v)
    (hu : Survives ends w σ I m u) : Survives ends w σ I m v := by
  obtain ⟨hk, d, hd, hlt⟩ := hu
  exact ⟨kept_congr h hk, d, cleanedList_congr h ▸ hd, mergedThreshold_congr h ▸ hlt⟩

/-- Step 3(a) keeps an entry of the cleaned list exactly when fewer than `c'` entries of
that list are strictly lighter. -/
@[simp] theorem mem_truncatedList {u : V} {d : E × V} :
    d ∈ truncatedList ends w σ I m c' u ↔ d ∈ cleanedList ends w σ I m u ∧
      #{d' ∈ cleanedList ends w σ I m u | w d'.1 < w d.1} < c' := by
  simp [truncatedList]

/-- A cleaned list whose entries have distinct weights is cut to at most `c'` entries. -/
theorem card_truncatedList_le {u : V}
    (h : Set.InjOn (fun d : E × V => w d.1) (cleanedList ends w σ I m u)) :
    #(truncatedList ends w σ I m c' u) ≤ c' :=
  ForMathlib.Finset.card_filter_card_lt_le _ (fun d : E × V => w d.1) h c'

/-- Merged vertices have the same truncated list. -/
theorem truncatedList_congr {u v : V} (h : Joins ends (merged ends σ I) u v) :
    truncatedList ends w σ I m c' u = truncatedList ends w σ I m c' v := by
  rw [truncatedList, truncatedList, cleanedList_congr h]

/-- Merged vertices have the same new threshold. -/
theorem newThreshold_congr {u v : V} (h : Joins ends (merged ends σ I) u v) :
    newThreshold ends w σ I m c' u = newThreshold ends w σ I m c' v := by
  rw [newThreshold, newThreshold, mergedThreshold_congr h, cleanedList_congr h,
    truncatedList_congr h]

/-- An entry is stored after the phase when it was stored before, its merged list
survives, the entry remains in the cleaned list with fewer than `c'` strictly lighter entries,
and its weight is below the new threshold. -/
theorem mem_darts_step {d : E × V} :
    d ∈ (step ends w σ I m c').darts ↔ d ∈ σ.darts ∧ Survives ends w σ I m d.2 ∧
      d ∈ truncatedList ends w σ I m c' d.2 ∧
      (w d.1 : WithTop W) < newThreshold ends w σ I m c' d.2 := by
  classical
  simp [step]

/-- Two length tests that keep the same merged lists give the same phase. -/
theorem step_congr_test {m' : ℕ}
    (h : ∀ u, #(mergedList ends σ I u) ≤ m ↔ #(mergedList ends σ I u) ≤ m') :
    step ends w σ I m c' = step ends w σ I m' c' := by
  classical
  have hk (u : V) : Kept ends σ I m u ↔ Kept ends σ I m' u := and_congr_left' (h u)
  have hr (d : E × V) : Redundant ends w σ I m d ↔ Redundant ends w σ I m' d := by
    simp only [Redundant, hk]
  have hc (u : V) : cleanedList ends w σ I m u = cleanedList ends w σ I m' u := by
    ext d
    rw [mem_cleanedList, mem_cleanedList, hr]
  have hs (u : V) : Survives ends w σ I m u ↔ Survives ends w σ I m' u := by
    simp only [Survives, hk, hc]
  have ht (u : V) : truncatedList ends w σ I m c' u = truncatedList ends w σ I m' c' u := by
    ext d
    rw [mem_truncatedList, mem_truncatedList, hc]
  have hn (u : V) : newThreshold ends w σ I m c' u = newThreshold ends w σ I m' c' u := by
    rw [newThreshold, newThreshold, hc, ht]
  unfold step
  congr 1
  · ext d
    simp only [Finset.mem_filter, hs, ht, hn]
  · exact Set.ext hs
  · exact funext hn

end Lists

end Cslib.Algorithms.ChongHanLam
