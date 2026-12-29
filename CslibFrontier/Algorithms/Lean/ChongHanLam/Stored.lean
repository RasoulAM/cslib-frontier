/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Phase
public import CslibFrontier.Foundations.Combinatorics.Multigraph.CircularLists
public import Mathlib.Dynamics.PeriodicPts.Defs
import CslibFrontier.Foundations.GroupTheory.Perm.CyclePeriod
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-!
# Chong–Han–Lam threads: lists stored as circular lists of entries

The lists of a thread of [ChongHanLam2001] are circular linked lists (§4). Here an entry
`d` stands for the edge `edge d` at its end `pt d`, and the entry `mate d` for the same
edge at its other end (`IsEntries`). A set `D` of stored entries and a permutation `next`,
which gives the successor in a list, store the lists (`Stores`). This file states the two
changes that one phase (`step`) makes to such lists, and reads the lists and the tests of
the phase on the cycles of the merged lists (`Stores.kept_pt_iff`, `Stores.redundant_iff`,
`Stores.mem_cleanedList_pt`, `Stores.card_filter_cleanedList_pt`). The two changes:

* the merging of step 1(a) of procedure Thread i is one exchange of successors across the
  edges stored at both ends (`Stores.isListing_merged`), as in §3.3, when these edges
  close no circuit;
* the entries that survive steps 1(b) to 3, each linked to the next larger survivor of its
  merged list and the largest to the least, store the lists after the phase
  (`Stores.step`). The paper does not fix this order: it leaves the relinking to standard
  list techniques (proof of Lemma 6.1).

No pointers, machine or time: the lists are the cycles of a permutation.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.IsEntries`: entries of edges and their mates.
* `Cslib.Algorithms.ChongHanLam.Stores`: circular lists of entries store the lists of a
  thread.
* `Cslib.Algorithms.ChongHanLam.IsCross`: the exchange across the edges stored at both
  ends.

## Main results

* `Cslib.Algorithms.ChongHanLam.Stores.isListing_merged`: merging by exchanging
  successors.
* `Cslib.Algorithms.ChongHanLam.Stores.step`: the lists after a phase.
* `Cslib.Algorithms.ChongHanLam.Stores.mem_mergedList_pt`,
  `Cslib.Algorithms.ChongHanLam.Stores.kept_pt_iff`,
  `Cslib.Algorithms.ChongHanLam.Stores.redundant_iff`,
  `Cslib.Algorithms.ChongHanLam.Stores.mem_cleanedList_pt`,
  `Cslib.Algorithms.ChongHanLam.Stores.card_filter_cleanedList_pt`: the lists and the
  tests of a phase, read on the cycles of the merged lists.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3.3, §4, §5.4 and the proof of Lemma 6.1.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph Equiv Equiv.Perm Function Finset Cslib.ForMathlib.Equiv.Perm

variable {V E W δ : Type*} [LinearOrder W]

/-- Entries of edges: `d` is the edge `edge d` at its end `pt d`, and `mate d` is the same
edge at its other end. -/
structure IsEntries (ends : E → Sym2 V) (edge : δ → E) (pt : δ → V) (mate : δ → δ) :
    Prop where
  /-- Mates are entries of one edge. -/
  edge_mate (d : δ) : edge (mate d) = edge d
  /-- An entry and its mate are at the two ends of their edge. -/
  ends_edge (d : δ) : ends (edge d) = s(pt d, pt (mate d))
  /-- An edge has no entries other than an entry and its mate. -/
  eq_or_eq_mate {d d' : δ} : edge d' = edge d → d' = d ∨ d' = mate d

omit [LinearOrder W] in
/-- The mate of the mate is the entry. -/
theorem IsEntries.mate_mate {ends : E → Sym2 V} {edge : δ → E} {pt : δ → V} {mate : δ → δ}
    (he : IsEntries ends edge pt mate) (d : δ) : mate (mate d) = d :=
  (he.eq_or_eq_mate (he.edge_mate d).symm).elim (fun h => (congrArg mate h.symm).trans h.symm)
    Eq.symm

omit [LinearOrder W] in
/-- An entry of an edge that is not a loop is determined by its edge and its vertex. -/
theorem IsEntries.dart_inj {ends : E → Sym2 V} {edge : δ → E} {pt : δ → V} {mate : δ → δ}
    (he : IsEntries ends edge pt mate) {x y : δ} (hx : pt (mate x) ≠ pt x)
    (hedge : edge x = edge y) (hpt : pt x = pt y) : x = y := by
  rcases he.eq_or_eq_mate hedge with heq | heq
  · exact heq
  · refine absurd ?_ hx
    rw [heq, he.mate_mate]
    exact hpt.symm.trans (congrArg pt heq)

/-- The stored entries `D` with the successor `next` store the lists `σ`: the stored
entries are the entries of the lists, and two of them are in one circular list exactly
when their vertices are in one group. Only `σ.darts` and `σ.group` are described, not the
live vertices and the thresholds. -/
structure Stores (ends : E → Sym2 V) (σ : State V E W) (edge : δ → E) (pt : δ → V)
    (D : Set δ) (next : Perm δ) : Prop where
  /-- The circular lists are the groups. -/
  listing : IsListing ends σ.group pt D next
  /-- The stored entries are the entries of the lists. -/
  mem_darts (d : δ) : (edge d, pt d) ∈ σ.darts ↔ d ∈ D
  /-- Every pair in the lists is the edge and the vertex of some entry. -/
  exists_entry {e : E} {x : V} : (e, x) ∈ σ.darts → ∃ d, edge d = e ∧ pt d = x

/-- `θ` exchanges the two entries of every edge of `I` stored at both ends. -/
structure IsCross (I : Set E) (edge : δ → E) (mate : δ → δ) (D : Set δ) (θ : Perm δ) :
    Prop where
  /-- An entry of an edge of `I` stored at both ends goes to its mate. -/
  cross {d : δ} : d ∈ D → mate d ∈ D → edge d ∈ I → θ d = mate d
  /-- Every other entry stays. -/
  fix {d : δ} : ¬(d ∈ D ∧ mate d ∈ D ∧ edge d ∈ I) → θ d = d

namespace Stores

variable {ends : E → Sym2 V} {w : E → W} {σ : State V E W} {I : Set E} {m : ℕ}
  {c' : ℕ} {edge : δ → E} {pt : δ → V} {mate : δ → δ} {D : Set δ} {next θ P : Perm δ}

omit [LinearOrder W] in
/-- Finitely many entries are stored: an edge has at most two entries. -/
theorem finite (h : Stores ends σ edge pt D next) (he : IsEntries ends edge pt mate) :
    D.Finite := by
  refine (σ.darts.finite_toSet.preimage' (f := fun d => (edge d, pt d)) fun p _ => ?_).subset
    fun d hd => (h.mem_darts d).2 hd
  rcases Set.eq_empty_or_nonempty ((fun d => (edge d, pt d)) ⁻¹' {p}) with h0 | ⟨d₀, hd₀⟩
  · rw [h0]
    exact Set.finite_empty
  · exact (Set.toFinite {d₀, mate d₀}).subset fun d hd =>
      he.eq_or_eq_mate (congrArg Prod.fst (Eq.trans hd (Eq.symm hd₀)))

omit [LinearOrder W] in
-- The edge of an entry is full exactly when it is in `I` and the entry and its mate are
-- stored.
private theorem edge_mem_full_iff (h : Stores ends σ edge pt D next)
    (he : IsEntries ends edge pt mate) {d : δ} :
    edge d ∈ full ends σ I ↔ edge d ∈ I ∧ d ∈ D ∧ mate d ∈ D :=
  (mem_full_iff (he.ends_edge d)).trans <| and_congr_right fun _ =>
    and_congr (h.mem_darts d) (he.edge_mate d ▸ h.mem_darts (mate d))

omit [LinearOrder W] in
/-- **Merging lists.** If no edge of `I` stored at both ends closes a circuit with the
groups and the other such edges, then exchanging the successors of the two entries of
every such edge gives the lists of the merged groups. -/
theorem isListing_merged (h : Stores ends σ edge pt D next)
    (he : IsEntries ends edge pt mate) (hθ : IsCross I edge mate D θ)
    (forest : ∀ e ∈ full ends σ I, ∀ x y, ends e = s(x, y) →
      ¬Joins ends (σ.group ∪ full ends σ I \ {e}) x y) :
    IsListing ends (merged ends σ I) pt D (next * θ) := by
  have hcross {d : δ} (hd : θ d ≠ d) : d ∈ D ∧ mate d ∈ D ∧ edge d ∈ I :=
    not_not.1 fun hc => hd (hθ.fix hc)
  refine h.listing.mul (θ := θ) (T := full ends σ I) (edge := edge) (h.finite he)
    (fun d hd => ?_) (fun d d' hd _ hedge => ?_) (fun e hfull => ?_) forest
  · have hc := hcross hd
    refine ⟨hc.1, (h.edge_mem_full_iff he).2 ⟨hc.2.2, hc.1, hc.2.1⟩, ?_⟩
    rw [hθ.cross hc.1 hc.2.1 hc.2.2]
    exact he.ends_edge d
  · have hc := hcross hd
    rw [hθ.cross hc.1 hc.2.1 hc.2.2]
    exact he.eq_or_eq_mate hedge
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ ends e := Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ends e)
    obtain ⟨d, rfl, rfl⟩ := h.exists_entry (hfull.2 x hx)
    have hc := (h.edge_mem_full_iff he).1 hfull
    refine ⟨d, fun heq => forest _ hfull _ _ (he.ends_edge d) ?_, rfl⟩
    rw [← hθ.cross hc.2.1 hc.2.2 hc.1, heq]

/-- **The lists after a phase.** Let `P` list the merged groups, let `D'` be the entries
of the lists after the phase, and let `nxt` send each of them to the next larger one in
its cycle of `P`, the largest to the least, and every other entry to itself. Then `nxt` is
a permutation, and it stores the lists after the phase. -/
theorem step [PartialOrder δ] (h : Stores ends σ edge pt D next) (hD : D.Finite)
    (hm : IsListing ends (merged ends σ I) pt D P) {D' : Set δ} {nxt : δ → δ}
    (hD' : ∀ d, d ∈ D' ↔ (edge d, pt d) ∈ (ChongHanLam.step ends w σ I m c').darts)
    (hcyc : CycleOrder.IsCyclicSucc
      (fun d d' => d = d' ∨ d ∈ D' ∧ d' ∈ D' ∧ P.SameCycle d d') nxt) :
    ∃ next' : Perm δ, ⇑next' = nxt ∧
      Stores ends (ChongHanLam.step ends w σ I m c') edge pt D' next' := by
  have hsub {d : δ} (hd : d ∈ D') : d ∈ D :=
    (h.mem_darts d).1 (mem_darts_step.1 ((hD' d).1 hd)).1
  obtain ⟨next', hnext, hlist⟩ := IsListing.exists_of_isCyclicSucc
    (hD.subset fun _ => hsub) hcyc fun d d' =>
    or_congr_right (and_congr_right fun hd => and_congr_right fun hd' =>
      hm.sameCycle_iff (hsub hd) (hsub hd'))
  exact ⟨next', hnext, hlist, fun d => (hD' d).symm,
    fun hdart => h.exists_entry (mem_darts_step.1 hdart).1⟩

section Cycles

variable (hm : IsListing ends (ChongHanLam.merged ends σ I) pt D P)
include hm

omit [LinearOrder W] in
/-- The merged list of a stored entry is its cycle. -/
theorem mem_mergedList_pt (h : Stores ends σ edge pt D next) {d : δ}
    (hd : d ∈ D) {e : E} {x : V} :
    (e, x) ∈ mergedList ends σ I (pt d) ↔ ∃ y, P.SameCycle d y ∧ edge y = e ∧ pt y = x := by
  rw [mem_mergedList]
  constructor
  · rintro ⟨hdart, hj⟩
    obtain ⟨y, rfl, rfl⟩ := h.exists_entry hdart
    exact ⟨y, (hm.sameCycle_iff hd ((h.mem_darts y).1 hdart)).2 hj, rfl, rfl⟩
  · rintro ⟨y, hc, rfl, rfl⟩
    have hy : y ∈ D := (SameCycle.iff_of_forall_apply_iff hm.apply_mem_iff hc).1 hd
    exact ⟨(h.mem_darts y).2 hy, (hm.sameCycle_iff hd hy).1 hc⟩

omit hm [LinearOrder W] in
-- A set of entries of the merged list of `d` has as many elements as the part of the cycle
-- of `d` it comes from.
private theorem card_eq_ncard (he : IsEntries ends edge pt mate)
    {d : δ} (hloop : ∀ y, P.SameCycle d y → pt (mate y) ≠ pt y) {s : Finset (E × V)}
    {q : δ → Prop}
    (hs : ∀ e x, (e, x) ∈ s ↔ ∃ y, P.SameCycle d y ∧ q y ∧ edge y = e ∧ pt y = x) :
    #s = {y | P.SameCycle d y ∧ q y}.ncard := by
  have himg : (s : Set (E × V)) = (fun y => (edge y, pt y)) '' {y | P.SameCycle d y ∧ q y} := by
    ext ⟨e, x⟩
    rw [Finset.mem_coe, hs]
    constructor
    · rintro ⟨y, hc, hq, rfl, rfl⟩
      exact ⟨y, ⟨hc, hq⟩, rfl⟩
    · rintro ⟨y, ⟨hc, hq⟩, heq⟩
      exact ⟨y, hc, hq, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hinj : Set.InjOn (fun y => (edge y, pt y)) {y | P.SameCycle d y ∧ q y} :=
    fun y hy z _ hyz =>
      he.dart_inj (hloop y hy.1) (congrArg Prod.fst hyz) (congrArg Prod.snd hyz)
  rw [← Set.ncard_coe_finset, himg, hinj.ncard_image]

omit [LinearOrder W] in
-- A merged list has as many entries as the period of its cycle.
private theorem card_mergedList_pt (h : Stores ends σ edge pt D next)
    (he : IsEntries ends edge pt mate) {d : δ} (hloop : ∀ y, P.SameCycle d y → pt (mate y) ≠ pt y)
    (hd : d ∈ D) :
    #(mergedList ends σ I (pt d)) = minimalPeriod P d := by
  rw [card_eq_ncard he hloop (q := fun _ => True) fun e x =>
    (h.mem_mergedList_pt hm hd).trans (by simp only [true_and]), ← ncard_sameCycle]
  simp only [and_true]

omit [LinearOrder W] in
/-- A merged list is kept when its cycle has period at most `m` and the mate of every entry
of an edge of `I` is stored. -/
theorem kept_pt_iff (h : Stores ends σ edge pt D next) (he : IsEntries ends edge pt mate)
    {d : δ} (hloop : ∀ y, P.SameCycle d y → pt (mate y) ≠ pt y) (hd : d ∈ D) :
    Kept ends σ I m (pt d) ↔
      minimalPeriod P d ≤ m ∧ ∀ y, P.SameCycle d y → edge y ∈ I → mate y ∈ D := by
  rw [← h.card_mergedList_pt hm he hloop hd]
  refine and_congr_right fun _ => ⟨fun hk y hc hI => ?_, fun hk a ha hI => ?_⟩
  · exact ((h.edge_mem_full_iff he).1
      (hk (edge y, pt y) ((h.mem_mergedList_pt hm hd).2 ⟨y, hc, rfl, rfl⟩) hI)).2.2
  · obtain ⟨e, x⟩ := a
    obtain ⟨y, hc, rfl, rfl⟩ := (h.mem_mergedList_pt hm hd).1 ha
    exact (h.edge_mem_full_iff he).2
      ⟨hI, (SameCycle.iff_of_forall_apply_iff hm.apply_mem_iff hc).1 hd, hk y hc hI⟩

/-- An entry is removed when its mate is stored in a kept list, and either that list is
its own, or its list has an entry of a lighter edge whose mate is in the list of its
mate. -/
theorem redundant_iff (h : Stores ends σ edge pt D next)
    (he : IsEntries ends edge pt mate) {d : δ} (hd : d ∈ D) :
    Redundant ends w σ I m (edge d, pt d) ↔
      mate d ∈ D ∧ Kept ends σ I m (pt (mate d)) ∧
        (P.SameCycle d (mate d) ∨ ∃ y, P.SameCycle d y ∧ mate y ∈ D ∧
          P.SameCycle (mate d) (mate y) ∧ w (edge y) < w (edge d)) := by
  have hmem (z : δ) : (edge z, pt (mate z)) ∈ σ.darts ↔ mate z ∈ D := by
    rw [← h.mem_darts (mate z), he.edge_mate]
  constructor
  · rintro ⟨y, hends, hdart, hkept, hcase⟩
    obtain rfl : pt (mate d) = y := Sym2.congr_right.1 ((he.ends_edge d).symm.trans hends)
    have hmd : mate d ∈ D := (hmem d).1 hdart
    refine ⟨hmd, hkept, hcase.imp (fun hj => (hm.sameCycle_iff hd hmd).2 hj) ?_⟩
    rintro ⟨e, x', y', hx', hy', hends', hj, hj', hlt⟩
    obtain ⟨z, rfl, rfl⟩ := h.exists_entry hx'
    obtain rfl : pt (mate z) = y' := Sym2.congr_right.1 ((he.ends_edge z).symm.trans hends')
    have hz : z ∈ D := (h.mem_darts z).1 hx'
    have hmz : mate z ∈ D := (hmem z).1 hy'
    exact ⟨z, (hm.sameCycle_iff hd hz).2 hj, hmz, (hm.sameCycle_iff hmd hmz).2 hj', hlt⟩
  · rintro ⟨hmd, hkept, hcase⟩
    refine ⟨pt (mate d), he.ends_edge d, (hmem d).2 hmd, hkept,
      hcase.imp (fun hc => (hm.sameCycle_iff hd hmd).1 hc) ?_⟩
    rintro ⟨z, hc, hmz, hc', hlt⟩
    have hz : z ∈ D := (SameCycle.iff_of_forall_apply_iff hm.apply_mem_iff hc).1 hd
    exact ⟨edge z, pt z, pt (mate z), (h.mem_darts z).2 hz, (hmem z).2 hmz, he.ends_edge z,
      (hm.sameCycle_iff hd hz).1 hc, (hm.sameCycle_iff hmd hmz).1 hc', hlt⟩

/-- The cleaned list of a stored entry: the entries of its cycle that are not removed. -/
theorem mem_cleanedList_pt (h : Stores ends σ edge pt D next) {d : δ}
    (hd : d ∈ D) {e : E} {x : V} :
    (e, x) ∈ cleanedList ends w σ I m (pt d) ↔ ∃ y, P.SameCycle d y ∧
      ¬Redundant ends w σ I m (edge y, pt y) ∧ edge y = e ∧ pt y = x := by
  rw [mem_cleanedList, h.mem_mergedList_pt hm hd]
  constructor
  · rintro ⟨⟨y, hc, rfl, rfl⟩, hr⟩
    exact ⟨y, hc, hr, rfl, rfl⟩
  · rintro ⟨y, hc, hr, rfl, rfl⟩
    exact ⟨⟨y, hc, rfl, rfl⟩, hr⟩

open scoped Classical in
/-- The number of entries of a cleaned list below a weight, counted on the cycle. -/
theorem card_filter_cleanedList_pt (h : Stores ends σ edge pt D next)
    (he : IsEntries ends edge pt mate) {d : δ} (hloop : ∀ y, P.SameCycle d y → pt (mate y) ≠ pt y)
    (hd : d ∈ D) (v : W) :
    #{a ∈ cleanedList ends w σ I m (pt d) | w a.1 < v} =
      {y | P.SameCycle d y ∧
        (¬Redundant ends w σ I m (edge y, pt y) ∧ w (edge y) < v)}.ncard := by
  refine card_eq_ncard he hloop fun e x => ?_
  rw [Finset.mem_filter, h.mem_cleanedList_pt hm hd]
  constructor
  · rintro ⟨⟨y, hc, hr, rfl, rfl⟩, hlt⟩
    exact ⟨y, hc, ⟨hr, hlt⟩, rfl, rfl⟩
  · rintro ⟨y, hc, ⟨hr, hlt⟩, rfl, rfl⟩
    exact ⟨⟨y, hc, hr, rfl, rfl⟩, hlt⟩

end Cycles

end Stores

end Cslib.Algorithms.ChongHanLam
