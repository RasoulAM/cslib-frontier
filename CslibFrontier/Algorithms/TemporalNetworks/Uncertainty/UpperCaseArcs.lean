/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.BoundedReduced
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseChecker
public import CslibFrontier.Algorithms.WordRAM.AdjacencyArrays

/-!
# The arcs of the two searches of the upper-case checker

The checker of `UpperCaseChecker` searches twice in each round. A program that keeps to the source's
running time cannot store the ordinary edges in a square table, so here they are kept as the edges
of the network and two rows for each link (`STNU.Tables`). This file lists the arcs of both searches
from these tables.

## Main definitions

* `STNU.Tables`: the edges of the network, and for each link the edges into its end and into its
  activation.
* `STNU.Tables.records`, `STNU.lowerRecords`: all edges, as records of one kind.
* `STNU.Tables.edgesInto`: the edges into a time-point.
* `STNU.Tables.init`, `STNU.Tables.shorten`: the tables at the start, and after a round.
* `STNU.Tables.searchEdges`: the edges a program writes for a search.
* `STNU.Tables.closingArcs`, `STNU.Tables.repairArcs`: the arcs of the two searches.

## Main results

* `STNU.Tables.lists_closingArcs`, `STNU.Tables.lists_repairArcs`: these are the right arcs.
* `STNU.Tables.Represents.reduce`: the tables follow the checker's square table through a round.
* `STNU.Tables.edgeAdjacency_searchEdges`: the graph of these edges is the reduced graph on which
  the search on natural lengths runs.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.Lean.Dijkstra

variable {n m : ℕ}

/-- The edges of the network, and for each link the generated edges into its end and into its
activation. -/
structure Tables (n m : ℕ) where
  /-- The edges of the network. -/
  req : List (Fin n × Fin n × ℤ)
  /-- The edges into the end of each link. -/
  into : Fin m → Fin n → WithTop ℤ
  /-- The edges into the activation of each link. -/
  start : Fin m → Fin n → WithTop ℤ

/-- The lower-case edges as records. -/
@[expose] def lowerRecords (N : STNU (Fin n) (Fin m) ℤ) : List (Fin n × Fin n × WithTop ℤ) :=
  (List.finRange m).map fun j => (N.act j, N.tgt j, (N.lower j : WithTop ℤ))

namespace Tables

variable (T : Tables n m) (N : STNU (Fin n) (Fin m) ℤ) {O : Fin n → Fin n → WithTop ℤ}

/-- The tables have an edge from `p` to `q` of length `w`. -/
@[expose] def Has (p q : Fin n) (w : ℤ) : Prop :=
  (p, q, w) ∈ T.req ∨ (∃ j, N.tgt j = q ∧ T.into j p = w) ∨ ∃ j, N.act j = q ∧ T.start j p = w

/-- The shortest edges in the tables are those of `O`. -/
structure Represents (O : Fin n → Fin n → WithTop ℤ) : Prop where
  /-- No edge in the tables is shorter. -/
  le {p q w} : T.Has N p q w → O p q ≤ (w : ℤ)
  /-- The edges of `O` are in the tables. -/
  has {p q} {w : ℤ} : O p q = w → T.Has N p q w

/-- All ordinary edges as records: those of the network, then a row for the end of each link, then a
row for each activation. -/
@[expose] def records : List (Fin n × Fin n × WithTop ℤ) :=
  T.req.map (fun (p, q, w) => (p, q, (w : WithTop ℤ))) ++
    ((List.finRange m).flatMap fun j => (List.finRange n).map fun p => (p, N.tgt j, T.into j p)) ++
    (List.finRange m).flatMap fun j => (List.finRange n).map fun p => (p, N.act j, T.start j p)

/-- The arc of a record, reversed if `rev` holds. Edges into the marked time-points and edges from
number `x` give none. -/
@[expose] def recordArc (rev : Bool) (mark : Fin n → Bool) (x : ℕ) :
    Fin n × Fin n × WithTop ℤ → Option (Fin n × Fin n × ℤ)
  | (p, q, w) => if mark q ∨ p = x then none else
      w.recTopCoe none fun w => some (if rev then (q, p, w) else (p, q, w))

/-- The arcs `(q, p, w)` along which the search for the edges into the end of `k` goes from `q` to
`p`. -/
@[expose] def closingArcs (k : Fin m) : List (Fin n × Fin n × ℤ) :=
  (T.records N).filterMap (recordArc true (fun q => decide (∃ j, N.tgt j = q)) (N.tgt k)) ++
    N.lowerRecords.filterMap (recordArc true (fun q => decide (q = N.tgt k)) n)

/-- The arcs `(u, v, w)` along which the search that repairs the potential goes from `u` to `v`. -/
@[expose] def repairArcs (a : Fin n) : List (Fin n × Fin n × ℤ) :=
  (T.records N).filterMap (recordArc false (fun v => decide (v = a)) n) ++
    N.lowerRecords.filterMap (recordArc false (fun v => decide (v = a)) n)

/-- The edges into `q`. -/
@[expose] def edgesInto (q : Fin n) : List (Fin n × ℤ) :=
  (T.records N).filterMap fun (p, v, w) =>
    if v = q then w.recTopCoe none fun w => some (p, w) else none

/-- The arcs out of `q`. -/
@[expose] def arcsOut (A : List (Fin n × Fin n × ℤ)) (q : Fin n) : List (Fin n × ℤ) :=
  (A.filter fun (u, _) => u = q).map fun (_, p, w) => (p, w)

private theorem mem_arcsOut {A : List (Fin n × Fin n × ℤ)} {q p : Fin n} {w : ℤ} :
    (p, w) ∈ arcsOut A q ↔ (q, p, w) ∈ A := by
  simp [arcsOut]

variable {T N}

theorem mem_records {p q : Fin n} {w : ℤ} :
    (p, q, (w : WithTop ℤ)) ∈ T.records N ↔ T.Has N p q w := by
  simp [records, Has]

private theorem mem_filterMap_recordArc {R : List (Fin n × Fin n × WithTop ℤ)} {rev : Bool}
    {mark : Fin n → Bool} {x : ℕ} {u v : Fin n} {w : ℤ} :
    (u, v, w) ∈ R.filterMap (recordArc rev mark x) ↔
      ∃ p q, (p, q, (w : WithTop ℤ)) ∈ R ∧ mark q = false ∧ p.val ≠ x ∧
        (u, v) = if rev then (q, p) else (p, q) := by
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨p, q, c, hm, h⟩
    unfold recordArc at h
    cases c with
    | top => simp at h
    | coe c => cases rev <;> grind [WithTop.recTopCoe_coe]
  · rintro ⟨p, q, hm, hq, hp, h⟩
    refine ⟨p, q, _, hm, ?_⟩
    cases rev <;> simp_all [recordArc]

theorem mem_edgesInto {p q : Fin n} {w : ℤ} :
    (p, w) ∈ T.edgesInto N q ↔ (p, q, (w : WithTop ℤ)) ∈ T.records N := by
  simp only [edgesInto, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨p', v, c, hm, h⟩
    cases c with
    | top => simp at h
    | coe c => grind [WithTop.recTopCoe_coe]
  · exact fun h => ⟨p, q, _, h, by simp⟩

theorem mem_records_of_mem_closingArcs {k : Fin m} {p q : Fin n} {w : ℤ}
    (h : (q, p, w) ∈ T.closingArcs N k) :
    (p, q, (w : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords := by
  simp only [closingArcs, List.mem_append, mem_filterMap_recordArc, ↓reduceIte,
    Prod.mk.injEq] at h ⊢
  grind

theorem mem_records_of_mem_repairArcs {a u v : Fin n} {w : ℤ} (h : (u, v, w) ∈ T.repairArcs N a) :
    (u, v, (w : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords ∧ v ≠ a := by
  simp only [repairArcs, List.mem_append, mem_filterMap_recordArc, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, decide_eq_false_iff_not] at h ⊢
  grind

private theorem mem_closingArcs (htgt : Function.Injective N.tgt) {k : Fin m} {p q : Fin n}
    {w : ℤ} : (q, p, w) ∈ T.closingArcs N k ↔
      ((∀ j, N.tgt j ≠ q) ∧ p ≠ N.tgt k ∧ T.Has N p q w) ∨
        ∃ j, j ≠ k ∧ N.act j = p ∧ N.tgt j = q ∧ N.lower j = w := by
  simp only [closingArcs, List.mem_append, mem_filterMap_recordArc, mem_records, lowerRecords,
    List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, ↓reduceIte, WithTop.coe_inj]
  grind [Function.Injective]

private theorem mem_repairArcs {a u v : Fin n} {w : ℤ} : (u, v, w) ∈ T.repairArcs N a ↔ v ≠ a ∧
      (T.Has N u v w ∨ ∃ j, N.act j = u ∧ N.tgt j = v ∧ N.lower j = w) := by
  simp only [repairArcs, List.mem_append, mem_filterMap_recordArc, mem_records, lowerRecords,
    List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, WithTop.coe_inj]
  grind

/-- **The edges into a time-point.** The first search starts from those into the end of its link. -/
theorem lists_edgesInto (hT : T.Represents N O) (q : Fin n) :
    Lists (T.edgesInto N q) fun p => O p q := by
  have key {p : Fin n} {w : ℤ} : (p, w) ∈ T.edgesInto N q ↔ T.Has N p q w :=
    mem_edgesInto.trans mem_records
  exact ⟨fun h => hT.le (key.mp h), fun h => key.mpr (hT.has h)⟩

/-- **The arcs of the search for the edges into the end of `k`.** -/
theorem lists_closingArcs (htgt : Function.Injective N.tgt) (hT : T.Represents N O)
    (k : Fin m) (q : Fin n) :
    Lists (arcsOut (T.closingArcs N k) q) fun p => N.closingArc O k p q where
  le {p w} h := by
    rcases (mem_closingArcs htgt).mp (mem_arcsOut.mp h) with ⟨hq, hp, h⟩ | ⟨j, hj, rfl, rfl, rfl⟩
    · simpa [closingArc, hq, hp] using hT.le h
    · simpa [closingArc, hj] using
        N.linkArc_le (fun i => if i = k then ⊤ else (N.lower i : WithTop ℤ)) j
  mem {p w} h := by
    refine mem_arcsOut.mpr ((mem_closingArcs htgt).mpr ?_)
    unfold closingArc at h
    split_ifs at h with hq hp
    · obtain ⟨j, hj, hj', e⟩ := exists_of_linkArc_eq h
      split_ifs at e with hjk
      · exact absurd e WithTop.top_ne_coe
      exact .inr ⟨j, hjk, hj, hj', WithTop.coe_injective e⟩
    · exact absurd h WithTop.top_ne_coe
    · exact .inl ⟨not_exists.mp hq, hp, hT.has h⟩

/-- **The arcs of the search that repairs the potential.** -/
theorem lists_repairArcs (hT : T.Represents N O) (a u : Fin n) :
    Lists (arcsOut (T.repairArcs N a) u) fun v =>
      if v = a then ⊤ else min (O u v) (N.lowerArc u v) where
  le {v w} h := by
    obtain ⟨hv, h⟩ := mem_repairArcs.mp (mem_arcsOut.mp h)
    rw [ite_eq_right hv]
    rcases h with h | ⟨j, rfl, rfl, rfl⟩
    · exact (min_le_left _ _).trans (hT.le h)
    · exact (min_le_right _ _).trans (N.linkArc_le (fun j => (N.lower j : WithTop ℤ)) j)
  mem {v w} h := by
    refine mem_arcsOut.mpr (mem_repairArcs.mpr ?_)
    split_ifs at h with hv
    · exact absurd h WithTop.top_ne_coe
    refine ⟨hv, ?_⟩
    rcases min_choice (O u v) (N.lowerArc u v) with e | e <;>
      rw [e] at h
    · exact .inl (hT.has h)
    · obtain ⟨j, hj, hj', e⟩ := exists_of_linkArc_eq h
      exact .inr ⟨j, hj, hj', WithTop.coe_injective e⟩

/-! ### The tables in a round -/

/-- The tables before the first round. -/
@[expose] def init (req : List (Fin n × Fin n × ℤ)) : Tables n m :=
  ⟨req, fun _ _ => ⊤, fun _ _ => ⊤⟩

/-- Replace the edges into the end of `k` by `d`, and shorten those into its activation by
*upper*. -/
@[expose] def shorten (T : Tables n m) (N : STNU (Fin n) (Fin m) ℤ) (k : Fin m)
    (d : Fin n → WithTop ℤ) : Tables n m where
  req := T.req
  into := Function.update T.into k d
  start := Function.update T.start k fun p =>
    min (T.start k p) ((d p).map fun v => max (v - N.upper k) (-N.lower k))

theorem represents_init {req : List (Fin n × Fin n × ℤ)}
    (hle : ∀ {p q w}, (p, q, w) ∈ req → O p q ≤ (w : ℤ))
    (hmem : ∀ {p q} {w : ℤ}, O p q = w → (p, q, w) ∈ req) : (init req).Represents N O where
  le h := by
    rcases h with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
    exacts [hle h, absurd h WithTop.top_ne_coe, absurd h WithTop.top_ne_coe]
  has h := .inl (hmem h)

private theorem Represents.le_start (hT : T.Represents N O) (j : Fin m) (p : Fin n) :
    O p (N.act j) ≤ T.start j p := by
  cases e : T.start j p with
  | top => exact le_top
  | coe w => exact hT.le (.inr (.inr ⟨j, rfl, e⟩))

/-- **One round on the tables.** They follow `STNU.shorten`. -/
theorem Represents.shorten (hT : T.Represents N O) {k : Fin m} (hka : N.act k ≠ N.tgt k)
    {d : Fin n → WithTop ℤ}
    (hd : ∀ p, d p ≤ O p (N.tgt k)) : (T.shorten N k d).Represents N (N.shorten O k d) := by
  refine ⟨fun {p q w} h => ?_, fun {p q w} h => ?_⟩
  · have hle (hO : O p q ≤ w) : N.shorten O k d p q ≤ w := by
      unfold STNU.shorten
      split_ifs with h₁ h₂
      · exact (h₁ ▸ hd p).trans hO
      · exact (min_le_left _ _).trans hO
      · exact hO
    rcases h with h | ⟨j, rfl, h⟩ | ⟨j, rfl, h⟩
    · exact hle (hT.le (.inl h))
    · by_cases hj : j = k
      · subst hj
        simp only [Tables.shorten, Function.update_self] at h
        simp [STNU.shorten, h]
      · simp only [Tables.shorten, Function.update_of_ne hj] at h
        exact hle (hT.le (.inr (.inl ⟨j, rfl, h⟩)))
    · by_cases hj : j = k
      · subst hj
        simp only [Tables.shorten, Function.update_self] at h
        rw [← h]
        simpa [STNU.shorten, hka] using Or.inl (hT.le_start j p)
      · simp only [Tables.shorten, Function.update_of_ne hj] at h
        exact hle (hT.le (.inr (.inr ⟨j, rfl, h⟩)))
  · have hold (hq : q ≠ N.tgt k) (hO : T.Has N p q w)
        (hs : q = N.act k → (w : WithTop ℤ) ≤
          (d p).map fun v => max (v - N.upper k) (-N.lower k)) :
        (T.shorten N k d).Has N p q w := by
      rcases hO with e | ⟨j, rfl, e⟩ | ⟨j, rfl, e⟩
      · exact .inl e
      · have hj : j ≠ k := fun hj => hq (congrArg N.tgt hj)
        exact .inr (.inl ⟨j, rfl, by simpa [Tables.shorten, Function.update_of_ne hj] using e⟩)
      · refine .inr (.inr ⟨j, rfl, ?_⟩)
        by_cases hj : j = k
        · subst hj
          simp only [Tables.shorten, Function.update_self]
          rw [e, min_eq_left (hs rfl)]
        · simpa [Tables.shorten, Function.update_of_ne hj] using e
    unfold STNU.shorten at h
    split_ifs at h with h₁ h₂
    · exact .inr (.inl ⟨k, h₁.symm, by simpa [Tables.shorten] using h⟩)
    · rcases le_total (O p q) ((d p).map fun v => max (v - N.upper k) (-N.lower k)) with hc | hc
      · rw [min_eq_left hc] at h
        exact hold h₁ (hT.has h) fun _ => h ▸ hc
      · rw [min_eq_right hc] at h
        refine .inr (.inr ⟨k, h₂.symm, ?_⟩)
        have := hc.trans (h₂ ▸ hT.le_start k p)
        simp only [Tables.shorten, Function.update_self]
        rw [min_eq_right this, h]
    · exact hold h₁ (hT.has h) fun e => absurd e h₂

/-- **The tables follow the checker.** The length `d p` that the search finds is also the new edge
from `p` into the end of `k`, so the test for blocking links needs no table. -/
theorem Represents.reduce {s : Rounds n m ℤ} (hT : T.Represents N s.edge) {k : Fin m}
    (hka : N.act k ≠ N.tgt k) :
    let O p q := fetch finProdFinEquiv (N.reduce s k) (p, q)
    (T.shorten N k ((N.close s k)[·])).Represents N O ∧
      ∀ p, O p (N.tgt k) = (N.close s k)[p] := by
  intro O
  have hO : O = N.shorten s.edge k ((N.close s k)[·]) := by
    funext p q
    exact N.fetch_reduce s k p q
  rw [hO]
  exact ⟨hT.shorten hka (N.close_le s k), fun p => by simp [STNU.shorten]⟩

/-! ### The graph of a search -/

/-- The edges that the program writes for a search: the loops with the bounds, the first distances,
and the arcs with their reduced lengths. -/
@[expose] def searchEdges (A : List (Fin n × Fin n × ℤ)) (h Δ : Fin n → ℤ) (S : List (Fin n × ℤ))
    (C : ℤ) : List (Fin (n + 1) × Fin (n + 1) × ℕ) :=
  ((List.finRange n).map fun q => (q.castSucc, q.castSucc, (h q + Δ q - C).toNat)) ++
    (Fin.last n, Fin.last n, 1) ::
      (S.map fun (p, w) => (Fin.last n, p.castSucc, (h p + w - C).toNat)) ++
    A.map fun (q, p, w) => (q.castSucc, p.castSucc, (h p + w - h q).toNat)

/-- **The adjacency arrays of these edges are those of the reduced graph.** -/
theorem edgeAdjacency_searchEdges (A : List (Fin n × Fin n × ℤ)) (h Δ : Fin n → ℤ)
    (S : List (Fin n × ℤ)) (C : ℤ) :
    WordRAM.edgeAdjacency (searchEdges A h Δ S C) = reducedGraph (arcsOut A) h Δ S C := by
  funext u
  refine Fin.lastCases ?_ (fun q => ?_) u
  · simp [WordRAM.edgeAdjacency, searchEdges, reducedGraph_last, List.filter_map,
      Function.comp_def, Fin.castSucc_ne_last]
  · have hq : (List.finRange n).filter (fun p => decide (p = q)) = [q] := by
      refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup
        ((List.nodup_finRange n).filter _) (List.nodup_singleton q)).mpr fun p => ?_)
      simp
    simp [WordRAM.edgeAdjacency, searchEdges, reducedGraph_castSucc, arcsOut, List.filter_map,
      Function.comp_def, (Fin.castSucc_ne_last q).symm, hq]

end Tables

end Cslib.Algorithms.TemporalNetworks.STNU
