/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph

/-!
# Fast hash-indexed vertex numbering and undirected adjacency lists

Compiled `@[csimp]` implementations of reductions and algorithms on `Cslib.Complexity.Graph`
often need to map each vertex of `G.distinctVertices` to its dense first-occurrence index in
`0, …, n - 1` and collect undirected non-loop adjacency lists in a single pass over `G.edges`,
avoiding quadratic `List.idxOf` deduplication and all-pairs `Graph.adjBool` scans.

This module provides low-fan-out shared primitives for that pattern:

* `Cslib.Complexity.Graph.indexVerts` builds a pre-sized `Std.HashMap ℕ ℕ` mapping each vertex
  of a vertex list to its first-occurrence position in `vs.eraseDups` (equivalently
  `G.distinctVertices`), in one tail-recursive pass.
* `Cslib.Complexity.Graph.indexVerts_step` packages the single-vertex step invariant so callers
  that also track parallel arrays (such as reverse vertex arrays or vertex colors) can reuse the
  same proof step without duplicating it.
* `Cslib.Complexity.Graph.collectAdj` scans an edge list in a tail-recursive loop, rejecting
  self-loops and undeclared endpoints and prepending each neighbor index into both endpoints'
  adjacency lists via `Array.modify` (`RC = 1` in-place array updates).

## Main definitions

* `Cslib.Complexity.Graph.indexVerts`: first-occurrence dense vertex indexing into `Std.HashMap`.
* `Cslib.Complexity.Graph.collectAdj`: single-pass undirected non-loop adjacency collection into
  `Array (List ℕ)` via `Array.modify`.

## Main results

* `Cslib.Complexity.Graph.indexVerts_step`, `Cslib.Complexity.Graph.indexVerts_step_array`:
  single-step invariants for first-occurrence vertex indexing (list and array forms).
* `Cslib.Complexity.Graph.size_indexVerts`,
  `Cslib.Complexity.Graph.indexVerts_getElem?_eq_some_iff`,
  `Cslib.Complexity.Graph.indexVerts_getElem?_eq_none_iff`: size and lookup specifications for
  `indexVerts` against `List.eraseDups`.
* `Cslib.Complexity.Graph.size_indexVerts_distinctVertices`,
  `Cslib.Complexity.Graph.indexVerts_distinctVertices_getElem?_eq_some_iff`: specifications for
  `indexVerts G.vertices` against `G.distinctVertices`.
* `Cslib.Complexity.Graph.size_collectAdj`, `Cslib.Complexity.Graph.mem_collectAdj_iff`,
  `Cslib.Complexity.Graph.mem_collectAdj_replicate_iff`: size and membership specifications for
  `collectAdj`.
-/

public section

namespace Cslib.Complexity.Graph

/-- Tail-recursive worker for `Cslib.Complexity.Graph.indexVerts`: inserts each unseen vertex with
its next dense index `idx.size`. -/
private def indexVertsLoop : List ℕ → Std.HashMap ℕ ℕ → Std.HashMap ℕ ℕ
  | [], idx => idx
  | v :: vs, idx =>
    if idx.contains v then indexVertsLoop vs idx
    else indexVertsLoop vs (idx.insert v idx.size)

/-- Maps each vertex of `vs` to its first-occurrence position in `vs.eraseDups` using a pre-sized
`Std.HashMap ℕ ℕ`. -/
def indexVerts (vs : List ℕ) : Std.HashMap ℕ ℕ :=
  indexVertsLoop vs (Std.HashMap.emptyWithCapacity vs.length)

/-- Scans an edge list `es` once, ignoring self-loops and endpoints absent from `idx`, and prepends
each adjacent vertex index into both endpoints' adjacency lists via `Array.modify`. -/
def collectAdj (idx : Std.HashMap ℕ ℕ) : List (ℕ × ℕ) → Array (List ℕ) → Array (List ℕ)
  | [], adj => adj
  | (u, v) :: es, adj =>
    if u == v then collectAdj idx es adj
    else
      match idx[u]?, idx[v]? with
      | some iu, some iv =>
        collectAdj idx es ((adj.modify iu (iv :: ·)).modify iv (iu :: ·))
      | _, _ => collectAdj idx es adj

/-- Single-step invariant for first-occurrence vertex indexing: when `idx` maps every vertex in
`pref.eraseDups` to its index, processing `v` either leaves `pref.eraseDups` unchanged (when
`idx.contains v = true`) or appends `v` at `pref.eraseDups.length` while preserving the index
bijection. -/
theorem indexVerts_step {pref : List ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ pref.eraseDups[i]? = some v) (v : ℕ) :
    (idx.contains v = true → (pref ++ [v]).eraseDups = pref.eraseDups) ∧
    (idx.contains v = false → v ∉ pref ∧
      (pref ++ [v]).eraseDups = pref.eraseDups ++ [v] ∧
      ∀ (w i : ℕ), (idx.insert v pref.eraseDups.length)[w]? = some i ↔
        (pref.eraseDups ++ [v])[i]? = some w) := by
  have hcont : idx.contains v = true ↔ v ∈ pref := by
    simpa only [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists,
      ← List.mem_eraseDups (l := pref), List.mem_iff_getElem?] using exists_congr (hidx v)
  refine ⟨fun hc => by simp [List.eraseDups_append, List.cons_removeAll, hcont.1 hc],
    fun hc => ?_⟩
  have hnot : v ∉ pref := fun hmem => Bool.false_ne_true (hc ▸ hcont.2 hmem)
  refine ⟨hnot,
    by simp [List.eraseDups_append, List.cons_removeAll, List.eraseDups_cons, hnot],
    fun w i => ?_⟩
  rw [Std.HashMap.getElem?_insert]
  rcases lt_trichotomy i pref.eraseDups.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left hlt]
    by_cases hvw : v = w
    · subst hvw
      have hnone := Std.HashMap.getElem?_eq_none_of_contains_eq_false hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => absurd h hlt.ne', fun hg => by
        rw [← hidx v i, hnone] at hg
        cases hg⟩
    · simp [beq_eq_false_iff_ne.2 hvw, hidx w i]
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    by_cases hvw : v = w
    · subst hvw
      simp
    · simp only [beq_eq_false_iff_ne.2 hvw, Bool.false_eq_true, ↓reduceIte, hidx w,
        List.getElem?_eq_none le_rfl, Option.some.injEq, hvw, reduceCtorEq]
  · have hge : (pref.eraseDups ++ [v]).length ≤ i := by
      rw [List.length_append, List.length_singleton]
      exact hgt
    rw [List.getElem?_eq_none hge]
    by_cases hvw : v = w
    · subst hvw
      simp [hgt.ne]
    · simp only [beq_eq_false_iff_ne.2 hvw, Bool.false_eq_true, ↓reduceIte, hidx w,
        List.getElem?_eq_none hgt.le]

/-- Array-backed step invariant for callers maintaining a reverse vertex array `verts : Array ℕ`
alongside the dense-index map `idx`. -/
theorem indexVerts_step_array {verts : Array ℕ} {idx : Std.HashMap ℕ ℕ} {pref : List ℕ}
    (hv : verts.toList = pref.eraseDups)
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ verts[i]? = some v) (v : ℕ) :
    (idx.contains v = true → verts.toList = (pref ++ [v]).eraseDups) ∧
    (idx.contains v = false → v ∉ pref ∧
      (verts.push v).toList = (pref ++ [v]).eraseDups ∧
      ∀ (w i : ℕ), (idx.insert v verts.size)[w]? = some i ↔
        (verts.push v)[i]? = some w) := by
  have hiP : ∀ (w i : ℕ), idx[w]? = some i ↔ pref.eraseDups[i]? = some w := fun w i => by
    simpa [← hv] using hidx w i
  obtain ⟨hseen, hnew⟩ := indexVerts_step hiP v
  refine ⟨fun hc => hv.trans (hseen hc).symm, fun hc => ?_⟩
  obtain ⟨hnot, heq, hidx'⟩ := hnew hc
  have hsz : verts.size = pref.eraseDups.length := by rw [← Array.length_toList, hv]
  exact ⟨hnot, by rw [Array.toList_push, hv, heq], fun w i => by
    simpa [hsz, ← Array.getElem?_toList, Array.toList_push, hv] using hidx' w i⟩

private theorem indexVertsLoop_spec :
    ∀ (vs pref : List ℕ) (idx : Std.HashMap ℕ ℕ),
      idx.size = pref.eraseDups.length →
      (∀ (v i : ℕ), idx[v]? = some i ↔ pref.eraseDups[i]? = some v) →
      (indexVertsLoop vs idx).size = (pref ++ vs).eraseDups.length ∧
      ∀ (v i : ℕ), (indexVertsLoop vs idx)[v]? = some i ↔ (pref ++ vs).eraseDups[i]? = some v
  | [], _, _, hsz, hidx => by simpa [indexVertsLoop] using ⟨hsz, hidx⟩
  | v :: vs, pref, idx, hsz, hidx => by
    obtain ⟨hseen, hnew⟩ := indexVerts_step hidx v
    unfold indexVertsLoop
    cases hc : idx.contains v
    · obtain ⟨_, heq, hidx'⟩ := hnew hc
      have hsz' : (idx.insert v idx.size).size = (pref ++ [v]).eraseDups.length := by
        simp [Std.HashMap.size_insert, heq, hsz, show v ∉ idx by grind]
      simpa [List.append_assoc] using indexVertsLoop_spec vs (pref ++ [v]) _ hsz'
        (by simpa [heq, hsz] using hidx')
    · simpa [List.append_assoc] using indexVertsLoop_spec vs (pref ++ [v]) idx
        (by simpa [hseen hc] using hsz) (by simpa [hseen hc] using hidx)

/-- The number of entries in `indexVerts vs` equals `vs.eraseDups.length`. -/
@[simp]
theorem size_indexVerts (vs : List ℕ) : (indexVerts vs).size = vs.eraseDups.length := by
  simpa [indexVerts] using
    (indexVertsLoop_spec vs [] (Std.HashMap.emptyWithCapacity vs.length)
      (by simp) (fun _ _ => by simp)).1

/-- Looking up `v` in `indexVerts vs` returns `some i` iff `v` occurs at index `i` of
`vs.eraseDups`. -/
theorem indexVerts_getElem?_eq_some_iff (vs : List ℕ) (v i : ℕ) :
    (indexVerts vs)[v]? = some i ↔ vs.eraseDups[i]? = some v := by
  simpa [indexVerts] using
    (indexVertsLoop_spec vs [] (Std.HashMap.emptyWithCapacity vs.length)
      (by simp) (fun _ _ => by simp)).2 v i

/-- Looking up `v` in `indexVerts vs` returns `none` iff `v ∉ vs`. -/
theorem indexVerts_getElem?_eq_none_iff (vs : List ℕ) (v : ℕ) :
    (indexVerts vs)[v]? = none ↔ v ∉ vs := by
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists, ← List.mem_eraseDups,
    List.mem_iff_getElem?]
  exact not_congr (exists_congr (indexVerts_getElem?_eq_some_iff vs v))

/-- The number of entries in `indexVerts G.vertices` equals `G.distinctVertices.length`. -/
theorem size_indexVerts_distinctVertices (G : Graph) :
    (indexVerts G.vertices).size = G.distinctVertices.length := by
  rw [size_indexVerts, distinctVertices, selectDistinct_replicate_eq_eraseDups]

/-- Looking up `v` in `indexVerts G.vertices` returns `some i` iff `v` occurs at index `i` of
`G.distinctVertices`. -/
theorem indexVerts_distinctVertices_getElem?_eq_some_iff (G : Graph) (v i : ℕ) :
    (indexVerts G.vertices)[v]? = some i ↔ G.distinctVertices[i]? = some v := by
  rw [indexVerts_getElem?_eq_some_iff, distinctVertices, selectDistinct_replicate_eq_eraseDups]

/-- `collectAdj` preserves the size of the adjacency array. -/
@[simp]
theorem size_collectAdj (idx : Std.HashMap ℕ ℕ) :
    ∀ (es : List (ℕ × ℕ)) (adj : Array (List ℕ)), (collectAdj idx es adj).size = adj.size
  | [], _ => rfl
  | (u, v) :: es, adj => by
    unfold collectAdj
    split_ifs
    · exact size_collectAdj idx es adj
    · split
      · simp [size_collectAdj idx es]
      · exact size_collectAdj idx es adj

private theorem mem_modify_cons {adj : Array (List ℕ)} {k x i j : ℕ} (hk : k < adj.size) :
    j ∈ (adj.modify k (x :: ·))[i]?.getD [] ↔ (i = k ∧ j = x) ∨ j ∈ adj[i]?.getD [] := by
  rw [Array.getElem?_modify]
  split_ifs with h
  · subst h
    rw [Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Option.getD_some,
      List.mem_cons]
    simp
  · simp [Ne.symm h]

private theorem mem_collectAdj_step {dv : List ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ dv[i]? = some v)
    {u v i j : ℕ} {adj : Array (List ℕ)} (hsz : adj.size = dv.length) :
    j ∈ (if u == v then adj else match idx[u]?, idx[v]? with
          | some iu, some iv => (adj.modify iu (iv :: ·)).modify iv (iu :: ·)
          | _, _ => adj)[i]?.getD [] ↔
      (∃ a b, dv[i]? = some a ∧ dv[j]? = some b ∧ a ≠ b ∧
        ((a, b) = (u, v) ∨ (b, a) = (u, v))) ∨ j ∈ adj[i]?.getD [] := by
  split_ifs with he
  · have huv : u = v := beq_iff_eq.1 he
    refine ⟨Or.inr, fun h => h.elim (fun ⟨_, _, _, _, hab, h'⟩ => ?_) id⟩
    rcases h' with h' | h'
    · exact absurd ((Prod.mk.inj h').1.trans (huv.trans (Prod.mk.inj h').2.symm)) hab
    · exact absurd ((Prod.mk.inj h').2.trans (huv.symm.trans (Prod.mk.inj h').1.symm)) hab
  · have hne : u ≠ v := fun h => he (beq_iff_eq.2 h)
    split
    · rename_i iu iv hu hv
      have hiu : iu < adj.size := hsz.symm ▸ (List.getElem?_eq_some_iff.1 ((hidx u iu).1 hu)).1
      have hiv : iv < adj.size := hsz.symm ▸ (List.getElem?_eq_some_iff.1 ((hidx v iv).1 hv)).1
      rw [mem_modify_cons (by simp [hiv]), mem_modify_cons hiu, ← or_assoc]
      refine or_congr_left ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨v, u, (hidx v i).1 hv, (hidx u j).1 hu, hne.symm, Or.inr rfl⟩
        · exact ⟨u, v, (hidx u i).1 hu, (hidx v j).1 hv, hne, Or.inl rfl⟩
      · rintro ⟨a, b, ha, hb, _, h | h⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr ⟨Option.some.inj (((hidx a i).2 ha).symm.trans hu),
            Option.some.inj (((hidx b j).2 hb).symm.trans hv)⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inl ⟨Option.some.inj (((hidx a i).2 ha).symm.trans hv),
            Option.some.inj (((hidx b j).2 hb).symm.trans hu)⟩
    · rename_i hmiss
      refine ⟨Or.inr, fun h => h.elim (fun ⟨a, b, ha, hb, _, h'⟩ => ?_) id⟩
      rcases h' with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact absurd ((hidx b j).2 hb) (hmiss i j ((hidx a i).2 ha))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact absurd ((hidx a i).2 ha) (hmiss j i ((hidx b j).2 hb))

/-- Membership characterization for `collectAdj`: `j` appears in row `i` of `collectAdj idx es adj`
iff either `es` contains a non-loop undirected edge joining vertices at indices `i` and `j`, or `j`
was already in row `i` of `adj`. -/
theorem mem_collectAdj_iff {dv : List ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ dv[i]? = some v) :
    ∀ (es : List (ℕ × ℕ)) (adj : Array (List ℕ)), adj.size = dv.length →
      ∀ (i j : ℕ),
        j ∈ (collectAdj idx es adj)[i]?.getD [] ↔
          (∃ u v, dv[i]? = some u ∧ dv[j]? = some v ∧ u ≠ v ∧
            ((u, v) ∈ es ∨ (v, u) ∈ es)) ∨ j ∈ adj[i]?.getD []
  | [], _, _, _, _ => by simp [collectAdj]
  | (u, v) :: es, adj, hsz, i, j => by
    let next := if u == v then adj else match idx[u]?, idx[v]? with
      | some iu, some iv => (adj.modify iu (iv :: ·)).modify iv (iu :: ·)
      | _, _ => adj
    have hrec : collectAdj idx ((u, v) :: es) adj = collectAdj idx es next := by
      rw [collectAdj]
      dsimp only [next]
      split_ifs <;> first | rfl | (split <;> rfl)
    have hnsz : next.size = dv.length := by
      dsimp only [next]
      split_ifs <;> first | exact hsz | (split <;> simp [hsz])
    rw [hrec, mem_collectAdj_iff hidx es next hnsz i j, mem_collectAdj_step hidx hsz]
    refine ⟨?_, ?_⟩
    · rintro (⟨a, b, ha, hb, hab, h⟩ | ⟨a, b, ha, hb, hab, h⟩ | hp)
      · exact Or.inl ⟨a, b, ha, hb, hab, h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩
      · exact Or.inl ⟨a, b, ha, hb, hab,
          h.imp (fun e => List.mem_cons.2 (.inl e)) (fun e => List.mem_cons.2 (.inl e))⟩
      · exact Or.inr hp
    · rintro (⟨a, b, ha, hb, hab, h | h⟩ | hp)
      · exact (List.mem_cons.1 h).elim (fun e => .inr (.inl ⟨a, b, ha, hb, hab, .inl e⟩))
          (fun m => .inl ⟨a, b, ha, hb, hab, .inl m⟩)
      · exact (List.mem_cons.1 h).elim (fun e => .inr (.inl ⟨a, b, ha, hb, hab, .inr e⟩))
          (fun m => .inl ⟨a, b, ha, hb, hab, .inr m⟩)
      · exact .inr (.inr hp)

/-- Membership characterization for `collectAdj` initialized from `Array.replicate n []` over
`G.edges`: `j` appears in row `i` iff `G.distinctVertices[i]?` and `G.distinctVertices[j]?` are
adjacent in `G.toSimpleGraph`. -/
theorem mem_collectAdj_replicate_iff {G : Graph} {idx : Std.HashMap ℕ ℕ} {n : ℕ}
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ G.distinctVertices[i]? = some v)
    (hn : n = G.distinctVertices.length) (i j : ℕ) :
    j ∈ (collectAdj idx G.edges (Array.replicate n []))[i]?.getD [] ↔
      ∃ u v, G.distinctVertices[i]? = some u ∧ G.distinctVertices[j]? = some v ∧
        G.toSimpleGraph.Adj u v := by
  have := mem_collectAdj_iff hidx G.edges (Array.replicate n []) (by simp [hn]) i j
  grind [Graph.toSimpleGraph_adj]

end Cslib.Complexity.Graph
