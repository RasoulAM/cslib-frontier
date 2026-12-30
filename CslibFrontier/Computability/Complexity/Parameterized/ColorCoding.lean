/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Complexity.Problems.LongPath
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Color coding: colorful paths

A path is *colorful* under a coloring of the vertices when its vertices have pairwise distinct
colors. Alon, Yuster and Zwick decide whether a graph with `k` colors has a colorful path on `k`
vertices by dynamic programming over the sets of colors [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5]: for each set `S` of colors, list the vertices `v` at which some
colorful path with color set exactly `S` ends. Such a path is the single vertex `v` when
`S = {χ v}`, and otherwise extends a colorful path with color set `S \ {χ v}` ending at a neighbor
of `v`. Color coding then finds a path on `k` vertices with probability at least `e ^ (-k)` by
running this procedure on a uniformly random coloring.

`Cslib.Complexity.ColorfulPath` is the problem: an instance (`ColorfulPathInstance`) packages a
graph, a list of colors parallel to its vertex list (`Cslib.Complexity.colorOf`), and a target
`length` (`k`), encoded by `Cslib.Complexity.encColorfulPathInstance`. The question is whether
there is a path on `k` vertices with pairwise distinct colors less than `k`. The color sets are bit
masks `m < 2 ^ k`, and the table (`Cslib.Complexity.ColorCoding.table`) has one entry per mask in
increasing order, so that the entry at `m - 2 ^ χ v` precedes that at `m`.

*Resources.* The table on `N` masks is polynomial-time with `N` in unary
(`Cslib.Complexity.ColorCoding.computableInPolyTime_table`), so the decider runs in polynomial time
on the instance padded by `2 ^ min(n, k)`, with `n` the number of distinct vertices. Padding
(`Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad`) gives a multi-tape machine
within time `2 ^ (δ k)` times a polynomial in the encoded length, for some constant `δ`
(`Cslib.Complexity.ColorfulPath_decidableInExpTime`), so `ColorfulPath` is fixed-parameter
tractable in `k` (`Cslib.Complexity.ColorfulPath_mem_FPT`). The constant `δ` is not explicit: the
`2 ^ k` operations of the RAM analysis are not claimed for multi-tape machines.

## Main definitions

* `Cslib.Complexity.ColorfulPathInstance`: graph, color list, and target length `k`, encoded by
  `Cslib.Complexity.encColorfulPathInstance`.
* `Cslib.Complexity.ColorfulPath`: colorful paths on `k` vertices with colors less than `k`, the
  colors given by a list (`Cslib.Complexity.colorOf`).
* `Cslib.Complexity.ColorCoding.Reaches`: the colorful paths with a given color set and last
  vertex.
* `Cslib.Complexity.ColorCoding.table`: the dynamic programming table over color sets.
* `Cslib.Complexity.ColorCoding.tableImpl`: array- and hash-map-backed compiler implementation of
  `Cslib.Complexity.ColorCoding.table`.
* `Cslib.Complexity.ColorCoding.TableInput`: graph, color list, and unary mask count `numSets`
  for `Cslib.Complexity.ColorCoding.computableInPolyTime_table`.
* `Cslib.Complexity.colorfulPathBool`: the decider.
* `Cslib.Complexity.colorfulPathBoolImpl`: array- and hash-map-backed compiler implementation of
  `Cslib.Complexity.colorfulPathBool`.

## Main results

* `Cslib.Complexity.ColorCoding.reaches_iff`: the recurrence of the dynamic programming.
* `Cslib.Complexity.ColorCoding.mem_table_getD`: correctness of the table: the entry at a color
  set lists exactly the endpoints of colorful paths with that color set.
* `Cslib.Complexity.ColorCoding.table_eq_tableImpl`: unconditional `@[csimp]` equivalence of
  `Cslib.Complexity.ColorCoding.table` and `Cslib.Complexity.ColorCoding.tableImpl`.
* `Cslib.Complexity.ColorCoding.exists_reaches_iff`: colorful paths with color set
  `{0, …, k - 1}` are the colorful paths on `k` vertices with colors less than `k`.
* `Cslib.Complexity.colorfulPathBool_eq_true_iff`: correctness of the decider.
* `Cslib.Complexity.colorfulPathBool_eq_colorfulPathBoolImpl`: unconditional `@[csimp]`
  equivalence of `Cslib.Complexity.colorfulPathBool` and `Cslib.Complexity.colorfulPathBoolImpl`.
* `Cslib.Complexity.ColorCoding.computableInPolyTime_table`: the table on `N` color sets is
  polynomial-time for `N` in unary.
* `Cslib.Complexity.ColorfulPath_decidableInExpTime`, `Cslib.Complexity.ColorfulPath_mem_FPT`:
  colorful k-Path in time `2 ^ O(k)` times a polynomial, and in `FPT`.

## References

* [N. Alon, R. Yuster, U. Zwick, *Color-coding*][AlonYusterZwick1995]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An instance of `Cslib.Complexity.ColorfulPath`: a graph `graph`, a list of vertex
colors `colors` parallel to its vertex list (`Cslib.Complexity.colorOf`), and a target path length
`length`. -/
@[ext]
structure ColorfulPathInstance where
  /-- The input graph. -/
  graph : Graph
  /-- Vertex colors listed parallel to `graph.vertices` (`Cslib.Complexity.colorOf`). -/
  colors : List ℕ
  /-- The target number of vertices (and available colors). -/
  length : ℕ
deriving DecidableEq, Repr

/-- Binary encoding of `ColorfulPathInstance` as `(graph, (colors, length))`. -/
enc_structure encColorfulPathInstance : ColorfulPathInstance where
  graph : encGraph, colors : (encList encNat), length : encNat

/-- **Colorful k-Path** [CyganEtAl2015, Section 5.2]: the instances `⟨G, cs, k⟩` such that `G` has a
path on `k` vertices whose colors are pairwise distinct and less than `k`; colors are given by a
list parallel to the vertex list (`Cslib.Complexity.colorOf`). -/
@[expose]
def ColorfulPath : Set ColorfulPathInstance :=
  {x | ∃ p : List ℕ, x.graph.IsVertexPath p ∧ p.length = x.length ∧
    (p.map (colorOf x.graph x.colors)).Nodup ∧
      ∀ v ∈ p, colorOf x.graph x.colors v < x.length}

theorem mem_ColorfulPath_iff {G : Graph} {cs : List ℕ} {k : ℕ} :
    (⟨G, cs, k⟩ : ColorfulPathInstance) ∈ ColorfulPath ↔
      ∃ p : List ℕ, G.IsVertexPath p ∧ p.length = k ∧
        (p.map (colorOf G cs)).Nodup ∧ ∀ v ∈ p, colorOf G cs v < k :=
  Iff.rfl

namespace ColorCoding

variable (G : Graph) (χ : ℕ → ℕ)

/-- The color set `m`, read as a bit mask, is the set of colors of a colorful path of `G`
ending at `v`. -/
def Reaches (m v : ℕ) : Prop :=
  ∃ p : List ℕ, G.IsVertexPath (p ++ [v]) ∧ ((p ++ [v]).map χ).Nodup ∧
    ∀ c, m.testBit c = true ↔ c ∈ (p ++ [v]).map χ

/-- Unfolding `ColorCoding.Reaches` for external `module` clients. -/
theorem reaches_iff_exists {G : Graph} {χ : ℕ → ℕ} {m v : ℕ} :
    Reaches G χ m v ↔ ∃ p : List ℕ, G.IsVertexPath (p ++ [v]) ∧ ((p ++ [v]).map χ).Nodup ∧
      ∀ c, m.testBit c = true ↔ c ∈ (p ++ [v]).map χ :=
  Iff.rfl

/-- The entry of the dynamic programming table at the color set `m`, given the entries at
smaller color sets: the vertices `v` with `χ v ∈ m` such that `m = {χ v}`, or some neighbor of
`v` is in the entry at `m \ {χ v}`. -/
@[expose]
def entry (T : List (List ℕ)) (m : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => m.testBit (χ v) &&
    (m == 2 ^ χ v || (T.getD (m - 2 ^ χ v) []).any fun u => G.adjBool u v)

/-- The dynamic programming table on the color sets `0, …, N - 1`. -/
@[expose]
def table (N : ℕ) : List (List ℕ) :=
  (List.range N).foldl (fun T m => T ++ [entry G χ T m]) []

variable {G χ}

/-- **The recurrence of the dynamic programming** [CyganEtAl2015, Lemma 5.5]: a colorful path with
color set `m` ends at `v` exactly when `χ v ∈ m`, and either `m = {χ v}` or a colorful path with
color set `m \ {χ v}` ends at a neighbor of `v`. -/
theorem reaches_iff {m v : ℕ} :
    Reaches G χ m v ↔ v ∈ G.vertices ∧ m.testBit (χ v) = true ∧
      (m = 2 ^ χ v ∨ ∃ u, Reaches G χ (m - 2 ^ χ v) u ∧ G.toSimpleGraph.Adj u v) := by
  constructor
  · rintro ⟨p, hp, hnd, hm⟩
    have hbit : m.testBit (χ v) = true := (hm _).2 (by simp)
    refine ⟨hp.2.1 v (by simp), hbit, ?_⟩
    rcases List.eq_nil_or_concat' p with rfl | ⟨L, u, rfl⟩
    · exact .inl (Nat.eq_two_pow_of_testBit fun c => by simpa using hm c)
    · rw [List.map_append, List.nodup_append] at hnd
      have hch := List.isChain_append.1 hp.2.2
      have hva : χ v ∉ (L ++ [u]).map χ := fun h => hnd.2.2 _ h _ (by simp) rfl
      refine .inr ⟨u, ⟨L, ⟨(List.nodup_append.1 hp.1).1,
        fun x hx => hp.2.1 x (List.mem_append_left _ hx), hch.1⟩, hnd.1, fun c => ?_⟩,
        hch.2.2 u (by simp) v (by simp)⟩
      simp only [Nat.testBit_sub_two_pow hbit, Bool.and_eq_true, hm, decide_eq_true_iff,
        List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
      grind
  · rintro ⟨hv, hbit, rfl | ⟨u, ⟨p, hp, hnd, hm⟩, hadj⟩⟩
    · exact ⟨[], ⟨by simp, by simp [hv], by simp⟩, by simp,
        fun c => by simp [Nat.testBit_two_pow, eq_comm]⟩
    · have hva : χ v ∉ (p ++ [u]).map χ := fun h => by
        simpa [Nat.testBit_sub_two_pow hbit] using (hm (χ v)).2 h
      refine ⟨p ++ [u], ⟨List.nodup_append.2 ⟨hp.1, by simp, by grind [List.mem_map_of_mem]⟩,
        fun x hx => by grind [hp.2.1],
        List.isChain_append.2 ⟨hp.2.2, by simp, by simp [hadj]⟩⟩,
        List.map_append ▸ List.nodup_append.2 ⟨hnd, by simp, by grind⟩, fun c => ?_⟩
      rw [List.map_append, List.mem_append, ← hm c, Nat.testBit_sub_two_pow hbit,
        Bool.and_eq_true, decide_eq_true_iff, List.map_singleton, List.mem_singleton]
      by_cases hc : c = χ v <;> simp [hc, hbit]

theorem table_succ (N : ℕ) :
    table G χ (N + 1) = table G χ N ++ [entry G χ (table G χ N) N] := by
  simp only [table, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_table (N : ℕ) : (table G χ N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [table_succ, List.length_append, ih, List.length_singleton]

/-- **Correctness of the colorful-path table** [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5]: below `N`, the entry at the color set `m` lists the vertices at
which some colorful path with color set `m` ends. -/
theorem mem_table_getD {N m v : ℕ} (hm : m < N) :
    v ∈ (table G χ N).getD m [] ↔ Reaches G χ m v := by
  induction N generalizing m v with
  | zero => omega
  | succ N ih =>
    rw [table_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [List.getD_append _ _ _ _ (by rwa [length_table])]
      exact ih hm
    · rw [List.getD_append_right _ _ _ _ (by rw [length_table]), length_table, Nat.sub_self,
        List.getD_cons_zero, entry, List.mem_filter, Graph.mem_distinctVertices,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, reaches_iff]
      refine and_congr_right fun _ => and_congr_right fun hbit => or_congr_right ?_
      exact exists_congr fun u =>
        and_congr (ih (Nat.sub_lt_self (Nat.two_pow_pos _) (Nat.ge_two_pow_of_testBit hbit)))
          (Graph.adjBool_eq_true_iff G u v)

/-- The colorful paths on `k` vertices with colors less than `k` are the colorful paths ending
anywhere with color set `{0, …, k - 1}`. -/
theorem exists_reaches_iff {k : ℕ} (hk : 0 < k) :
    (∃ v, Reaches G χ (2 ^ k - 1) v) ↔ ∃ p : List ℕ, G.IsVertexPath p ∧ p.length = k ∧
      (p.map χ).Nodup ∧ ∀ v ∈ p, χ v < k := by
  constructor
  · rintro ⟨v, p, hp, hnd, hm⟩
    have hfs : ((p ++ [v]).map χ).toFinset = Finset.range k := Finset.ext fun c => by
      simpa [Nat.testBit_two_pow_sub_one, or_comm] using (hm c).symm
    refine ⟨p ++ [v], hp, ?_, hnd, fun x hx => ?_⟩
    · rw [← List.length_map (f := χ), ← List.toFinset_card_of_nodup hnd, hfs, Finset.card_range]
    · simpa [← Finset.mem_range, ← hfs, or_comm] using List.mem_map_of_mem hx
  · rintro ⟨p, hp, hlen, hnd, hlt⟩
    rcases List.eq_nil_or_concat' p with rfl | ⟨L, v, rfl⟩
    · exact absurd hlen.symm hk.ne'
    have hfs : ((L ++ [v]).map χ).toFinset = Finset.range k := Finset.eq_of_subset_of_card_le
      (fun c hc => by simp only [List.mem_toFinset, List.mem_map, Finset.mem_range] at hc ⊢; grind)
      (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, List.length_map, hlen])
    exact ⟨v, L, hp, hnd, fun c => by
      simp [Nat.testBit_two_pow_sub_one, ← Finset.mem_range, ← hfs, or_comm]⟩

/-! ### Compiled array- and hash-map-backed dynamic programming -/

/-- Deduplicated vertices of a graph paired with their dense-index lookup map. -/
private structure IndexedVerts where
  /-- Distinct vertices in first-occurrence order. -/
  verts : Array ℕ
  /-- Map from each distinct vertex to its dense index in `verts`. -/
  idx : Std.HashMap ℕ ℕ

/-- Deduplicated vertices of a graph paired with their first-occurrence colors and dense-index
lookup map. -/
private structure IndexedColoredVerts where
  /-- Distinct vertices in first-occurrence order. -/
  verts : Array ℕ
  /-- First-occurrence vertex colors aligned with `verts`. -/
  colors : Array ℕ
  /-- Map from each distinct vertex to its dense index in `verts`. -/
  idx : Std.HashMap ℕ ℕ

/-- One dynamic-programming row represented both as a boolean reachability array and as the
corresponding vertex list in `Graph.distinctVertices` order. -/
private structure RowWithList where
  /-- Boolean reachability flags indexed by dense vertex index. -/
  bits : Array Bool
  /-- Reachable vertices in `Graph.distinctVertices` order. -/
  verts : List ℕ

/-- Accumulator state for computing `Cslib.Complexity.ColorCoding.tableImpl` row by row. -/
private structure DpTableState where
  /-- Boolean reachability rows for masks computed so far. -/
  dpBits : Array (Array Bool)
  /-- Vertex-list rows for masks computed so far. -/
  rows : Array (List ℕ)

private def IdxInv (verts : Array ℕ) (idx : Std.HashMap ℕ ℕ) : Prop :=
  ∀ (v i : ℕ), idx[v]? = some i ↔ verts[i]? = some v

private def AdjInv (G : Graph) (verts : Array ℕ) (adj : Array (List ℕ)) : Prop :=
  ∀ (iv j : ℕ), j ∈ adj[iv]?.getD [] ↔
    ∃ u v, verts[j]? = some u ∧ verts[iv]? = some v ∧ G.toSimpleGraph.Adj u v

private def DpBitsInv (G : Graph) (χ : ℕ → ℕ) (verts : Array ℕ)
    (dpBits : Array (Array Bool)) : Prop :=
  ∀ (r : ℕ), r < dpBits.size → ∀ (i : ℕ),
    (dpBits[r]?.getD #[])[i]?.getD false = true ↔ ∃ v, verts[i]? = some v ∧ Reaches G χ r v

private def indexVertsLoop : List ℕ → Array ℕ → Std.HashMap ℕ ℕ → IndexedVerts
  | [], verts, idx => ⟨verts, idx⟩
  | v :: vs, verts, idx =>
    if idx.contains v then
      indexVertsLoop vs verts idx
    else
      let i := verts.size
      indexVertsLoop vs (verts.push v) (idx.insert v i)

private def indexVertsColorsLoop :
    List ℕ → List ℕ → Array ℕ → Array ℕ → Std.HashMap ℕ ℕ → IndexedColoredVerts
  | [], _, verts, cols, idx => ⟨verts, cols, idx⟩
  | v :: vs, cs, verts, cols, idx =>
    let cs' := cs.tail
    if idx.contains v then
      indexVertsColorsLoop vs cs' verts cols idx
    else
      let i := verts.size
      indexVertsColorsLoop vs cs' (verts.push v) (cols.push (cs.headD 0)) (idx.insert v i)

private def addEdge (idx : Std.HashMap ℕ ℕ) (adj : Array (List ℕ)) :
    ℕ × ℕ → Array (List ℕ)
  | (u, v) =>
    if u == v then adj
    else
      match idx[u]?, idx[v]? with
      | some iu, some iv =>
        let adj := adj.setIfInBounds iu (iv :: adj.getD iu [])
        adj.setIfInBounds iv (iu :: adj.getD iv [])
      | _, _ => adj

private def isReachable (dpBits : Array (Array Bool)) (adj : Array (List ℕ))
    (m c i : ℕ) : Bool :=
  if m.testBit c then
    let pow := 1 <<< c
    if m == pow then true
    else
      let prevRow := dpBits.getD (m - pow) #[]
      (adj.getD i []).any fun j => prevRow.getD j false
  else false

private def fillRowWithList (verts colors : Array ℕ) (adj : Array (List ℕ))
    (dpBits : Array (Array Bool)) (m : ℕ) :
    ℕ → Array Bool → List ℕ → RowWithList
  | 0, rowBits, rowList => ⟨rowBits, rowList⟩
  | k + 1, rowBits, rowList =>
    if isReachable dpBits adj m (colors.getD k 0) k then
      fillRowWithList verts colors adj dpBits m k
        (rowBits.setIfInBounds k true) (verts.getD k 0 :: rowList)
    else
      fillRowWithList verts colors adj dpBits m k rowBits rowList

private abbrev entryPred (G : Graph) (χ : ℕ → ℕ) (m v : ℕ) : Bool :=
  m.testBit (χ v) &&
    (m == 2 ^ χ v || ((table G χ m).getD (m - 2 ^ χ v) []).any fun u => G.adjBool u v)

private theorem idxInv_step {verts : Array ℕ} {idx : Std.HashMap ℕ ℕ} {pref : List ℕ}
    (hv : verts.toList = pref.eraseDups) (hi : IdxInv verts idx) (v : ℕ) :
    (idx.contains v = true → verts.toList = (pref ++ [v]).eraseDups) ∧
    (idx.contains v = false → v ∉ pref ∧
      (verts.push v).toList = (pref ++ [v]).eraseDups ∧
      IdxInv (verts.push v) (idx.insert v verts.size)) := by
  have hcont : idx.contains v = true ↔ v ∈ pref := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists,
      ← List.mem_eraseDups (l := pref), ← hv, Array.mem_toList_iff, Array.mem_iff_getElem?]
    exact exists_congr (hi v)
  refine ⟨fun hc => by simp [List.eraseDups_append, List.cons_removeAll, hcont.1 hc, hv],
    fun hc => ?_⟩
  have hnot : v ∉ pref := by grind
  exact ⟨hnot, by simp [List.eraseDups_append, List.cons_removeAll, List.eraseDups_cons, hnot, hv],
    fun w i => by grind [hi w i, hi v i, Std.HashMap.getElem?_eq_none_of_contains_eq_false hc]⟩

private theorem indexVertsLoop_spec :
    ∀ (vs pref : List ℕ) (verts : Array ℕ) (idx : Std.HashMap ℕ ℕ),
      verts.toList = pref.eraseDups → IdxInv verts idx →
      let res := indexVertsLoop vs verts idx
      res.verts.toList = (pref ++ vs).eraseDups ∧ IdxInv res.verts res.idx
  | [], _, _, _, hv, hi => by simpa [indexVertsLoop] using ⟨hv, hi⟩
  | v :: vs, pref, verts, idx, hv, hi => by
    unfold indexVertsLoop
    obtain ⟨hseen, hnew⟩ := idxInv_step hv hi v
    cases hc : idx.contains v
    · obtain ⟨_, hv', hi'⟩ := hnew hc
      simpa [List.append_assoc] using indexVertsLoop_spec vs (pref ++ [v]) _ _ hv' hi'
    · simpa [List.append_assoc] using indexVertsLoop_spec vs (pref ++ [v]) _ _ (hseen hc) hi

private theorem indexVertsColorsLoop_spec (G : Graph) (allCs : List ℕ) :
    ∀ (vs cs pref : List ℕ) (verts cols : Array ℕ) (idx : Std.HashMap ℕ ℕ),
      G.vertices = pref ++ vs →
      (∀ j, cs.getD j 0 = allCs.getD (pref.length + j) 0) →
      verts.toList = pref.eraseDups →
      IdxInv verts idx →
      cols.size = verts.size →
      (∀ (i v : ℕ), verts[i]? = some v → cols[i]?.getD 0 = colorOf G allCs v) →
      let res := indexVertsColorsLoop vs cs verts cols idx
      res.verts.toList = G.distinctVertices ∧ IdxInv res.verts res.idx ∧
        ∀ (i v : ℕ), res.verts[i]? = some v → res.colors[i]?.getD 0 = colorOf G allCs v
  | [], _, pref, verts, cols, idx, hG, _, hv, hi, _, hcol =>
    ⟨by simpa [indexVertsColorsLoop, Graph.distinctVertices,
      selectDistinct_replicate_eq_eraseDups, hG] using hv, hi, hcol⟩
  | v :: vs, cs, pref, verts, cols, idx, hG, hcs, hv, hi, hcsz, hcol => by
    unfold indexVertsColorsLoop
    obtain ⟨hseen, hnew⟩ := idxInv_step hv hi v
    have htail j : cs.tail.getD j 0 = allCs.getD ((pref ++ [v]).length + j) 0 := by
      cases cs <;> simpa [Nat.add_assoc, Nat.add_comm 1 j] using hcs (j + 1)
    cases hc : idx.contains v
    · obtain ⟨hnot, hv', hi'⟩ := hnew hc
      have hcv : cs.headD 0 = colorOf G allCs v := by
        cases cs <;> simpa [colorOf, hG, List.idxOf_append_of_notMem hnot] using hcs 0
      exact indexVertsColorsLoop_spec G allCs vs cs.tail (pref ++ [v]) _ _ _
        (by simpa [List.append_assoc] using hG) htail hv' hi' (by simp [hcsz])
        fun i w hw => by grind [hcol i w]
    · exact indexVertsColorsLoop_spec G allCs vs cs.tail (pref ++ [v]) _ _ _
        (by simpa [List.append_assoc] using hG) htail (hseen hc) hi hcsz hcol

private theorem addEdge_spec {verts : Array ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : IdxInv verts idx) {adj : Array (List ℕ)} (hsz : adj.size = verts.size) (u v : ℕ) :
    (addEdge idx adj (u, v)).size = verts.size ∧
    ∀ (iv j : ℕ), j ∈ (addEdge idx adj (u, v))[iv]?.getD [] ↔
      (u ≠ v ∧ ((idx[u]? = some j ∧ idx[v]? = some iv) ∨
        (idx[v]? = some j ∧ idx[u]? = some iv))) ∨ j ∈ adj[iv]?.getD [] := by
  dsimp only [addEdge]
  split_ifs with he
  · simp [beq_iff_eq.1 he, hsz]
  · split
    · rename_i _ _ hu hv
      exact ⟨by simp [hsz], fun iv j => by
        simp only [Array.getD_eq_getD_getElem?]
        grind [(hidx _ _).1 hu, (hidx _ _).1 hv]⟩
    · exact ⟨hsz, fun iv j => by grind⟩

private theorem foldl_addEdge_spec {verts : Array ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : IdxInv verts idx) :
    ∀ (es : List (ℕ × ℕ)) (adj : Array (List ℕ)), adj.size = verts.size →
      (es.foldl (addEdge idx) adj).size = verts.size ∧
      ∀ (iv j : ℕ), j ∈ (es.foldl (addEdge idx) adj)[iv]?.getD [] ↔
        (∃ u v, verts[j]? = some u ∧ verts[iv]? = some v ∧ u ≠ v ∧
          ((u, v) ∈ es ∨ (v, u) ∈ es)) ∨ j ∈ adj[iv]?.getD []
  | [], _, hsz => ⟨hsz, by simp⟩
  | (u, v) :: es, adj, hsz => by
    obtain ⟨hsz', hstep⟩ := addEdge_spec hidx hsz u v
    obtain ⟨hsz'', hmem⟩ := foldl_addEdge_spec hidx es _ hsz'
    simp only [List.foldl_cons]
    exact ⟨hsz'', fun iv j => by
      grind [hmem iv j, hstep iv j, hidx u j, hidx v iv, hidx v j, hidx u iv]⟩

private theorem adjInv_buildAdj (G : Graph) {verts : Array ℕ} {idx : Std.HashMap ℕ ℕ}
    (hidx : IdxInv verts idx) :
    AdjInv G verts (G.edges.foldl (addEdge idx) (Array.replicate verts.size [])) := by
  obtain ⟨_, hmem⟩ := foldl_addEdge_spec hidx G.edges (Array.replicate verts.size [])
    Array.size_replicate
  exact fun iv j => by grind [hmem iv j, Graph.toSimpleGraph_adj]

private theorem isReachable_eq_true_iff {G : Graph} {χ : ℕ → ℕ} {verts : Array ℕ}
    {adj : Array (List ℕ)} {dpBits : Array (Array Bool)} {m i v : ℕ}
    (hverts : verts.toList = G.distinctVertices) (hadj : AdjInv G verts adj)
    (hdp : DpBitsInv G χ verts dpBits) (hm : m = dpBits.size) (hvi : verts[i]? = some v) :
    isReachable dpBits adj m (χ v) i = true ↔ Reaches G χ m v := by
  have hvmem (u : ℕ) : u ∈ G.vertices ↔ ∃ (j : ℕ), verts[j]? = some u := by
    rw [← Graph.mem_distinctVertices, ← hverts, Array.mem_toList_iff, Array.mem_iff_getElem?]
  dsimp only [isReachable]
  rw [Nat.shiftLeft_eq, Nat.one_mul, reaches_iff]
  split_ifs with hbit heq
  · simp [beq_iff_eq.1 heq, (hvmem v).2 ⟨i, hvi⟩]
  · have hlt := Nat.lt_of_lt_of_eq
      (Nat.sub_lt_self (Nat.two_pow_pos _) (Nat.ge_two_pow_of_testBit hbit)) hm
    simp only [List.any_eq_true, Array.getD_eq_getD_getElem?, hadj i, hdp _ hlt,
      (hvmem v).2 ⟨i, hvi⟩, hbit, true_and, beq_iff_eq.not.1 heq, false_or]
    exact ⟨by grind, fun ⟨u, hr, ha⟩ =>
      ((hvmem u).1 (reaches_iff.1 hr).1).elim fun j hj => ⟨j, ⟨u, v, hj, hvi, ha⟩, u, hj, hr⟩⟩
  · simp [hbit]

private theorem dpBitsInv_push {G : Graph} {χ : ℕ → ℕ} {verts : Array ℕ}
    {dpBits : Array (Array Bool)} {rb : Array Bool} (hdp : DpBitsInv G χ verts dpBits)
    (hrb : ∀ (i : ℕ),
      rb[i]?.getD false = true ↔ ∃ v, verts[i]? = some v ∧ Reaches G χ dpBits.size v) :
    DpBitsInv G χ verts (dpBits.push rb) := fun r hr i => by
  grind [hdp r, hrb i]

private theorem fillRowWithList_spec {G : Graph} {χ : ℕ → ℕ} {verts colors : Array ℕ}
    {adj : Array (List ℕ)} {dpBits : Array (Array Bool)} {m : ℕ}
    (hverts : verts.toList = G.distinctVertices)
    (hcols : ∀ (i v : ℕ), verts[i]? = some v → colors[i]?.getD 0 = χ v)
    (hadj : AdjInv G verts adj) (hdp : DpBitsInv G χ verts dpBits) (hm : m = dpBits.size) :
    ∀ (k : ℕ), k ≤ verts.size → ∀ (rowBits : Array Bool) (rowList : List ℕ),
      rowBits.size = verts.size →
      (∀ (j : ℕ),
        rowBits[j]?.getD false = true ↔ k ≤ j ∧ ∃ v, verts[j]? = some v ∧ Reaches G χ m v) →
      let res := fillRowWithList verts colors adj dpBits m k rowBits rowList
      (∀ (j : ℕ), res.bits[j]?.getD false = true ↔ ∃ v, verts[j]? = some v ∧ Reaches G χ m v) ∧
      res.verts = (verts.toList.take k).filter (entryPred G χ m) ++ rowList
  | 0, _, _, _, _, hrow => by simpa [fillRowWithList] using hrow
  | k + 1, hk, rowBits, rowList, hsz, hrow => by
    have hkv : k < verts.size := Nat.lt_of_succ_le hk
    have hvk : verts[k]? = some verts[k] := Array.getElem?_eq_getElem hkv
    have hreach : isReachable dpBits adj m (colors.getD k 0) k = true ↔ Reaches G χ m verts[k] :=
      (Array.getD_eq_getD_getElem? .. ▸ hcols k _ hvk) ▸
        isReachable_eq_true_iff hverts hadj hdp hm hvk
    have hmem := mem_table_getD (G := G) (χ := χ) (v := verts[k]) (Nat.lt_succ_self m)
    rw [table_succ, List.getD_append_right _ _ _ _ (length_table m).le, length_table,
      Nat.sub_self, List.getD_cons_zero, entry, List.mem_filter] at hmem
    have hpred : entryPred G χ m verts[k] = isReachable dpBits adj m (colors.getD k 0) k :=
      Bool.eq_iff_iff.2 (by grind [hverts ▸ Array.getElem_mem_toList hkv])
    rw [fillRowWithList, List.take_succ_eq_append_getElem (by simp [hkv]), Array.getElem_toList,
      List.filter_append, List.filter_cons, List.filter_nil, List.append_assoc, hpred]
    cases hr : isReachable dpBits adj m (colors.getD k 0) k
    · simpa using fillRowWithList_spec hverts hcols hadj hdp hm k (by omega) rowBits rowList hsz
        fun j => by grind [hrow j]
    · simpa [Array.getD_eq_getD_getElem?, hkv] using fillRowWithList_spec hverts hcols hadj hdp hm
        k (by omega) (rowBits.setIfInBounds k true) (verts.getD k 0 :: rowList) (by simp [hsz])
        fun j => by grind [hrow j]

private theorem fold_dpTable_spec {G : Graph} {χ : ℕ → ℕ} {verts colors : Array ℕ}
    {adj : Array (List ℕ)} (hverts : verts.toList = G.distinctVertices)
    (hcols : ∀ (i v : ℕ), verts[i]? = some v → colors[i]?.getD 0 = χ v)
    (hadj : AdjInv G verts adj) :
    ∀ (N : ℕ),
      let st := Nat.fold N (fun m _ (st : DpTableState) =>
        let ⟨dpBits, rows⟩ := st
        let res := fillRowWithList verts colors adj dpBits m verts.size
          (Array.replicate verts.size false) []
        ⟨dpBits.push res.bits, rows.push res.verts⟩) (DpTableState.mk #[] #[])
      st.dpBits.size = N ∧ DpBitsInv G χ verts st.dpBits ∧ st.rows.toList = table G χ N
  | 0 => ⟨by simp, by simp [DpBitsInv], by simp [table]⟩
  | N + 1 => by
    obtain ⟨hsz, hdp, hrows⟩ := fold_dpTable_spec hverts hcols hadj N
    have ⟨hrmem, hrl⟩ := fillRowWithList_spec hverts hcols hadj hdp hsz.symm verts.size le_rfl
      (Array.replicate verts.size false) [] Array.size_replicate fun j => by grind
    rw [Nat.fold_succ]
    refine ⟨by simp only [Array.size_push, hsz], dpBitsInv_push hdp fun i => by grind [hrmem i], ?_⟩
    rw [Array.toList_push, hrows, hrl, List.append_nil, List.take_of_length_le (by simp), hverts,
      table_succ]
    rfl

private theorem fold_rowBits_spec {G : Graph} {χ : ℕ → ℕ} {verts colors : Array ℕ}
    {adj : Array (List ℕ)} {dpBits : Array (Array Bool)} {m : ℕ}
    (hverts : verts.toList = G.distinctVertices)
    (hcols : ∀ (i v : ℕ), verts[i]? = some v → colors[i]?.getD 0 = χ v)
    (hadj : AdjInv G verts adj) (hdp : DpBitsInv G χ verts dpBits) (hm : m = dpBits.size) :
    ∀ (k : ℕ), k ≤ verts.size →
      let rb := Nat.fold k (fun i _ rowBits =>
        if isReachable dpBits adj m (colors.getD i 0) i then rowBits.setIfInBounds i true
        else rowBits) (Array.replicate verts.size false)
      rb.size = verts.size ∧
      ∀ (j : ℕ), rb[j]?.getD false = true ↔
        j < k ∧ ∃ v, verts[j]? = some v ∧ Reaches G χ m v
  | 0, _ => ⟨by simp, fun j => by grind [Nat.fold_zero]⟩
  | k + 1, hk => by
    obtain ⟨hsz, hrow⟩ := fold_rowBits_spec hverts hcols hadj hdp hm k (by omega)
    have hvk : verts[k]? = some verts[k] := Array.getElem?_eq_getElem (Nat.lt_of_succ_le hk)
    have hreach : isReachable dpBits adj m (colors.getD k 0) k = true ↔ Reaches G χ m verts[k] :=
      (Array.getD_eq_getD_getElem? .. ▸ hcols k _ hvk) ▸
        isReachable_eq_true_iff hverts hadj hdp hm hvk
    rw [Nat.fold_succ]
    split_ifs <;> exact ⟨by simp only [Array.size_setIfInBounds, hsz], fun j => by grind [hrow j]⟩

private theorem fold_dpBits_spec {G : Graph} {χ : ℕ → ℕ} {verts colors : Array ℕ}
    {adj : Array (List ℕ)} (hverts : verts.toList = G.distinctVertices)
    (hcols : ∀ (i v : ℕ), verts[i]? = some v → colors[i]?.getD 0 = χ v)
    (hadj : AdjInv G verts adj) :
    ∀ (N : ℕ),
      let dpBits := Nat.fold N (fun m _ dpBits =>
        dpBits.push (Nat.fold verts.size (fun i _ rowBits =>
          if isReachable dpBits adj m (colors.getD i 0) i then rowBits.setIfInBounds i true
          else rowBits) (Array.replicate verts.size false))) #[]
      dpBits.size = N ∧ DpBitsInv G χ verts dpBits
  | 0 => ⟨by simp, by simp [DpBitsInv]⟩
  | N + 1 => by
    obtain ⟨hsz, hdp⟩ := fold_dpBits_spec hverts hcols hadj N
    obtain ⟨_, hrmem⟩ := fold_rowBits_spec hverts hcols hadj hdp hsz.symm verts.size le_rfl
    rw [Nat.fold_succ]
    exact ⟨by simp only [Array.size_push, hsz], dpBitsInv_push hdp fun i => by grind [hrmem i]⟩

/-- Compiled array- and hash-map-backed implementation of `Cslib.Complexity.ColorCoding.table`.
Deduplicates `G.vertices` into an index map in one pass, builds undirected non-loop adjacency
lists once, evaluates `χ` once per distinct vertex, and computes all `N` rows over an
`Array (Array Bool)` dynamic-programming table. -/
def tableImpl (G : Graph) (χ : ℕ → ℕ) (N : ℕ) : List (List ℕ) :=
  if N == 0 then []
  else
    let ⟨verts, idx⟩ := indexVertsLoop G.vertices #[] ∅
    let colors := verts.map χ
    let adj := G.edges.foldl (addEdge idx) (Array.replicate verts.size [])
    let st := Nat.fold N (fun m _ (st : DpTableState) =>
      let ⟨dpBits, rows⟩ := st
      let res := fillRowWithList verts colors adj dpBits m verts.size
        (Array.replicate verts.size false) []
      ⟨dpBits.push res.bits, rows.push res.verts⟩) (DpTableState.mk #[] #[])
    st.rows.toList

/-- `Cslib.Complexity.ColorCoding.table` agrees unconditionally with its compiled implementation
`Cslib.Complexity.ColorCoding.tableImpl`. -/
@[csimp]
theorem table_eq_tableImpl :
    (@table : Graph → (ℕ → ℕ) → ℕ → List (List ℕ)) = @tableImpl := by
  funext G χ N
  cases N with
  | zero => rfl
  | succ N =>
    rcases hres : indexVertsLoop G.vertices #[] ∅ with ⟨verts, idx⟩
    have ⟨hverts, hidx⟩ : verts.toList = G.vertices.eraseDups ∧ IdxInv verts idx := by
      simpa [hres] using indexVertsLoop_spec G.vertices [] #[] ∅ rfl (by simp [IdxInv])
    have hvd := hverts.trans (selectDistinct_replicate_eq_eraseDups G.vertices).symm
    obtain ⟨_, _, hrows⟩ := fold_dpTable_spec (χ := χ) (colors := verts.map χ) hvd
      (fun i v hv => by simp [hv]) (adjInv_buildAdj G hidx) (N + 1)
    simpa [tableImpl, hres] using hrows.symm

/-! ### Polynomial time on padded inputs -/

variable (G χ) in
/-- `Cslib.Complexity.ColorCoding.entry` with colors capped at `m`: the same entry
(`Cslib.Complexity.ColorCoding.entry_eq_entryCapped`), whose powers of two have length at most
`m + 1`. -/
private def entryCapped (T : List (List ℕ)) (m : ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => m.testBit (min m (χ v)) &&
    (m == 2 ^ min m (χ v) || (T.getD (m - 2 ^ min m (χ v)) []).any fun u => G.adjBool u v)

private theorem entry_eq_entryCapped (T : List (List ℕ)) (m : ℕ) :
    entry G χ T m = entryCapped G χ T m := by
  refine List.filter_congr fun v _ => ?_
  rcases le_or_gt m (χ v) with h | h
  · have h₂ : m < 2 ^ χ v := Nat.lt_two_pow_self.trans_le (by gcongr)
    simp [min_eq_left h, Nat.testBit_lt_two_pow Nat.lt_two_pow_self, Nat.testBit_lt_two_pow h₂]
  · rw [min_eq_right h.le]

end ColorCoding

namespace ColorCoding

/-- Parameters for building the dynamic-programming table: the input graph, vertex color list
(`Cslib.Complexity.colorOf`), and unary bound `numSets` on color-set masks. -/
@[ext]
structure TableInput where
  /-- The input graph. -/
  graph : Graph
  /-- Vertex colors listed parallel to `graph.vertices` (`Cslib.Complexity.colorOf`). -/
  colors : List ℕ
  /-- Number of color-set masks to tabulate (encoded in unary). -/
  numSets : ℕ
deriving DecidableEq, Repr

/-- Encoding of `ColorCoding.TableInput` with `numSets` in unary (`encUnary`). -/
enc_structure encTableInput : TableInput where
  graph : encGraph, colors : (encList encNat), numSets : encUnary

/-- Binary encoding of dynamic-programming tables (`List (List ℕ)`): lists of vertex lists. -/
abbrev encTable : List (List ℕ) ↪ List Bool := encList (encList encNat)

/-- The input of a step of the table computation: the table parameters, the table so far, and
the color set in unary. -/
@[ext]
structure StepInput where
  /-- Table parameters (`graph`, `colors`, and unary `numSets`). -/
  input : TableInput
  /-- Dynamic-programming table rows accumulated for smaller color-set masks. -/
  table : List (List ℕ)
  /-- Current color-set mask (encoded in unary). -/
  mask : ℕ
deriving DecidableEq, Repr

/-- Encoding of `ColorCoding.StepInput` with `input` under `encTableInput`, `table` under
`encTable`, and `mask` in unary (`encUnary`). -/
enc_structure encStepInput : StepInput where
  input : encTableInput, table : encTable, mask : encUnary

end ColorCoding

section

open scoped ColorCoding

open ComputableInPolyTime in
private theorem computableInPolyTime_entryCapped :
    ComputableInPolyTime
      (fun q : ColorCoding.StepInput =>
        ColorCoding.entryCapped q.input.graph (colorOf q.input.graph q.input.colors) q.table
          q.mask)
      ColorCoding.encStepInput (encList encNat) := by
  let enc := encProd ColorCoding.encStepInput encNat
  have hmask : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ => q.1.mask) enc encNat :=
    unary_to_binary.comp (by polytime)
  have _ := beq hmask (by polytime : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ =>
      2 ^ min q.1.mask (colorOf q.1.input.graph q.1.input.colors q.2)) enc encNat)
  have _ : ComputableInPolyTime (fun q : ColorCoding.StepInput × ℕ =>
      q.1.table.getD (q.1.mask - 2 ^ min q.1.mask (colorOf q.1.input.graph q.1.input.colors q.2))
        []) enc (encList encNat) :=
    listGetD_binary (encA := encList encNat) [] (by polytime) (by polytime)
  polytime [ColorCoding.entryCapped]

open ComputableInPolyTime in
/-- The table on `N` color sets, for `N` in unary (`ColorCoding.TableInput`), is polynomial-time. -/
theorem ColorCoding.computableInPolyTime_table :
    ComputableInPolyTime
      (fun x : TableInput => table x.graph (colorOf x.graph x.colors) x.numSets)
      encTableInput encTable := by
  simp only [table, entry_eq_entryCapped]
  have hV : PolyBounded (fun x : TableInput => (encTableInput x).length)
      (fun x : TableInput => (encList encNat x.graph.distinctVertices).length) :=
    (by polytime : ComputableInPolyTime (fun x : TableInput => x.graph.distinctVertices)
      encTableInput (encList encNat)).polyBounded_length
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (const []) ⟨range.comp (by polytime), ?_, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encList encNat x.graph.distinctVertices).length + 1)
    ⟨by growth_poly, fun x T m _ => ?_⟩
  · have _ := computableInPolyTime_entryCapped.comp (by polytime : ComputableInPolyTime
      (fun q : (TableInput × List (List ℕ)) × ℕ => (⟨q.1.1, q.1.2, q.2⟩ : StepInput))
      (encProd (encProd encTableInput encTable) encUnary) encStepInput)
    polytime
  · simp only [encTable, encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_delimit]
    have := length_encList_sublist encNat
      (l₁ := entryCapped x.graph (colorOf x.graph x.colors) T m) List.filter_sublist
    omega

/-- The padded test of the dynamic programming: whether the table on `numSets` color sets has a
nonempty entry at the color set `numSets - 1`. -/
@[expose]
def ColorCoding.lastEntryNonempty (x : TableInput) : Bool :=
  !((table x.graph (colorOf x.graph x.colors) x.numSets).getD (x.numSets - 1) []).isEmpty

/-- **The color-coding decider for colorful k-paths** [CyganEtAl2015, Lemma 5.5]: accept when
`k = 0`; otherwise check that `k` is at most the number `n` of distinct vertices, and that the table
on the color sets `0, …, 2 ^ k - 1` has a nonempty entry at `{0, …, k - 1}`. -/
@[expose]
def colorfulPathBool (x : ColorfulPathInstance) : Bool :=
  x.length == 0 || (decide (x.length ≤ x.graph.distinctVertices.length) &&
    ColorCoding.lastEntryNonempty
      ⟨x.graph, x.colors, 2 ^ min x.graph.distinctVertices.length x.length⟩)

theorem colorfulPathBool_eq_true_iff (x : ColorfulPathInstance) :
    colorfulPathBool x = true ↔ x ∈ ColorfulPath := by
  obtain ⟨G, cs, k⟩ := x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iff_of_true (by simp [colorfulPathBool]) ⟨[], by simp [Graph.IsVertexPath]⟩
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
  simp only [colorfulPathBool, beq_eq_false_iff_ne.2 hk.ne', Bool.false_or, Bool.and_eq_true,
    decide_eq_true_iff, ColorCoding.lastEntryNonempty, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨fun ⟨hkn, hne⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (by rwa [Nat.min_eq_right hkn] at hne)
    exact (ColorCoding.exists_reaches_iff hk).1 ⟨v, (ColorCoding.mem_table_getD hlt).1 hv⟩
  · have hkn : k ≤ G.distinctVertices.length := hx.elim fun _ h => h.2.1.symm.trans_le h.1.length_le
    obtain ⟨v, hv⟩ := (ColorCoding.exists_reaches_iff hk).2 hx
    exact ⟨hkn, by simpa only [Nat.min_eq_right hkn] using
      List.ne_nil_of_mem ((ColorCoding.mem_table_getD hlt).2 hv)⟩

/-- Compiled array- and hash-map-backed implementation of `Cslib.Complexity.colorfulPathBool`.
Deduplicates `x.graph.vertices` alongside `x.colors` in one pass, builds undirected non-loop
adjacency lists once, and evaluates the boolean reachability table without allocating per-mask
vertex lists. -/
def colorfulPathBoolImpl (x : ColorfulPathInstance) : Bool :=
  if x.length == 0 then true
  else
    let ⟨verts, colors, idx⟩ :=
      ColorCoding.indexVertsColorsLoop x.graph.vertices x.colors #[] #[] ∅
    let n := verts.size
    if n < x.length then false
    else
      let adj := x.graph.edges.foldl (ColorCoding.addEdge idx) (Array.replicate n [])
      let N := 2 ^ x.length
      let dpBits := Nat.fold N (fun m _ dpBits =>
        dpBits.push (Nat.fold n (fun i _ rowBits =>
          if ColorCoding.isReachable dpBits adj m (colors.getD i 0) i then
            rowBits.setIfInBounds i true
          else rowBits) (Array.replicate n false))) #[]
      (dpBits.getD (N - 1) #[]).contains true

/-- `Cslib.Complexity.colorfulPathBool` agrees unconditionally with its compiled implementation
`Cslib.Complexity.colorfulPathBoolImpl`. -/
@[csimp]
theorem colorfulPathBool_eq_colorfulPathBoolImpl : @colorfulPathBool = @colorfulPathBoolImpl := by
  funext ⟨G, cs, k⟩
  cases k with
  | zero => simp [colorfulPathBool, colorfulPathBoolImpl]
  | succ k =>
    rcases hres : ColorCoding.indexVertsColorsLoop G.vertices cs #[] #[] ∅ with ⟨verts, cols, idx⟩
    have ⟨hvd, hidx, hcol⟩ := hres ▸ ColorCoding.indexVertsColorsLoop_spec G cs G.vertices cs []
      #[] #[] ∅ rfl (fun _ => by simp) rfl (by simp [ColorCoding.IdxInv]) rfl (by simp)
    simp only [colorfulPathBoolImpl, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    rw [hres]
    dsimp only at hvd hidx hcol ⊢
    split_ifs with hkn
    · simp [colorfulPathBool, ← hvd, Nat.not_le.2 hkn]
    · have ⟨hdpsz, hdp⟩ := ColorCoding.fold_dpBits_spec hvd hcol
        (ColorCoding.adjInv_buildAdj G hidx) (2 ^ (k + 1))
      have hlt := (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_eq hdpsz.symm
      rw [Bool.eq_iff_iff, colorfulPathBool_eq_true_iff, mem_ColorfulPath_iff,
        ← ColorCoding.exists_reaches_iff (Nat.succ_pos k), Array.contains_iff_mem,
        Array.mem_iff_getElem?, Array.getD_eq_getD_getElem?]
      refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨i, hi⟩ => by grind [(hdp _ hlt i).1 (by grind)]⟩
      obtain ⟨i, hvi⟩ := Array.mem_iff_getElem?.1 (Array.mem_toList_iff.1
        (hvd ▸ Graph.mem_distinctVertices.2 (ColorCoding.reaches_iff.1 hv).1))
      grind [(hdp _ hlt i).2 ⟨v, hvi, hv⟩]

private theorem computableInPolyTime_colorfulPathPad :
    ComputableInPolyTime
      (fun y : ColorfulPathInstance × ℕ => y.1.length == 0 ||
        (decide (y.1.length ≤ y.1.graph.distinctVertices.length) &&
          ColorCoding.lastEntryNonempty ⟨y.1.graph, y.1.colors, y.2⟩))
      (encProd encColorfulPathInstance encUnary) encBool := by
  have _ := ColorCoding.computableInPolyTime_table.comp
    (by polytime : ComputableInPolyTime
      (fun y : ColorfulPathInstance × ℕ =>
        (⟨y.1.graph, y.1.colors, y.2⟩ : ColorCoding.TableInput))
      (encProd encColorfulPathInstance encUnary) ColorCoding.encTableInput)
  polytime [ColorCoding.lastEntryNonempty]

end

/-- **Colorful k-Path in time `2 ^ O(k)` times a polynomial** [AlonYusterZwick1995, Lemma 3.1]
[CyganEtAl2015, Lemma 5.5], on multi-tape machines: the dynamic programming over color sets
(`Cslib.Complexity.colorfulPathBool`) runs on the input padded to length `2 ^ min(n, k)`. The
constant `δ` is not explicit; the bound `2 ^ k` of the RAM analysis is not claimed. -/
theorem ColorfulPath_decidableInExpTime :
    ∃ δ : ℝ,
      DecidableInExpTime ColorfulPath encColorfulPathInstance ColorfulPathInstance.length δ :=
  DecidableInExpTime.of_computableInPolyTime_pad computableInPolyTime_colorfulPathPad
    (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime))
    (fun _ => min_le_right _ _) fun x => (colorfulPathBool_eq_true_iff x).symm

/-- **Colorful k-Path is fixed-parameter tractable** in `k`. -/
theorem ColorfulPath_mem_FPT :
    ColorfulPath ∈ FPT encColorfulPathInstance ColorfulPathInstance.length :=
  ColorfulPath_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

end Cslib.Complexity
