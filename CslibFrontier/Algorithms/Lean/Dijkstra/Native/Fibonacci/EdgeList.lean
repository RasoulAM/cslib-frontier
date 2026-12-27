/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.Bounded
public import CslibFrontier.Algorithms.WordRAM.AdjacencyArrays
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# The bounded search on a list of edges

`edgeListSearchProg` searches a graph given as a list of edges in memory. It builds the adjacency
arrays, clears the distance table, and runs the bounded search. One heap serves many searches: it is
empty before and after each of them.

## Main results

* `Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.edgeListSearchProg_spec`: the distances of a
  search, in time `O(m + n log n)` for `n` vertices and `m` edges, amortized against the potential
  of the heap. The search uses `2 n + 5 m + 1` fresh cells, and changes no other cell outside the
  heap and the table.
* `Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.realizes_edgeListSearchProg`: the machine code of
  the search.
-/

public section

namespace Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory Cslib.Algorithms.WordRAM
open Cslib.DataStructure.PriorityQueue Cslib.WordRAM.Realization

/-- The distance table `table` for `n` vertices, `count` edges at `base`, and the start `src`. -/
structure EdgeListSearchArgs where
  /-- The distance table. -/
  table : Block
  /-- The number of vertices. -/
  n : ℕ
  /-- The number of edges. -/
  count : ℕ
  /-- The address of the edges. -/
  base : ℕ
  /-- The vertex at distance `0`. -/
  src : ℕ

/-- Six-word encoding of `EdgeListSearchArgs`. -/
word_enc_structure edgeListSearchArgsWords : EdgeListSearchArgs where
  table : blockWords,
  n : wordWords,
  count : wordWords,
  base : wordWords,
  src : wordWords

/-- The bounded search on adjacency arrays, from the vertex `rounds`. -/
private def searchProg (x : HeapLayout × StepData) : Memory.Prog Unit :=
  boundedSearchWord (nativeMethods.extractMin x.1) (nativeMethods.insert x.1)
    (nativeMethods.decreaseKey x.1) x.2.table ⟨x.2.offsets, x.2.edges⟩ x.2.n x.2.rounds

private theorem realizes_searchProg :
    Realizes .exact searchProg (appendWords nativeMethods.handleWords stepDataWords)
      (WordEncoding.encode (α := Unit)) nativeMethods.searchSafe (fun _ _ => 0) :=
  nativeMethods.boundedSearch_realizes

/-- Build the adjacency arrays of the edges, clear the distance table, and search. -/
def edgeListSearchProg (x : HeapLayout × EdgeListSearchArgs) : Memory.Prog Unit := do
  let A ← adjacencyArraysProg ⟨x.2.n, x.2.count, x.2.base⟩
  fillConstProg x.2.table.base 0 x.2.n
  searchProg (x.1, ⟨x.2.table, x.2.n, A.1, A.2, x.2.src⟩)

/-- What the machine code of `edgeListSearchProg` needs. -/
def edgeListSearchSafe (w : ℕ) (x : HeapLayout × EdgeListSearchArgs) (s : Memory.State) : Prop :=
  let M := Memory.spec 0
  let p := adjacencyArraysProg ⟨x.2.n, x.2.count, x.2.base⟩
  let A := M.clientResult s p
  let s₁ := M.clientState s p
  let s₂ := M.clientState s₁ (fillConstProg x.2.table.base 0 x.2.n)
  (Fits w 3 ∧ x.2.base + 3 * x.2.count ≤ s.frontier ∧
    Fits w (s.frontier + (2 * x.2.n + 5 * x.2.count + 1)) ∧
    ∀ i < x.2.count, s.mem (x.2.base + 3 * i) < x.2.n ∧ s.mem (x.2.base + 3 * i + 1) < x.2.n) ∧
  Fits w (x.2.table.base + x.2.n) ∧
  nativeMethods.searchSafe w (x.1, ⟨x.2.table, x.2.n, A.1, A.2, x.2.src⟩) s₂

theorem edgeListSearchSafe.fits {w : ℕ} {x : HeapLayout × EdgeListSearchArgs} {s : Memory.State}
    (h : edgeListSearchSafe w x s) : Fits w x.2.n :=
  h.2.1.of_le (Nat.le_add_left _ _)

/-- Uniform `Realizes .exact` certificate for `edgeListSearchProg`. -/
theorem realizes_edgeListSearchProg :
    Realizes .exact edgeListSearchProg
      (appendWords nativeMethods.handleWords edgeListSearchArgsWords)
      (WordEncoding.encode (α := Unit)) edgeListSearchSafe (fun _ _ => 0) := by
  have h₁ := realizes_adjacencyArraysProg
  have h₂ := realizes_fillConstProg_of_fits
  unfold edgeListSearchProg
  realize [h₁, h₂, realizes_searchProg]
  all_goals
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ := h
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆

/-- The heap at `e` is empty and ready for keys at most `K`. -/
def EmptyHeap {w n K : ℕ} {e : HeapLayout} (hV : ValidHeap w n K e) (s : Memory.State) : Prop :=
  (nativeMethods.framed hV).inv s ∧ (nativeMethods.framed hV).abs s = IndexedMinPQ.empty n

/-- The potential of the heap at `e`. -/
def heapPotential (n : ℕ) (e : HeapLayout) (s : Memory.State) : ℕ :=
  FibonacciHeap.potential n ((FibonacciHeap.layout n e.base).abs s)

/-- The potential is `0` if all cells of the heap are. -/
theorem heapPotential_eq_zero {n : ℕ} {e : HeapLayout} {s : Memory.State}
    (h : ∀ a ∈ FibonacciHeap.footprint n e.base, s.mem a = 0) : heapPotential n e s = 0 := by
  have h₀ (c : FibonacciHeap.Cell) : (FibonacciHeap.layout n e.base).abs s c = 0 := by
    simp only [Record.Layout.abs]
    split_ifs with hc
    · exact h _ (FibonacciHeap.addr_mem_footprint hc)
    · rfl
  simp [heapPotential, FibonacciHeap.potential, FibonacciHeap.view, h₀]

/-- An empty heap stays empty while its cells do not change. -/
theorem EmptyHeap.congr {w n K : ℕ} {e : HeapLayout} {hV : ValidHeap w n K e} {s t : Memory.State}
    (h : EmptyHeap hV s) (hmem : ∀ a ∈ FibonacciHeap.footprint n e.base, t.mem a = s.mem a)
    (hfr : s.frontier ≤ t.frontier) (hfit : Fits w t.frontier) :
    EmptyHeap hV t ∧ heapPotential n e t = heapPotential n e s := by
  obtain ⟨h₁, h₂, -, -⟩ := (nativeMethods.framed hV).congr h.1 (s' := t) hmem hfr hfit
  exact ⟨⟨h₁, h₂.trans h.2⟩,
    FibonacciHeap.potential_local hV.fits_n hV.fits_K e.base h.1 hmem hfr hfit⟩

/-- A heap in fresh cells that are `0` is empty. -/
theorem EmptyHeap.of_zeroAbove {w n K : ℕ} {e : HeapLayout} {hV : ValidHeap w n K e}
    {s t : Memory.State} (hz : Memory.ZeroAbove s) (he : e.base = s.frontier) (hmem : t.mem = s.mem)
    (hfr : s.frontier + (9 * n + 5) ≤ t.frontier) (hfit : Fits w t.frontier) : EmptyHeap hV t := by
  have h := FibonacciHeap.framed_allocDirty hV.fits_n hV.fits_K hz
  rw [← he] at h
  have h' : EmptyHeap hV ⟨s.mem, e.base + (9 * n + 5)⟩ := h
  exact (h'.congr (fun a _ => congrFun hmem a) (by dsimp only; omega) hfit).1

private theorem sum_length_edgeAdjacency {n : ℕ} (es : List (Fin n × Fin n × ℕ)) :
    ∑ v, (edgeAdjacency es v).length = es.length := by
  simpa [edgeAdjacency] using
    ForMathlib.List.sum_filter_eq_length (fun e : Fin n × Fin n × ℕ => e.1) .univ es (by simp)

/-- **One bounded search on a list of edges.** The first edge of each vertex `u` is a loop whose
length is the bound `β u`. The table then holds the distances of `boundedDijkstra_spec`. -/
theorem edgeListSearchProg_spec {n K V w base : ℕ} {e : HeapLayout} (hV : ValidHeap w n K e)
    {T : Block} (hT : Dictionary.Memory.Valid T w n V) {es : List (Fin n × Fin n × ℕ)}
    {β : Fin n → ℕ} (src : Fin n) {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hes : HoldsRecords 3 base (es.map edgeRecord) s.mem)
    (hbase : base + 3 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (2 * n + 5 * es.length + 1)))
    (hβ : ∀ u, (edgeAdjacency es u).head? = some (u, β u))
    (hK : ∀ u v c, (v, c) ∈ edgeAdjacency es u → β u + c ≤ K + 1) (hKV : K < V)
    (hK2 : Fits w (2 * K + 2)) (hheap : EmptyHeap hV s) (hTs : T.Allocated s)
    (hdisj : Disjoint (FibonacciHeap.footprint n e.base) T.footprint) :
    let x := (e, ⟨T, n, es.length, base, src⟩)
    let p := edgeListSearchProg x
    let s' := (Memory.spec w).clientState s p
    let pot := heapPotential n e
    ∃ dist : Dictionary.State n, edgeListSearchSafe w x s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      EmptyHeap hV s' ∧ (∀ u : Fin n, Dictionary.Memory.decode (s'.mem (T.base + u)) = dist u) ∧
      dist src = some 0 ∧
      (∀ v d, dist v = some d → Passes (edgeAdjacency es) β [(src, 0)] v d) ∧
      (∀ u v d c, dist u = some d → d < β u → (v, c) ∈ edgeAdjacency es u →
        ∃ d' ≤ d + c, dist v = some d') ∧
      s'.frontier = s.frontier + (2 * n + 5 * es.length + 1) ∧
      (∀ b < s.frontier, b ∉ FibonacciHeap.footprint n e.base → b ∉ T.footprint →
        s'.mem b = s.mem b) ∧
      memoryCost p s + pot s' ≤ 161 * (es.length + n * (Nat.log 2 n + 1)) + pot s := by
  intro x p s' pot
  obtain ⟨A, s₁, hr₁, hs₁, hft₁, hmod₁, hoff, hed, hoffb, hedb, hfr₁, hwf₁, hG₁⟩ :=
    (adjacencyArraysProg_spec hwf hes hbase hfit).exists_eq
  have hTl := hT.length_eq
  have hTs₁ : T.base + n ≤ s₁.frontier := by
    have : T.base + T.length ≤ s.frontier := hTs
    omega
  obtain ⟨_, s₂, -, hs₂, hft₂, hmod₂, hfr₂, hwf₂, hz⟩ :=
    (fillConstProg_spec hwf₁ (hfit.of_le (Nat.zero_le _)) (hfit.of_le (by omega)) hTs₁).exists_eq
  let L : AdjacencyList.Memory.Layout := ⟨A.1, A.2⟩
  have hL : L.Valid n := ⟨hoff⟩
  -- The three parts lie apart.
  have hTmem {a : ℕ} : a ∈ T.footprint ↔ a ∈ Set.Ico T.base (T.base + n) := by
    rw [Block.mem_footprint, Block.Owns, hTl, Set.mem_Ico]
  have hLs {a : ℕ} (ha : a ∈ L.footprint) : s.frontier ≤ a := by
    simp only [AdjacencyList.Memory.Layout.footprint, Finset.mem_union, Block.mem_footprint,
      Block.Owns, L] at ha
    omega
  have hTlt {a : ℕ} (ha : a ∈ T.footprint) : a < s.frontier := by
    rw [hTmem, Set.mem_Ico] at ha
    have : T.base + T.length ≤ s.frontier := hTs
    omega
  have hsame {a : ℕ} (ha : a < s.frontier) (haT : a ∉ T.footprint) : s₂.mem a = s.mem a :=
    (hmod₂.2 a (by omega) (hTmem.not.mp haT)).trans (hmod₁.2 a ha (Set.notMem_empty a))
  obtain ⟨hH, hHabs⟩ := hheap
  obtain ⟨hH₂, hHabs₂, hHf₂, hHr₂⟩ := (nativeMethods.framed hV).congr hH
    (s' := s₂) (fun a ha => hsame ((nativeMethods.framed hV).lt_frontier hH ha)
      (Finset.disjoint_left.mp hdisj ha)) (by omega) (by
        change Fits w (s₂.frontier + 0)
        exact hfit.of_le (by omega))
  have hG₂ : AdjacencyList.Memory.Inv L (edgeAdjacency es) s₂ := hG₁.congr hL
    (fun a ha => hmod₂.2 a (AdjacencyList.Memory.Inv.lt_frontier hG₁ ha)
      (hTmem.not.mp fun h => absurd (hTlt h) (hLs ha).not_gt)) hfr₂.ge
  have hinv : (nativeMethods.dijkstraFramed hV hT hL (edgeAdjacency es)).inv s₂ := by
    refine ⟨hH₂, ⟨hTs.mono (by omega), hG₂, ?_, hwf₂.frontier_fits⟩, ?_, hwf₂.frontier_fits⟩
    · exact Finset.disjoint_left.mpr fun a ha hb => absurd (hTlt ha) (hLs hb).not_gt
    · rw [hHf₂]
      exact Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_union.mp hb).elim
        (Finset.disjoint_left.mp hdisj ha) fun hb =>
          absurd ((nativeMethods.framed hV).lt_frontier hH ha) (hLs hb).not_gt
  have habs : (nativeMethods.dijkstraFramed hV hT hL (edgeAdjacency es)).abs s₂ =
      (IndexedMinPQ.empty n, Dictionary.empty n, edgeAdjacency es) := by
    refine Prod.ext (hHabs₂.trans hHabs) (Prod.ext (funext fun u => ?_) rfl)
    change Dictionary.Memory.decode (s₂.mem (T.base + u)) = none
    rw [hz u u.isLt]
    rfl
  obtain ⟨dist, hsafe, hv, hinv', habs', h₁, h₂, h₃, hfr, hmod, hcost⟩ :=
    boundedSearch_run hV hT hL src hβ hK hKV hK2 hinv habs
  let q := searchProg (e, ⟨T, n, A.1, A.2, src⟩)
  obtain ⟨hv₁, hc₁, -⟩ := framedTriple_iff_realization.mp hft₁
  obtain ⟨hv₂, hc₂, -⟩ := framedTriple_iff_realization.mp hft₂
  have hs' : s' = (Memory.spec w).clientState s₂ q := by
    change (Memory.spec w).clientState s (edgeListSearchProg (e, ⟨T, n, es.length, base, src⟩)) = _
    rw [clientState_width w, clientState_width w, edgeListSearchProg,
      StateTransitionSpec.clientState_bind, hr₁, hs₁, StateTransitionSpec.clientState_bind, hs₂]
  have hpot : pot s₂ = pot s :=
    FibonacciHeap.potential_local hV.fits_n hV.fits_K e.base hH
      (fun a ha => hsame ((nativeMethods.framed hV).lt_frontier hH ha)
        (Finset.disjoint_left.mp hdisj ha)) (by omega) (hfit.of_le (by
          change s₂.frontier + 0 ≤ _
          omega))
  have hcost' : memoryCost p s = memoryCost (adjacencyArraysProg ⟨n, es.length, base⟩) s +
      (memoryCost (fillConstProg T.base 0 n) s₁ + memoryCost q s₂) := by
    dsimp only [p, edgeListSearchProg]
    rw [memoryCost_bind', hr₁, hs₁, memoryCost_bind', hs₂]
  rw [sum_length_edgeAdjacency] at hcost
  rw [hs']
  refine ⟨dist, ⟨⟨hfit.of_le ?_, hbase, hfit, fun i hi => ?_⟩, hfit.of_le ?_, ?_⟩, ?_,
    ⟨hinv'.1, congrArg Prod.fst habs'⟩, fun u => ?_, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · have := src.isLt
    omega
  · have hi' : i < (es.map edgeRecord).length := by simpa using hi
    have h := hes i hi'
    simp only [List.getElem_map] at h
    exact ⟨(h 0).trans_lt (es[i]'hi).1.isLt, (h 1).trans_lt (es[i]'hi).2.1.isLt⟩
  · dsimp only [x]
    omega
  · dsimp only [x]
    rw [hr₁, hs₁, hs₂]
    exact hsafe
  · refine validHistory_bind_step hv₁ ?_
    rw [hr₁, hs₁]
    refine validHistory_bind_step hv₂ ?_
    rw [hs₂]
    exact hv
  · exact congrFun (congrArg (fun x => x.2.1) habs') u
  · exact hfr.trans (hfr₂.trans hfr₁)
  · intro b hb hbH hbT
    rw [← hsame hb hbT]
    refine hmod b (by omega) fun h => (Finset.mem_union.mp h).elim (fun h => hbH ?_) fun h =>
      (Finset.mem_union.mp h).elim hbT fun h => absurd hb (hLs h).not_gt
    exact h
  · have hn : 1 ≤ n := by have := src.isLt; omega
    have hcost : memoryCost q s₂ + pot ((Memory.spec w).clientState s₂ q) ≤
      142 * (es.length + n * (Nat.log 2 n + 1)) + pot s₂ := hcost
    have : n ≤ n * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change memoryCost p s + pot ((Memory.spec w).clientState s₂ q) ≤ _
    omega

end Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci
