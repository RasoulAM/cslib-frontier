/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Bounded
public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci
public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.Memory
import CslibFrontier.DataStructure.StateTransition.TotalCost

/-!
# Memory cost of the bounded search with a Fibonacci heap

One bounded search on a graph with `n` vertices and `m` edges from a seed list with `d` duplicate
vertex entries costs `O(d + m + n log n)` memory units (or `O(m + n log n)` from a single source),
amortized against the potential of the heap. The heap is empty again at the end. So a program can
run many searches with one heap, and the potential is paid for only once.

## Main results

* `Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.boundedDijkstra_run`: admissibility, distances
  and amortized cost of a search from any memory with an empty heap and an empty distance table.
* `Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci.boundedSearch_run`: the same for the word
  program from one vertex, with the entry condition of its machine code
  (`NativeMethods.boundedSearch_realizes`). That code takes a constant number of instructions for
  each memory unit, so a search takes `O(m + n log n)` instructions, amortized.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
-/

public section

namespace Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.WordRAM.Realization

/-- **One bounded search in memory.** From any memory with an empty heap, an empty distance table
and a graph whose lists start with the bounds, every operation is admissible, and the heap is empty
at the end. The distances are those of `boundedDijkstra_spec`. Nothing outside the heap, the table
and the graph changes. The cost and the increase of the heap's potential are together at most
`142 (d + m + n (⌊log₂ n⌋ + 1))`, where `d = l.length - (l.map (·.1)).toFinset.card` is the number
of duplicate vertex entries in `l`. -/
theorem boundedDijkstra_run {n K V w base : ℕ} (hn : Fits w n) (hKw : Fits w K) {T : Block}
    (hT : Dictionary.Memory.Valid T w n V) {A : AdjacencyList.Memory.Layout} (hA : A.Valid n)
    {adj : AdjacencyList.State n} {β : Fin n → ℕ} {l : List (Fin n × ℕ)}
    (hβ : ∀ u, (adj u).head? = some (u, β u)) (hlK : ∀ e ∈ l, e.2 ≤ K)
    (hK : ∀ u v c, (v, c) ∈ adj u → β u + c ≤ K + 1) (hV : K < V) {s : Memory.State}
    (hs : (framed hn hKw base hT hA adj).inv s)
    (habs : (framed hn hKw base hT hA adj).abs s =
      (IndexedMinPQ.empty n, Dictionary.empty n, adj)) :
    let M := framed hn hKw base hT hA adj
    let p : Memory.Prog Unit := link M.methods (boundedDijkstra l)
    let s' := (Memory.spec w).clientState s p
    let pot (s : Memory.State) := FibonacciHeap.potential n ((FibonacciHeap.layout n base).abs s)
    ∃ dist : Dictionary.State n,
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      M.inv s' ∧ M.abs s' = (IndexedMinPQ.empty n, dist, adj) ∧
      (∀ v d, (v, d) ∈ l → ∃ d' ≤ d, dist v = some d') ∧
      (∀ v d, dist v = some d → Passes adj β l v d) ∧
      (∀ u v d c, dist u = some d → d < β u → (v, c) ∈ adj u → ∃ d' ≤ d + c, dist v = some d') ∧
      s'.frontier = s.frontier ∧ (∀ b < s.frontier, b ∉ M.footprint s → s'.mem b = s.mem b) ∧
      (Memory.spec w).totalCost Memory.charge s ((Memory.spec w).clientHistory s p) + pot s' ≤
        142 * (l.length - (l.map (·.1)).toFinset.card + ∑ v, (adj v).length +
          n * (Nat.log 2 n + 1)) + pot s := by
  intro M p s' pot
  obtain ⟨dist, hv, hst, h₁, h₂, h₃, hw⟩ :=
    boundedDijkstra_spec (V := V) hβ hlK hK hV (rate n)
  obtain ⟨_, _, _, _, _, _, h₀⟩ := boundedDijkstra_spec (V := V) hβ hlK hK hV
    fun k => if k = .inspect then 1 else 0
  rw [← habs] at hv hst hw h₀
  obtain ⟨hvE, -, hstate, hinv⟩ := M.simulates_client (boundedDijkstra l) hs hv
  have hcost := (amortized (base := base) hn hKw hT hA adj).client (boundedDijkstra l) hs hv
  have hins : ∀ o ∈ (spec n K V).clientHistory (M.abs s) (boundedDijkstra l),
      kind o ≠ .inspect := fun o ho hk => by
    have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
      (f := fun o => if kind o = OpKind.inspect then 1 else 0) ho)
    simp only [reduceCtorEq, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h₀
    rw [ite_eq_left hk] at h1
    exact absurd (h1.trans h₀) (by decide)
  have hup := (spec n K V).totalCost_le_sum_map (opCharge n K V) (fun o => rate n (kind o))
    (s := M.abs s) fun s o ho => charge_le_rate s o (hins o ho)
  obtain ⟨hmod, -, hroom⟩ := M.modifies_demonic (boundedDijkstra l) hs
    (((spec n K V).demonicValid_iff_validHistory_runClient _ _).mpr hv)
    (((Memory.spec w).clientRun_iff_runClient _ _ _ _ _).mpr ⟨hvE, rfl, rfl, rfl⟩)
  have hfr : s'.frontier = s.frontier :=
    le_antisymm hroom (Memory.frontier_le_clientState s p)
  refine ⟨dist, hvE, hinv, hstate.trans hst, h₁, h₂, h₃, hfr, hmod, ?_⟩
  simp only [Nat.add_zero] at hcost
  refine hcost.trans (Nat.add_le_add_right (hup.trans (hw.trans ?_)) _)
  have hcard : (l.map (·.1)).toFinset.card ≤ n := by
    simpa using (l.map (·.1)).toFinset.card_le_univ
  have hclen : (l.map (·.1)).toFinset.card ≤ l.length := by
    simpa using List.toFinset_card_le (l.map (·.1))
  have hnm : n ≤ ∑ v, (adj v).length := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Nat.succ_le_of_lt (List.length_pos_iff.mpr fun (he : adj u = []) => by simpa [he] using hβ u)
  have hlog : n ≤ n * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [rate]
  rw [Nat.mul_left_comm n 92]
  generalize (l.map (·.1)).toFinset.card = c at hcard hclen
  generalize ∑ v, (adj v).length = m at hnm
  generalize n * (Nat.log 2 n + 1) = nL at hlog
  omega

/-- **One bounded search as a word program.** It starts from `src` at distance `0`, in any memory
with an empty heap, an empty distance table and a graph whose lists start with the bounds. The
memory satisfies the entry condition of the machine code, and the distances and the amortized cost
are as in `boundedDijkstra_run`. -/
theorem boundedSearch_run {n K V w : ℕ} {e : HeapLayout} (hV : ValidHeap w n K e) {T : Block}
    (hT : Dictionary.Memory.Valid T w n V) {A : AdjacencyList.Memory.Layout} (hA : A.Valid n)
    {adj : AdjacencyList.State n} {β : Fin n → ℕ} (src : Fin n)
    (hβ : ∀ u, (adj u).head? = some (u, β u))
    (hK : ∀ u v c, (v, c) ∈ adj u → β u + c ≤ K + 1) (hKV : K < V) (hfit : Fits w (2 * K + 2))
    {s : Memory.State} (hs : (nativeMethods.dijkstraFramed hV hT hA adj).inv s)
    (habs : (nativeMethods.dijkstraFramed hV hT hA adj).abs s =
      (IndexedMinPQ.empty n, Dictionary.empty n, adj)) :
    let M := nativeMethods.dijkstraFramed hV hT hA adj
    let p := boundedSearchWord (nativeMethods.extractMin e) (nativeMethods.insert e)
      (nativeMethods.decreaseKey e) T A n src
    let s' := (Memory.spec w).clientState s p
    let pot (s : Memory.State) := FibonacciHeap.potential n ((FibonacciHeap.layout n e.base).abs s)
    ∃ dist : Dictionary.State n,
      nativeMethods.searchSafe w (e, ⟨T, n, A.offsets, A.edges, src⟩) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      M.inv s' ∧ M.abs s' = (IndexedMinPQ.empty n, dist, adj) ∧
      dist src = some 0 ∧
      (∀ v d, dist v = some d → Passes adj β [(src, 0)] v d) ∧
      (∀ u v d c, dist u = some d → d < β u → (v, c) ∈ adj u → ∃ d' ≤ d + c, dist v = some d') ∧
      s'.frontier = s.frontier ∧ (∀ b < s.frontier, b ∉ M.footprint s → s'.mem b = s.mem b) ∧
      memoryCost p s + pot s' ≤ 142 * (∑ v, (adj v).length + n * (Nat.log 2 n + 1)) + pot s := by
  intro M p s' pot
  have hlK : ∀ e ∈ [(src, 0)], e.2 ≤ K := by simp
  have hp : p = link M.methods (boundedDijkstra [(src, 0)]) :=
    boundedSearchWord_eq (nativeMethods.framed hV).methods _ _ _ (nativeMethods.insert_eq hV)
      (nativeMethods.decreaseKey_eq hV) (nativeMethods.extractMin_eq hV) T A src
  obtain ⟨dist, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    boundedDijkstra_run hV.fits_n hV.fits_K hT hA hβ hlK hK hKV hs habs
  obtain ⟨-, hv, -⟩ := boundedDijkstra_spec (V := V) hβ hlK hK hKV (rate n)
  have hdup : ([(src, 0)] : List (Fin n × ℕ)).length -
      (([(src, 0)] : List (Fin n × ℕ)).map (·.1)).toFinset.card = 0 := by simp
  rw [hdup, Nat.zero_add] at h₇
  dsimp only [s']
  rw [memoryCost_eq_totalCost w, hp]
  refine ⟨dist, ⟨n, K, V, hV, hT, hA, adj, src, rfl, rfl, hs, ?_, fun u v c hc =>
    hfit.of_le (by have := hK u v c hc; omega), habs ▸ hv⟩, h₁, h₂, h₃, ?_, h₅, h₆, h₇⟩
  · intro v k hk
    have : M.abs s = _ := habs
    cases (congrFun (congrArg Prod.fst this) v).symm.trans hk
  · obtain ⟨d, hd₀, hd⟩ := h₄ src 0 (by simp)
    rw [hd, Nat.le_zero.mp hd₀]

end Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci
