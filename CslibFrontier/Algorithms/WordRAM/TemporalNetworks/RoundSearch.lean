/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Fibonacci.EdgeList
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SearchEdges
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# The searches of the upper-case checker

A round of the checker for a link runs two searches. Each writes its edges, builds their graph and
runs the bounded search, and leaves the distances in a table. The heap is empty before and after.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.closeSearchProg_spec`: the table holds the lengths of
  `STNU.close`, in time `O(R + m + n log n)` for `n` time-points, `m` links and `R` ordinary edges,
  amortized against the potential of the heap.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.repairSearchProg_spec`: the same for the distances in
  `STNU.repair`.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.emptyHeap_mark`: marking a time-point leaves the heap
  empty.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.keep_of_search`: what a search leaves unchanged.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.Algorithms.ShortestPaths (boundedSearch)
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-- The distance that the table `T` gives `p`, back on the original lengths. -/
@[expose] def tableDist (T : Block) (h : Fin n → ℤ) (C : ℤ) (s : Memory.State) (p : Fin n) :
    WithTop ℤ :=
  (Dictionary.Memory.decode (s.mem (T.base + p))).elim ⊤ fun d => ((d + C - h p : ℤ) : WithTop ℤ)

/-- The working memory of a search. -/
structure SearchMemory where
  /-- The heap. -/
  heap : HeapLayout
  /-- The distance table. -/
  table : Block

/-- The words of `SearchMemory`. -/
word_enc_structure searchMemoryWords : SearchMemory where
  heap : nativeMethods.handleWords,
  table : blockWords

/-- **The search on stored edges finds the distances of `boundedSearch`.** -/
private theorem edgeListSearchProg_searchEdges {K V w base : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) K e) {T : Block} (hT : Dictionary.Memory.Valid T w (n + 1) V)
    {A : List (Fin n × Fin n × ℤ)} {h Δ : Fin n → ℤ} {S : List (Fin n × ℤ)} {C : ℤ}
    {arc : Fin n → Fin n → WithTop ℤ} {d₀ : Vector (WithTop ℤ) n}
    (hL : ∀ q, Lists (STNU.Tables.arcsOut A q) fun p => arc p q) (hS : Lists S fun p => d₀[p])
    (hh : ∀ p q, (h q : WithTop ℤ) ≤ h p + arc p q) (hC : ∀ e ∈ S, C ≤ h e.1 + e.2)
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hKV : K < V) (hK2 : Fits w (2 * K + 2)) :
    let es := STNU.Tables.searchEdges A h Δ S C
    HoldsRecords 3 base (es.map edgeRecord) s.mem → base + 3 * es.length ≤ s.frontier →
    Fits w (s.frontier + (2 * (n + 1) + 5 * es.length + 1)) →
    (∀ u v c, (u, v, c) ∈ es → 2 * c ≤ K + 1) → EmptyHeap hV s → T.Allocated s →
    Disjoint (FibonacciHeap.footprint (n + 1) e.base) T.footprint →
    let x := (e, ⟨T, n + 1, es.length, base, n⟩)
    let p := edgeListSearchProg x
    let s' := (Memory.spec w).clientState s p
    edgeListSearchSafe w x s ∧ (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      EmptyHeap hV s' ∧
      (∀ p, (boundedSearch arc h Δ n (List.finRange n) d₀)[p] = tableDist T h C s' p ∧
        s'.mem (T.base + p) ≤ K + 1) ∧
      s'.frontier = s.frontier + (2 * (n + 1) + 5 * es.length + 1) ∧
      (∀ b < s.frontier, b ∉ FibonacciHeap.footprint (n + 1) e.base → b ∉ T.footprint →
        s'.mem b = s.mem b) ∧
      memoryCost p s + heapPotential (n + 1) e s' ≤
        161 * (es.length + (n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro es hes hbase hfit hsmall hheap hTs hdisj x p s'
  have hg : edgeAdjacency es = reducedGraph (STNU.Tables.arcsOut A) h Δ S C :=
    STNU.Tables.edgeAdjacency_searchEdges A h Δ S C
  have hmem {u v c} (hc : (v, c) ∈ edgeAdjacency es u) : (u, v, c) ∈ es := by
    simp only [edgeAdjacency, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨⟨_, _⟩, ⟨hc, rfl⟩, rfl⟩ := hc
    exact hc
  have hβ (u : Fin (n + 1)) : (edgeAdjacency es u).head? = some (u, reducedBound h Δ C u) := by
    rw [hg]
    exact head?_reducedGraph u
  have hK (u v c) (hc : (v, c) ∈ edgeAdjacency es u) : reducedBound h Δ C u + c ≤ K + 1 := by
    have := hsmall _ _ _ (hmem hc)
    have := hsmall _ _ _ (hmem (List.mem_of_mem_head? (hβ u)))
    omega
  obtain ⟨dist, hsafe, hv, hheap', hd, h₁, h₂, h₃, hfr, hmod, hcost⟩ :=
    edgeListSearchProg_spec hV hT (Fin.last n) hwf hes hbase hfit hβ hK hKV hK2 hheap hTs hdisj
  refine ⟨hsafe, hv, hheap', fun p => ⟨?_, ?_⟩, hfr, hmod, hcost⟩
  · rw [boundedSearch_eq_of_passes hL hS hh hC ⟨0, h₁⟩ (hg ▸ h₂) (hg ▸ h₃), ← hd]
    rfl
  · have hp : Dictionary.Memory.decode (s'.mem (T.base + p)) = dist p.castSucc := hd p.castSucc
    cases hx : s'.mem (T.base + p) with
    | zero => exact Nat.zero_le _
    | succ x =>
      rw [hx] at hp
      refine Nat.succ_le_succ ?_
      cases h₂ _ _ hp.symm with
      | seed hm => simp_all
      | edge _ hlt hm =>
        have := hK _ _ _ (List.mem_of_mem_tail hm)
        omega

private theorem le_of_mem_searchEdges {A : List (Fin n × Fin n × ℤ)} {h Δ : Fin n → ℤ}
    {S : List (Fin n × ℤ)} {C : ℤ} {X : ℕ} (hX : 1 ≤ X) (hΔ : ∀ q, h q + Δ q - C ≤ X)
    (hS : ∀ p w, (p, w) ∈ S → h p + w - C ≤ X)
    (hA : ∀ q p w, (q, p, w) ∈ A → h p + w - h q ≤ X) {u v : Fin (n + 1)} {c : ℕ}
    (hc : (u, v, c) ∈ STNU.Tables.searchEdges A h Δ S C) : c ≤ X := by
  simp only [STNU.Tables.searchEdges, List.mem_append, List.mem_cons, List.mem_map,
    Prod.mk.injEq, Prod.exists] at hc
  rcases hc with (⟨q, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨p, w, hm, -, -, rfl⟩) |
    ⟨q, p, w, hm, -, -, rfl⟩
  · exact Int.toNat_le.mpr (hΔ q)
  · exact hX
  · exact Int.toNat_le.mpr (hS p w hm)
  · exact Int.toNat_le.mpr (hA q p w hm)

/-- **Marking a time-point.** Writing the mark of `a` changes no other cell, and the heap, which
lies below the marks, stays empty with the same potential. -/
theorem emptyHeap_mark {w K single v : ℕ} {e : HeapLayout} {hV : ValidHeap w (n + 1) K e}
    {s t : Memory.State} (h : EmptyHeap hV s) (a : Fin n)
    (ht : t = ⟨Function.update s.mem (single + a) v, s.frontier⟩)
    (he : e.base + (9 * (n + 1) + 5) ≤ single) (hfit : Fits w s.frontier) :
    (∀ {x}, x ≠ single + a → t.mem x = s.mem x) ∧
      (∀ q : Fin n, t.mem (single + q) = if q = a then v else s.mem (single + q)) ∧
      EmptyHeap hV t ∧ heapPotential (n + 1) e t = heapPotential (n + 1) e s := by
  subst ht
  have hne {x : ℕ} (hx : x ≠ single + a) :
      Function.update s.mem (single + a) v x = s.mem x := Function.update_of_ne hx _ _
  refine ⟨hne, fun q => ?_, h.congr (fun x hx => hne (by
    simp only [FibonacciHeap.footprint, Finset.mem_Ico] at hx; omega)) le_rfl hfit⟩
  split_ifs with hq
  · simp [hq]
  · have : (q : ℕ) ≠ a := Fin.val_ne_of_ne hq
    exact hne (by omega)

/-- **The frame of a search.** The heap and the table lie below `lo`, so a search changes nothing
between `lo` and its own output. -/
theorem keep_of_search {w V lo out : ℕ} {e : HeapLayout} {D : Block}
    {s t : Memory.State} (hD : Dictionary.Memory.Valid D w (n + 1) V)
    (he : e.base + (9 * (n + 1) + 5) ≤ lo)
    (hDlo : D.base + (n + 1) ≤ lo) (hout : out ≤ s.frontier)
    (hmod : Memory.Modifies
      {b | b < out → b ∈ FibonacciHeap.footprint (n + 1) e.base ∨ b ∈ D.footprint} s t) :
    (∀ {x}, x ∈ FibonacciHeap.footprint (n + 1) e.base ∨ x ∈ D.footprint → x < lo) ∧
      ∀ {x}, lo ≤ x → x < out → t.mem x = s.mem x := by
  have hscratch {x : ℕ} (hx : x ∈ FibonacciHeap.footprint (n + 1) e.base ∨ x ∈ D.footprint) :
      x < lo := by
    rw [Block.mem_footprint, Block.Owns, hD.length_eq, FibonacciHeap.footprint,
      Finset.mem_Ico] at hx
    omega
  exact ⟨hscratch, fun hx hx' =>
    hmod.2 _ (by omega) fun h => absurd (hscratch (h hx')) (by omega)⟩

/-- A program that writes the edges of a search at `out`, followed by the search. -/
private theorem search_after {w B c₁ cap out : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * B + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * B + 2)) {A : List (Fin n × Fin n × ℤ)}
    {h Δ : Fin n → ℤ} {S : List (Fin n × ℤ)} {C : ℤ} {arc : Fin n → Fin n → WithTop ℤ}
    {d₀ : Vector (WithTop ℤ) n} {s : Memory.State} {p₁ : Memory.Prog ℕ}
    (hb : let all := (STNU.Tables.searchEdges A h Δ S C).map edgeRecord
      Memory.FramedTriple w s p₁ c₁ (Set.Ico out (out + 3 * cap)) fun a s' =>
        a = all.length ∧ all.length ≤ cap ∧ s'.frontier = s.frontier ∧
          Memory.WellFormed w s' ∧ HoldsRecords 3 out all s'.mem)
    (hL : ∀ q, Lists (STNU.Tables.arcsOut A q) fun p => arc p q) (hS : Lists S fun p => d₀[p])
    (hh : ∀ p q, (h q : WithTop ℤ) ≤ h p + arc p q) (hC : ∀ e ∈ S, C ≤ h e.1 + e.2)
    (hsmall : ∀ u v c, (u, v, c) ∈ STNU.Tables.searchEdges A h Δ S C → c ≤ 3 * B + 1)
    (he_out : e.base + (9 * (n + 1) + 5) ≤ out) (hD_out : D.base + (n + 1) ≤ out)
    (hdisj : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint)
    (hout : out + 3 * cap ≤ s.frontier) (hfit : Fits w (s.frontier + (2 * n + 5 * cap + 3)))
    (hBw : Fits w (12 * B + 8)) (hheap : EmptyHeap hV s) :
    let f (c : ℕ) := edgeListSearchProg (e, ⟨D, n + 1, c, out, n⟩)
    ∃ c, edgeListSearchSafe w (e, ⟨D, n + 1, (Memory.spec 0).clientResult s p₁, out, n⟩)
        ((Memory.spec 0).clientState s p₁) ∧
      Memory.FramedTriple w s (p₁ >>= f) c
        {b | b < out → b ∈ FibonacciHeap.footprint (n + 1) e.base ∨ b ∈ D.footprint} fun _ s' =>
          EmptyHeap hV s' ∧
          (∀ p, (boundedSearch arc h Δ n (List.finRange n) d₀)[p] = tableDist D h C s' p ∧
            s'.mem (D.base + p) ≤ 6 * B + 2) ∧
          s'.frontier ≤ s.frontier + (2 * n + 5 * cap + 3) ∧
          c + heapPotential (n + 1) e s' ≤
            c₁ + 161 * (cap + (n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro f
  obtain ⟨c, s₁, hr₁, hs₁, hft₁, hmod₁, hc, hle, hfr₁, hwf₁, hh₁⟩ := hb.exists_eq
  rw [List.length_map] at hc hle
  subst hc
  have hsame {a : ℕ} (ha : a < out) : s₁.mem a = s.mem a :=
    hmod₁.2 a (by omega) fun h => absurd h.1 (by omega)
  obtain ⟨hheap₁, hpot₁⟩ := hheap.congr (t := s₁) (fun a ha => hsame (by
    simp only [FibonacciHeap.footprint, Finset.mem_Ico] at ha
    omega)) hfr₁.ge (hfit.of_le (by omega))
  obtain ⟨hsafe₂, hv₂, hheap₂, hd, hfr₂, hmod₂, hcost₂⟩ := edgeListSearchProg_searchEdges
    hV hD hL hS hh hC hwf₁ (by omega) (hBw.of_le (by omega)) hh₁ (by omega)
    (hfit.of_le (by omega)) (fun u v c hc => by have := hsmall u v c hc; omega) hheap₁
    (show D.base + D.length ≤ _ by rw [hD.length_eq]; omega) hdisj
  obtain ⟨hv₁, hc₁, -⟩ := framedTriple_iff_realization.mp hft₁
  have hs' : (Memory.spec 0).clientState s (p₁ >>= f) = (Memory.spec w).clientState s₁
      (f (STNU.Tables.searchEdges A h Δ S C).length) := by
    rw [StateTransitionSpec.clientState_bind, hr₁, hs₁, clientState_width w]
  refine ⟨memoryCost (p₁ >>= f) s, by rw [hr₁, hs₁]; exact hsafe₂,
    framedTriple_iff_realization.mpr
      ⟨validHistory_bind_step hv₁ (by rw [hr₁, hs₁]; exact hv₂), le_rfl, ?_⟩⟩
  rw [hs', memoryCost_bind', hr₁, hs₁, ← hpot₁]
  dsimp only [f]
  refine ⟨⟨by omega, fun b hb hb' => ?_⟩, hheap₂, hd, by omega, by omega⟩
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_or] at hb'
  exact (hmod₂ b (by omega) hb'.2.1 hb'.2.2).trans (hsame hb'.1)

/-! ### The search for the edges into the end of a link -/

/-- Write the edges of the search for the edges into `t`, and search. The distances are in the
table. -/
def closeSearchProg : SearchMemory × ClosingArgs → Memory.Prog Unit
  | (⟨e, D⟩, x) => do
    let c ← closingEdgesProg x
    edgeListSearchProg (e, ⟨D, x.n + 1, c, x.out, x.n⟩)

/-- What the machine code of `closeSearchProg` needs. -/
def closeSearchSafe (w : ℕ) : SearchMemory × ClosingArgs → Memory.State → Prop
  | (⟨e, D⟩, x), s =>
    let p := closingEdgesProg x
    closingEdgesSafe w x s ∧
      edgeListSearchSafe w (e, ⟨D, x.n + 1, (Memory.spec 0).clientResult s p, x.out, x.n⟩)
        ((Memory.spec 0).clientState s p)

/-- Uniform `Realizes .exact` certificate for `closeSearchProg`. -/
theorem realizes_closeSearchProg :
    Realizes .exact closeSearchProg
      (appendWords searchMemoryWords WordEncoding.encode)
      (WordEncoding.encode (α := Unit)) closeSearchSafe (fun _ _ => 0) := by
  unfold closeSearchProg
  realize [realizes_closingEdgesProg, realizes_edgeListSearchProg]
  all_goals
    obtain ⟨⟨e, D⟩, x⟩ := d
    obtain ⟨h₁, h₂⟩ := h
    first | exact h₁ | exact h₂ | exact h₂.fits

/-- The sizes in a round: the potentials and all lengths are at most `B`. -/
structure Bounded (B : ℕ) (T : STNU.Tables n m) (N : STNU (Fin n) (Fin m) ℤ) (pot : Fin n → ℤ) :
    Prop where
  pot (p : Fin n) : (pot p).natAbs ≤ B
  records {p q : Fin n} {c : ℤ} :
    (p, q, (c : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords → c.natAbs ≤ B

private theorem Bounded.fits {B w : ℕ} {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ}
    {pot : Fin n → ℤ} (h : Bounded B T N pot) (hw : Fits w (12 * B + 8)) (p q : Fin n)
    (c : WithTop ℤ) (hc : (p, q, c) ∈ T.records N ++ N.lowerRecords) :
    Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4) := by
  have hp := Signed.encode_le_two_mul_add_one (h.pot p)
  have hq := Signed.encode_le_two_mul_add_one (h.pot q)
  cases c with
  | top => exact hw.of_le (by rw [Signed.encodeDist_top]; omega)
  | coe c =>
    have : Signed.encodeDist (c : WithTop ℤ) ≤ 2 * B + 1 :=
      Signed.encode_le_two_mul_add_one (h.records hc)
    exact hw.of_le (by omega)

/-- **The first search of a round.** The table holds the lengths of `STNU.close`. -/
theorem closeSearchProg_spec {w B recs lowers potBase single ends out : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * B + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * B + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {k : Fin m} {s : Memory.State}
    (htgt : Function.Injective N.tgt) (hT : T.Represents N r.edge)
    (hh : N.IsLowerPotential r.edge (r.pot[·])) (hB : Bounded B T N (r.pot[·]))
    (hΔ : (N.upper k - N.lower k).natAbs ≤ B) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode r.pot[p])
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = N.tgt k then 1 else 0)
    (hends : ∀ q : Fin n, s.mem (ends + q) = 0 ↔ ∀ j, N.tgt j ≠ q)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potBase + n ≤ out) (hsingle_out : single + n ≤ out) (hends_out : ends + n ≤ out)
    (he_out : e.base + (9 * (n + 1) + 5) ≤ out) (hD_out : D.base + (n + 1) ≤ out)
    (hdisj : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint)
    (hout : out + 3 * (n + 1 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (7 * n + 10 * (T.records N).length + 5 * m + 8)))
    (hBw : Fits w (12 * B + 8)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let t := N.tgt k
    let y : SearchMemory × ClosingArgs := (⟨e, D⟩,
      ⟨⟨recs, R, lowers, m⟩, potBase, single, ends, n, t,
        Signed.encode (N.upper k - N.lower k - r.pot[t]), out⟩)
    ∃ c, closeSearchSafe w y s ∧
      Memory.FramedTriple w s (closeSearchProg y) c
        {b | b < out → b ∈ FibonacciHeap.footprint (n + 1) e.base ∨ b ∈ D.footprint} fun _ s' =>
          EmptyHeap hV s' ∧
          (∀ p, (N.close r k)[p] = tableDist D (fun p : Fin n => r.pot[p]) r.pot[t] s' p ∧
            s'.mem (D.base + p) ≤ 6 * B + 2) ∧
          s'.frontier ≤ s.frontier + (7 * n + 10 * R + 5 * m + 8) ∧
          c + heapPotential (n + 1) e s' ≤
            340 * R + 170 * m + 165 * n + 164 + 161 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) +
              heapPotential (n + 1) e s := by
  intro R t y
  have hRd (p q : Fin n) (c : ℤ) (hc : (p, q, (c : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords) :
      0 ≤ r.pot[p] + c - r.pot[q] := by
    rcases List.mem_append.mp hc with hc | hc
    · have h := (hh.ordinary p q).trans (add_le_add_right (hT.le (STNU.Tables.mem_records.mp hc)) _)
      have : r.pot[q] ≤ r.pot[p] + c := by exact_mod_cast h
      omega
    · simp only [STNU.lowerRecords, List.mem_map, Prod.mk.injEq] at hc
      obtain ⟨j, -, rfl, rfl, hj⟩ := hc
      have h := hh.lower j
      rw [WithTop.coe_injective hj] at h
      omega
  have hpot' (p : Fin n) : r.pot[p].natAbs ≤ B := hB.pot p
  have hC : (N.upper k - N.lower k - r.pot[N.tgt k]).natAbs ≤ 2 * B := by
    have := hpot' (N.tgt k)
    omega
  obtain ⟨hsafe₁, hb⟩ := closingEdgesProg_spec (pot := fun p : Fin n => r.pot[p])
    (D := N.upper k - N.lower k) (k := k) hwf hrecs hlow hpot hsingle hends hrecs_out hlow_out
    hpot_out hsingle_out hends_out hout (hfit.of_le (by omega)) (hB.fits hBw) (fun p => by
      have h₁ := Signed.encode_le_two_mul_add_one (hpot' p)
      have h₂ := Signed.encode_le_two_mul_add_one hC
      exact hBw.of_le (by omega)) hRd
  obtain ⟨c, hsafe₂, hrun⟩ := search_after (B := B)
    (d₀ := .ofFn fun p => r.edge p (N.tgt k)) hV hD hb
    (fun q => STNU.Tables.lists_closingArcs htgt hT k q)
    (by simpa using STNU.Tables.lists_edgesInto hT (N.tgt k)) (hh.le_closingArc k)
    (fun e he => by
      have := hRd e.1 (N.tgt k) e.2 (List.mem_append_left _ (STNU.Tables.mem_edgesInto.mp he))
      omega)
    (fun u v c hc => le_of_mem_searchEdges (by omega)
      (fun q => by have := hpot' q; have := hpot' (N.tgt k); omega)
      (fun p w h => by
        have := hB.records (List.mem_append_left _ (STNU.Tables.mem_edgesInto.mp h))
        have := hpot' p
        have := hpot' (N.tgt k)
        omega)
      (fun q p w h => by
        have := hB.records (STNU.Tables.mem_records_of_mem_closingArcs h)
        have := hpot' p
        have := hpot' q
        omega) hc) he_out hD_out hdisj hout (hfit.of_le (by omega)) hBw hheap
  exact ⟨c, ⟨hsafe₁, hsafe₂⟩, hrun.mono le_rfl fun _ s' ⟨h₁, h₂, h₃, h₄⟩ =>
    ⟨h₁, h₂, by omega, by omega⟩⟩

/-! ### The search that repairs the potential -/

/-- Write the edges of the search that repairs the potential from `a`, and search. The distances
are in the table. -/
def repairSearchProg : SearchMemory × RepairEdgesArgs → Memory.Prog Unit
  | (⟨e, D⟩, x) => do
    let c ← repairEdgesProg x
    edgeListSearchProg (e, ⟨D, x.n + 1, c, x.out, x.n⟩)

/-- What the machine code of `repairSearchProg` needs. -/
def repairSearchSafe (w : ℕ) : SearchMemory × RepairEdgesArgs → Memory.State → Prop
  | (⟨e, D⟩, x), s =>
    let p := repairEdgesProg x
    repairEdgesSafe w x s ∧
      edgeListSearchSafe w (e, ⟨D, x.n + 1, (Memory.spec 0).clientResult s p, x.out, x.n⟩)
        ((Memory.spec 0).clientState s p)

/-- Uniform `Realizes .exact` certificate for `repairSearchProg`. -/
theorem realizes_repairSearchProg :
    Realizes .exact repairSearchProg
      (appendWords searchMemoryWords WordEncoding.encode)
      (WordEncoding.encode (α := Unit)) repairSearchSafe (fun _ _ => 0) := by
  unfold repairSearchProg
  realize [realizes_repairEdgesProg, realizes_edgeListSearchProg]
  all_goals
    obtain ⟨⟨e, D⟩, x⟩ := d
    obtain ⟨h₁, h₂⟩ := h
    first | exact h₁ | exact h₂ | exact h₂.fits

/-- **The second search of a round.** The table holds the distances in `STNU.repair`, for the least
new distance `C + pot a` of the activation `a` of `k`. -/
theorem repairSearchProg_spec {w B recs lowers potBase single out : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * B + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * B + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {O : Fin n → Fin n → WithTop ℤ} {pot : Fin n → ℤ} {k : Fin m}
    {C : ℤ} {s : Memory.State} (hT : T.Represents N O)
    (hh : ∀ p q, q ≠ N.act k → (pot q : WithTop ℤ) ≤ pot p + min (O p q) (N.lowerArc p q))
    (hB : Bounded B T N pot) (hC : C.natAbs ≤ 2 * B) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p))
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = N.act k then 1 else 0)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potBase + n ≤ out) (hsingle_out : single + n ≤ out)
    (he_out : e.base + (9 * (n + 1) + 5) ≤ out) (hD_out : D.base + (n + 1) ≤ out)
    (hdisj : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint)
    (hout : out + 3 * (n + 2 + (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (7 * n + 5 * (T.records N).length + 5 * m + 13)))
    (hBw : Fits w (12 * B + 8)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let a := N.act k
    let y : SearchMemory × RepairEdgesArgs := (⟨e, D⟩,
      ⟨⟨recs, R, lowers, m⟩, potBase, single, n, a, Signed.encode (-C), out⟩)
    ∃ c, repairSearchSafe w y s ∧
      Memory.FramedTriple w s (repairSearchProg y) c
        {b | b < out → b ∈ FibonacciHeap.footprint (n + 1) e.base ∨ b ∈ D.footprint} fun _ s' =>
          EmptyHeap hV s' ∧
          (∀ p, (boundedSearch (fun v u => if v = a then ⊤ else min (O u v) (N.lowerArc u v))
            (fun v => -pot v) pot n (List.finRange n)
            (.ofFn fun v => if v = a then ((C + pot a : ℤ) : WithTop ℤ) else ⊤))[p] =
              tableDist D (fun v => -pot v) C s' p ∧ s'.mem (D.base + p) ≤ 6 * B + 2) ∧
          s'.frontier ≤ s.frontier + (7 * n + 5 * R + 5 * m + 13) ∧
          c + heapPotential (n + 1) e s' ≤
            170 * R + 170 * m + 165 * n + 328 + 161 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) +
              heapPotential (n + 1) e s := by
  intro R a y
  have hRd (p q : Fin n) (c : ℤ) (hc : (p, q, (c : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords)
      (hq : q ≠ N.act k) : 0 ≤ pot p + c - pot q := by
    have hc : min (O p q) (N.lowerArc p q) ≤ c := by
      rcases List.mem_append.mp hc with hc | hc
      · exact (min_le_left _ _).trans (hT.le (STNU.Tables.mem_records.mp hc))
      · simp only [STNU.lowerRecords, List.mem_map, Prod.mk.injEq] at hc
        obtain ⟨j, -, rfl, rfl, hj⟩ := hc
        exact (min_le_right _ _).trans (hj ▸ N.linkArc_le (fun j => (N.lower j : WithTop ℤ)) j)
    have : pot q ≤ pot p + c := by
      exact_mod_cast (hh p q hq).trans (add_le_add_right hc _)
    omega
  obtain ⟨hsafe₁, hb⟩ := repairEdgesProg_spec (a := N.act k) (C := C) hwf hrecs hlow hpot hsingle
    hrecs_out hlow_out hpot_out hsingle_out hout (hfit.of_le (by omega)) (hB.fits hBw) (fun p => by
      have h₁ := Signed.encode_le_two_mul_add_one (hB.pot p)
      have h₂ := Signed.encode_le_two_mul_add_one (show (-C).natAbs ≤ 2 * B by omega)
      exact hBw.of_le (by omega)) hRd
  obtain ⟨c, hsafe₂, hrun⟩ := search_after (B := B)
    (arc := fun v u => if v = N.act k then ⊤ else min (O u v) (N.lowerArc u v))
    (d₀ := .ofFn fun v => if v = N.act k then ((C + pot (N.act k) : ℤ) : WithTop ℤ) else ⊤) hV hD hb
    (fun u => STNU.Tables.lists_repairArcs hT (N.act k) u)
    ⟨fun {p w} h => by
        obtain ⟨rfl, rfl⟩ := by simpa using h
        simp,
      fun {p w} h => by
        simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at h
        split_ifs at h with hp
        · simp [hp, ← WithTop.coe_injective h]
        · exact absurd h WithTop.top_ne_coe⟩
    (STNU.neg_le_neg_add_repairArc hh)
    (fun e he => by
      obtain rfl := List.mem_singleton.mp he
      dsimp only
      omega)
    (fun u v c hc => le_of_mem_searchEdges (by omega) (fun q => by omega)
      (fun p w h => by
        obtain ⟨rfl, rfl⟩ := by simpa using h
        omega)
      (fun q p w h => by
        have := hB.records (STNU.Tables.mem_records_of_mem_repairArcs h).1
        have := hB.pot p
        have := hB.pot q
        omega) hc) he_out hD_out hdisj hout (hfit.of_le (by omega)) hBw hheap
  exact ⟨c, ⟨hsafe₁, hsafe₂⟩, hrun.mono le_rfl fun _ s' ⟨h₁, h₂, h₃, h₄⟩ =>
    ⟨h₁, h₂, by omega, by omega⟩⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
