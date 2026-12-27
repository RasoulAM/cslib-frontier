/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.RoundSearch
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.StoreRows
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Shortening the edges in a round

`reduceProg` is `STNU.reduce` in memory. It marks the end of the link, runs the first search of the
round, removes the mark, and stores the distances in the two rows of the link.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.reduceProg_spec`: the records become those of the
  shortened edges.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_reduceProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-- The order of the arrays in memory: the heap and the distance table, the `R` records of the
ordinary edges, those of the lower-case edges, the potential, the mark of one time-point, the marks
of the ends of links, and the free part. -/
structure RoundLayout (n m R : ℕ) (e : HeapLayout) (D : Block)
    (recs lowers pot single ends out : ℕ) : Prop where
  heap : e.base + (9 * (n + 1) + 5) ≤ recs
  table : D.base + (n + 1) ≤ recs
  disjoint : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint
  recs : recs + 3 * R ≤ lowers
  lowers : lowers + 3 * m ≤ pot
  pot : pot + n ≤ single
  single : single + n ≤ ends
  ends : ends + n ≤ out

/-- What the memory holds about a link. -/
structure LinkData where
  /-- The end of the link. -/
  tgt : ℕ
  /-- Its activation. -/
  act : ℕ
  /-- The address of the row of edges into the end. -/
  into : ℕ
  /-- The address of the row of edges into the activation. -/
  start : ℕ
  /-- The code of the longest duration. -/
  upper : ℕ
  /-- The code of minus the shortest duration. -/
  negLower : ℕ
  /-- The code of the difference of the longest and the shortest duration. -/
  gap : ℕ

/-- The seven words of `LinkData`. -/
word_enc_structure linkDataWords : LinkData where
  tgt : wordWords,
  act : wordWords,
  into : wordWords,
  start : wordWords,
  upper : wordWords,
  negLower : wordWords,
  gap : wordWords

instance : WordEncoding LinkData := ⟨7, linkDataWords⟩

/-- The data of the link `k`, for records at `recs` with `M` of them before the rows. -/
@[expose] def linkData (N : STNU (Fin n) (Fin m) ℤ) (recs M : ℕ) (k : Fin m) : LinkData where
  tgt := N.tgt k
  act := N.act k
  into := recs + 3 * (M + k * n)
  start := recs + 3 * (M + m * n + k * n)
  upper := Signed.encode (N.upper k)
  negLower := Signed.encode (-N.lower k)
  gap := Signed.encode (N.upper k - N.lower k)

/-- What a round for a link reads and writes. -/
structure ReduceArgs where
  /-- The heap and the distance table. -/
  memory : SearchMemory
  /-- The edges of the network. -/
  edges : EdgeArrays
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks of one time-point. -/
  single : ℕ
  /-- The address of the marks of the ends of links. -/
  ends : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The first free address. -/
  out : ℕ
  /-- The link. -/
  link : LinkData

/-- The words of `ReduceArgs`. -/
word_enc_structure reduceArgsWords : ReduceArgs where
  memory : searchMemoryWords,
  edges : edgeArraysWords,
  pot : wordWords,
  single : wordWords,
  ends : wordWords,
  n : wordWords,
  out : wordWords,
  link : linkDataWords

/-- Shorten the edges into the end and the activation of a link. -/
def reduceProg : ReduceArgs → Memory.Prog Unit
  | ⟨mem, edges, pot, single, ends, n, out, l⟩ => do
    Memory.write (single + l.tgt) 1
    let h ← Memory.read (pot + l.tgt)
    let b ← signedSubProg (l.gap, h)
    closeSearchProg (mem, ⟨edges, pot, single, ends, n, l.tgt, b, out⟩)
    Memory.write (single + l.tgt) 0
    storeRowsProg (⟨mem.table.base, pot, l.into, l.start, h, l.upper, l.negLower⟩, n)

/-- What the machine code of `reduceProg` needs. -/
def reduceSafe (w : ℕ) : ReduceArgs → Memory.State → Prop
  | ⟨mem, edges, pot, single, ends, n, out, l⟩, s =>
    let s₀ : Memory.State := ⟨Function.update s.mem (single + l.tgt) 1, s.frontier⟩
    let h := s₀.mem (pot + l.tgt)
    let y : SearchMemory × ClosingArgs := (mem, ⟨edges, pot, single, ends, n, l.tgt,
      (Memory.spec 0).clientResult s₀ (signedSubProg (l.gap, h)), out⟩)
    let s₁ := (Memory.spec 0).clientState s₀ (closeSearchProg y)
    Fits w 2 ∧ Fits w (single + l.tgt) ∧ Fits w (pot + l.tgt) ∧ Fits w (h + 1) ∧
      Fits w (l.gap + h + 1) ∧ closeSearchSafe w y s₀ ∧
      storeRowsSafe w (⟨mem.table.base, pot, l.into, l.start, h, l.upper, l.negLower⟩, n)
        ⟨Function.update s₁.mem (single + l.tgt) 0, s₁.frontier⟩

/-- Uniform `Realizes .exact` certificate for `reduceProg`. -/
theorem realizes_reduceProg :
    Realizes .exact reduceProg reduceArgsWords (WordEncoding.encode (α := Unit)) reduceSafe
      (fun _ _ => 0) := by
  unfold reduceProg
  realize [signedSubProg_realizes, realizes_closeSearchProg, realizes_storeRowsProg]
  all_goals
    obtain ⟨mem, edges, pot, single, ends, n, out, l⟩ := d
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    try simp only [clientState_signedSubProg]
    first
    | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact h₇
    | exact h₁.of_le (by omega) | exact h₅.of_le (by dsimp only; omega)

/-- The conditions of `reduceProg`, in terms of the numbers that it computes. -/
private theorem reduceSafe_of {w pot single ends n out : ℕ} {mem : SearchMemory}
    {edges : EdgeArrays} {l : LinkData} {g h : ℤ} {s s₁ : Memory.State}
    (hg : l.gap = Signed.encode g)
    (hh : Function.update s.mem (single + l.tgt) 1 (pot + l.tgt) = Signed.encode h)
    (h2 : Fits w 2) (hsingle : Fits w (single + l.tgt)) (hpot : Fits w (pot + l.tgt))
    (hfit : Fits w (Signed.encode g + Signed.encode h + 1)) :
    let s₀ : Memory.State := ⟨Function.update s.mem (single + l.tgt) 1, s.frontier⟩
    let y : SearchMemory × ClosingArgs :=
      (mem, ⟨edges, pot, single, ends, n, l.tgt, Signed.encode (g - h), out⟩)
    (Memory.spec 0).clientState s₀ (closeSearchProg y) = s₁ → closeSearchSafe w y s₀ →
    storeRowsSafe w
      (⟨mem.table.base, pot, l.into, l.start, Signed.encode h, l.upper, l.negLower⟩, n)
      ⟨Function.update s₁.mem (single + l.tgt) 0, s₁.frontier⟩ →
    reduceSafe w ⟨mem, edges, pot, single, ends, n, out, l⟩ s := by
  intro s₀ y hs₁ hclose hstore
  subst hs₁
  simp only [reduceSafe, hh, hg, clientResult_signedSubProg]
  exact ⟨h2, hsingle, hpot, hfit.of_le (by omega), hfit, hclose, hstore⟩

/-- **Shortening the edges.** The records become those of the edges after the round. The marks
are clear before and after. The heap is empty before and after, and its potential pays for the
search. -/
theorem reduceProg_spec {w B recs lowers potB single ends out : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {k : Fin m} {s : Memory.State}
    (hlay : RoundLayout n m (T.records N).length e D recs lowers potB single ends out)
    (htgt : Function.Injective N.tgt) (hT : T.Represents N r.edge)
    (hh : N.IsLowerPotential r.edge (r.pot[·])) (hB : Bounded B T N (r.pot[·]))
    (hU : (N.upper k).natAbs ≤ B) (hL : (N.lower k).natAbs ≤ B) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode r.pot[p])
    (hsingle : ∀ q : Fin n, s.mem (single + q) = 0)
    (hends : ∀ q : Fin n, s.mem (ends + q) = 0 ↔ ∀ j, N.tgt j ≠ q)
    (hout : out + 3 * (n + 1 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (7 * n + 10 * (T.records N).length + 5 * m + 8)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let y : ReduceArgs := ⟨⟨e, D⟩, ⟨recs, R, lowers, m⟩, potB, single, ends, n, out,
      linkData N recs T.req.length k⟩
    ∃ c, reduceSafe w y s ∧
      Memory.FramedTriple w s (reduceProg y) c
        {x | x < lowers ∨ out ≤ x ∨ single ≤ x ∧ x < single + n} fun _ s' =>
          HoldsRecords 3 recs
            (((T.shorten N k ((N.close r k)[·])).records N).map recordWords) s'.mem ∧
          (∀ q : Fin n, s'.mem (single + q) = 0) ∧ EmptyHeap hV s' ∧
          s'.frontier ≤ s.frontier + (7 * n + 10 * R + 5 * m + 8) ∧
          c + heapPotential (n + 1) e s' ≤ 340 * R + 170 * m + 170 * n + 167 +
            161 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R y
  set t := N.tgt k
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ := hlay
  have ht := t.isLt
  have hB' : Bounded (2 * B) T N (r.pot[·]) :=
    ⟨fun p => (hB.pot p).trans (by omega), fun hc => (hB.records hc).trans (by omega)⟩
  have hpt : (r.pot[t]).natAbs ≤ B := hB.pot t
  have ch := Signed.encode_le_two_mul_add_one hpt
  have cg := Signed.encode_le_two_mul_add_one
    (show (N.upper k - N.lower k).natAbs ≤ 2 * B by omega)
  -- The state with the mark.
  let s₀ : Memory.State := ⟨Function.update s.mem (single + t) 1, s.frontier⟩
  obtain ⟨h₀, hsingle₀, hheap₀, hp₀⟩ := emptyHeap_mark hheap (t := s₀) t rfl
    (by omega) (hfit.of_le (by omega))
  have hh₀ : s₀.mem (potB + t) = Signed.encode r.pot[t] := (h₀ (by omega)).trans (hpot t)
  obtain ⟨cs, hsafe₁, hrun⟩ := closeSearchProg_spec (k := k) (s := s₀)
    (single := single) (ends := ends) (out := out) hV hD htgt hT hh hB' (by omega)
    (hwf.write _ (hBw.of_le (by omega)))
    (hrecs.congr fun x _ hx => h₀ (by rw [List.length_map] at hx; omega))
    (hlow.congr fun x _ hx => h₀ (by simp [STNU.lowerRecords] at hx; omega))
    (fun p => (h₀ (by omega)).trans (hpot p))
    (fun q => (hsingle₀ q).trans (by rw [hsingle]))
    (fun q => by rw [h₀ (by omega)]; exact hends q)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) l₃ hout hfit
    (hBw.of_le (by omega)) hheap₀
  obtain ⟨_, s₁, -, hs₁, hsearch, hmod, hheap₁, hd, hfr', hcost⟩ := hrun.exists_eq
  have hfr := hmod.1
  have hf₀ : s₀.frontier = s.frontier := rfl
  obtain ⟨hscratch, hkeep⟩ := keep_of_search hD l₁ l₂ (by omega) hmod
  -- The state without the mark.
  let s₂ : Memory.State := ⟨Function.update s₁.mem (single + t) 0, s₁.frontier⟩
  obtain ⟨h₂, hsingle₂, hheap₂, hp₂⟩ := emptyHeap_mark hheap₁ (t := s₂) t rfl
    (by omega) (hfit.of_le (by omega))
  have hkeep₂ {x : ℕ} (hx : recs ≤ x) (hx' : x < out) (hne : x ≠ single + t) :
      s₂.mem x = s.mem x := (h₂ hne).trans ((hkeep hx hx').trans (h₀ hne))
  have hf₂ : s₂.frontier = s₁.frontier := rfl
  have htab (p : Fin n) : s₂.mem (D.base + p) = s₁.mem (D.base + p) := h₂ (by omega)
  have htable : tableDist D (fun p : Fin n => r.pot[p]) r.pot[t] s₂ =
      ((N.close r k)[·]) := by
    funext p
    rw [(hd p).1]
    simp only [tableDist, htab, t]
  have hkn : k * n + n ≤ m * n := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n k.isLt
  obtain ⟨hsafe₂, hstore⟩ := storeRowsProg_spec (w := w) (s := s₂) (D := D) (T := T) (N := N)
    (k := k) (C := r.pot[t]) (pot := fun p : Fin n => r.pot[p])
    (hrecs.congr fun x hx hx' => by
      rw [List.length_map] at hx'
      exact hkeep₂ hx (by omega) (by omega))
    (fun p => (hkeep₂ (by omega) (by omega) (by omega)).trans (hpot p))
    (by omega) (by omega) (by omega) (.inl (by omega)) (.inr (by omega)) fun p => hBw.of_le (by
      have a₁ := (hd p).2
      have a₂ : Signed.encode r.pot[p] ≤ _ := Signed.encode_le_two_mul_add_one (hB.pot p)
      have a₃ := Signed.encode_le_two_mul_add_one hU
      have a₄ := Signed.encode_le_two_mul_add_one (show (-N.lower k).natAbs ≤ B by omega)
      rw [htab]
      omega)
  rw [htable] at hstore
  have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w s₀ _)
    (clientState_signedSubProg s₀ _)
    (clientResult_signedSubProg s₀ (N.upper k - N.lower k) r.pot[t])
    (memoryCost_signedSubProg _ s₀).le
  refine ⟨(0 + (cs + (5 * n + 1)) + 1) + 1, reduceSafe_of rfl hh₀ (hBw.of_le (by omega))
    (hfit.of_le (by dsimp only [linkData]; omega)) (hfit.of_le (by dsimp only [linkData]; omega))
    (hBw.of_le (by omega)) hs₁ hsafe₁ hsafe₂, ?_⟩
  unfold reduceProg
  dsimp only [y, linkData]
  refine .write_bind_of_mem (by omega) (hBw.of_le (by omega)) (.inr (.inr (by omega))) ?_
  change Memory.FramedTriple w s₀ _ _ _ _
  refine .read_bind (by omega) ?_
  rw [hh₀]
  refine .bind_same ((hsub.frame_mono (Set.empty_subset _)).mono le_rfl fun b u ⟨hb, hu⟩ => ?_)
  subst hb hu
  refine .bind_same ((hsearch.frame_mono fun x hx => ?_).mono le_rfl fun _ u ⟨_, hu⟩ => ?_)
  · by_cases hx' : x < out
    · exact .inl (by have := hscratch (hx hx'); omega)
    · exact .inr (.inl (by omega))
  subst hu
  refine .write_bind_of_mem (by omega) (hBw.of_le (by omega)) (.inr (.inr (by omega))) ?_
  change Memory.FramedTriple w s₂ _ _ _ _
  refine framedTriple_iff_realization.mpr ?_
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := framedTriple_iff_realization.mp hstore
  have hrest {x : ℕ} (hx : x < s₂.frontier) (hx' : x < recs ∨ recs + 3 * R ≤ x) :=
    v₃.2 x hx (by rw [Set.mem_Ico]; omega)
  refine ⟨v₁, v₂, v₃.mono fun x hx => .inl (by rw [Set.mem_Ico] at hx; omega), v₅, fun q => ?_, ?_⟩
  · rw [hrest (by omega) (by omega), hsingle₂, hkeep (by omega) (by omega), hsingle₀, hsingle]
    split_ifs <;> rfl
  · obtain ⟨hheap₃, hp₃⟩ := hheap₂.congr (fun x hx => by
      simp only [FibonacciHeap.footprint, Finset.mem_Ico] at hx
      exact hrest (by omega) (by omega)) v₃.1
      (hfit.of_le (by rw [v₄]; omega))
    exact ⟨hheap₃, by omega, by omega⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
