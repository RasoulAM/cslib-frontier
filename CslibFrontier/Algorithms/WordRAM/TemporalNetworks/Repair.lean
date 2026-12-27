/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.LeastInto
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.LowerPotential
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Repairing the potential

`repairProg` is `STNU.repair` in memory. It finds the least value that the edges into the
activation allow, runs the second search of the round from there, lowers the potential to the
distances, and tests whether the activation would have to decrease again.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.repairProg_spec`: the answer is `1` and the potential
  is the new one if `STNU.repair` finds one, and the answer is `0` if it does not.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_repairProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.WordRAM.Realization.Signed
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

/-! ### The test for a negative loop -/

private def testProg : (ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((recs, pot, a), count) => do
    let b ← leastIntoProg ((recs, pot, a), count)
    let h ← Memory.read (pot + a)
    if b = 1 then pure 1 else if SignedLtWord b h then pure 0 else pure 1

private def testSafe (w : ℕ) : (ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((recs, pot, a), count), s =>
    leastIntoSafe w ((recs, pot, a), count) s ∧ pot + a < s.frontier ∧ Fits w 2

private theorem realizes_testProg :
    Realizes .exact testProg WordEncoding.encode WordEncoding.encode testSafe (fun _ _ => 0) := by
  unfold testProg
  realize [realizes_leastIntoProg]
  all_goals
    obtain ⟨⟨recs, pot, a⟩, count⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    try dsimp only
    have hfr := hmem.frontier_fits
    first | omega | exact h₃.of_le (by omega) | exact hfr.of_le (by omega)

private theorem testProg_spec {w recs potB : ℕ} {T : STNU.Tables n m} {N : STNU (Fin n) (Fin m) ℤ}
    {O : Fin n → Fin n → WithTop ℤ} {pot : Fin n → ℤ} {s : Memory.State} (hT : T.Represents N O)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode (pot p))
    (hrecsf : recs + 3 * (T.records N).length ≤ s.frontier) (hpotf : potB + n ≤ s.frontier)
    (hw : Fits w 2) (hsmall : ∀ p q c, (p, q, c) ∈ T.records N →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + 2)) (a : Fin n) :
    let x := ((recs, potB, (a : ℕ)), (T.records N).length)
    testSafe w x s ∧
      Memory.FramedTriple w s (testProg x) (4 * (T.records N).length + 1) ∅ fun r t =>
        r = (if ∀ p, (pot a : WithTop ℤ) ≤ pot p + O p a then 1 else 0) ∧ t = s := by
  intro x
  have ha := a.isLt
  obtain ⟨hsafe, hb⟩ := leastIntoProg_spec hT hrecs hpot hrecsf hpotf (hw.of_le (by omega)) hsmall a
  refine ⟨⟨hsafe, by omega, hw⟩, ?_⟩
  have hiff : (∀ p, (pot a : WithTop ℤ) ≤ pot p + O p a) ↔
      (pot a : WithTop ℤ) ≤ Finset.univ.inf fun p => (pot p : WithTop ℤ) + O p a := by
    simp [Finset.le_inf_iff]
  simp only [hiff]
  unfold testProg
  generalize (Finset.univ.inf fun p => (pot p : WithTop ℤ) + O p a) = b at hb
  have hpa := hpot a
  cases b with
  | top =>
    framed_triple [hb, hpa, Signed.encodeDist_top]
  | coe b =>
    have hb1 := Signed.encode_ne_one b
    framed_triple [hb, hpa, Signed.encodeDist_coe, hb1]
    all_goals
      rename_i h
      rw [hpa, signedLtWord_iff] at h
      refine ⟨?_, rfl⟩
      simp [h, not_lt.mp, not_le.mpr]

/-! ### The repair -/

/-- What the repair of the potential reads and writes. -/
structure RepairArgs where
  /-- The heap and the distance table. -/
  memory : SearchMemory
  /-- The edges of the network. -/
  edges : EdgeArrays
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks of `a`. -/
  single : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The time-point that the shorter edges end in. -/
  a : ℕ
  /-- The first free address. -/
  out : ℕ

/-- The words of `RepairArgs`. -/
word_enc_structure repairArgsWords : RepairArgs where
  memory : searchMemoryWords,
  edges : edgeArraysWords,
  pot : wordWords,
  single : wordWords,
  n : wordWords,
  a : wordWords,
  out : wordWords

private def repairByProg : RepairArgs × ℕ → Memory.Prog ℕ
  | (⟨mem, edges, pot, single, n, a, out⟩, c) => do
    let c' ← signedNegProg c
    repairSearchProg (mem, ⟨edges, pot, single, n, a, c', out⟩)
    lowerPotentialProg ((mem.table.base, pot, c), n)
    testProg ((edges.recs, pot, a), edges.count)

private def repairBySafe (w : ℕ) : RepairArgs × ℕ → Memory.State → Prop
  | (⟨mem, edges, pot, single, n, a, out⟩, c), s =>
    let c' := (Memory.spec 0).clientResult s (signedNegProg c)
    let y : SearchMemory × RepairEdgesArgs := (mem, ⟨edges, pot, single, n, a, c', out⟩)
    let s₁ := (Memory.spec 0).clientState s (repairSearchProg y)
    let s₂ := (Memory.spec 0).clientState s₁ (lowerPotentialProg ((mem.table.base, pot, c), n))
    Fits w 2 ∧ Fits w (c + 1) ∧ repairSearchSafe w y s ∧
      lowerPotentialSafe w ((mem.table.base, pot, c), n) s₁ ∧
      testSafe w ((edges.recs, pot, a), edges.count) s₂

private theorem realizes_repairByProg :
    Realizes .exact repairByProg
      (appendWords repairArgsWords WordEncoding.encode)
      WordEncoding.encode repairBySafe (fun _ _ => 0) := by
  unfold repairByProg
  realize [signedNegProg_realizes, realizes_repairSearchProg, realizes_lowerPotentialProg,
    realizes_testProg]
  all_goals
    obtain ⟨⟨mem, edges, pot, single, n, a, out⟩, c⟩ := d
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    try simp only [clientState_signedNegProg]
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅

/-- The new potential lies between the old one and the old one less `C`. -/
private theorem lowered_bounds {D : Block} {pot : Fin n → ℤ} {C : ℤ} {s : Memory.State}
    (p : Fin n) :
    let v := (min (pot p : WithTop ℤ) (tableDist D (fun v => -pot v) C s p)).untopD 0
    v ≤ pot p ∧ min (pot p) (pot p + C) ≤ v := by
  intro v
  simp only [v, tableDist]
  cases Dictionary.Memory.decode (s.mem (D.base + p)) with
  | none => simp
  | some x =>
    simp only [Option.elim_some, ← WithTop.coe_min, WithTop.untopD_coe]
    omega

private theorem repairByProg_spec {w B recs lowers potB single out lo : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {O : Fin n → Fin n → WithTop ℤ} {h : Vector ℤ n} {k : Fin m}
    {C : ℤ} {s : Memory.State} (hT : T.Represents N O)
    (hh : ∀ p q, q ≠ N.act k →
      ((h[q] : ℤ) : WithTop ℤ) ≤ (h[p] : ℤ) + min (O p q) (N.lowerArc p q))
    (hB : Bounded B T N (h[·])) (hC : C.natAbs ≤ 3 * B)
    (hb : (Finset.univ.inf fun p => ((h[p] : ℤ) : WithTop ℤ) + O p (N.act k)) =
      ((C + h[N.act k] : ℤ) : WithTop ℤ)) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode h[p])
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = N.act k then 1 else 0)
    (he : e.base + (9 * (n + 1) + 5) ≤ lo) (hDlo : D.base + (n + 1) ≤ lo)
    (hrecs_lo : lo ≤ recs) (hpot_lo : lo ≤ potB)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potB + n ≤ out) (hsingle_out : single + n ≤ out)
    (hrp : recs + 3 * (T.records N).length ≤ potB ∨ potB + n ≤ recs)
    (hdisj : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint)
    (hout : out + 3 * (n + 2 + (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (7 * n + 5 * (T.records N).length + 5 * m + 13)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let a := N.act k
    let y : RepairArgs := ⟨⟨e, D⟩, ⟨recs, R, lowers, m⟩, potB, single, n, a, out⟩
    ∃ c, repairBySafe w (y, Signed.encode C) s ∧
      Memory.FramedTriple w s (repairByProg (y, Signed.encode C)) c
        {x | x < lo ∨ out ≤ x ∨ potB ≤ x ∧ x < potB + n} fun r t =>
          (match N.repair O h a with
            | none => r = 0
            | some h' => r = 1 ∧ ∀ p : Fin n, t.mem (potB + p) = Signed.encode h'[p]) ∧
          EmptyHeap hV t ∧ t.frontier ≤ s.frontier + (7 * n + 5 * R + 5 * m + 13) ∧
          c + heapPotential (n + 1) e t ≤ 174 * R + 170 * m + 168 * n + 329 +
            161 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R a y
  have hB' : Bounded (2 * B) T N (h[·]) :=
    ⟨fun p => (hB.pot p).trans (by omega), fun hc => (hB.records hc).trans (by omega)⟩
  obtain ⟨cs, hsafe₁, hrun⟩ := repairSearchProg_spec
    (C := C) (k := k) hV hD hT hh hB' (by omega) hwf hrecs hlow hpot hsingle hrecs_out hlow_out
    hpot_out hsingle_out (by omega) (by omega) hdisj hout hfit (hBw.of_le (by omega)) hheap
  obtain ⟨_, s₁, -, hs₁, hsearch, hmod, ⟨hheap₁, hd, hfr', hcost⟩, hwf₁⟩ :=
    (hrun.wellFormed hwf).exists_eq
  have hfr := hmod.1
  obtain ⟨hscratch, hbelow⟩ := keep_of_search hD he hDlo (by omega) hmod
  have hpot₁ (p : Fin n) : s₁.mem (potB + p) = Signed.encode h[p] :=
    (hbelow (by omega) (by omega)).trans (hpot p)
  have hrecs₁ : HoldsRecords 3 recs ((T.records N).map recordWords) s₁.mem :=
    hrecs.congr fun x hx hx' => hbelow (by omega) (by rw [List.length_map] at hx'; omega)
  let pot' (p : Fin n) : ℤ :=
    (min (h[p] : WithTop ℤ) (tableDist D (fun v => -h[v]) C s₁ p)).untopD 0
  have hpot' (p : Fin n) : (pot' p).natAbs ≤ 4 * B := by
    have h₁ : pot' p ≤ h[p] ∧ min h[p] (h[p] + C) ≤ pot' p :=
      lowered_bounds (pot := (h[·])) p
    have h₂ : (h[p]).natAbs ≤ B := hB.pot p
    omega
  have hrep : N.repair O h a =
      if ∀ p, (pot' a : WithTop ℤ) ≤ pot' p + O p a then some (.ofFn pot') else none := by
    unfold STNU.repair
    simp only [a, hb, (hd _).1]
    simp [pot']
  have hcode := Signed.encode_le_two_mul_add_one hC
  obtain ⟨hsafe₂, hl⟩ := lowerPotentialProg_spec (w := w) (pot := (h[·])) (C := C) (D := D) hpot₁
    (by omega) (by omega) (by omega) fun p => hBw.of_le (by
      have := (hd p).2
      have : Signed.encode h[p] ≤ _ := Signed.encode_le_two_mul_add_one (hB.pot p)
      omega)
  obtain ⟨_, s₂, hr₂, hs₂, hft₂, hmod₂, hfr₂, hpot₂⟩ := hl.exists_eq
  have hsame {x : ℕ} (hx : x < s₁.frontier) (hx' : x < potB ∨ potB + n ≤ x) :
      s₂.mem x = s₁.mem x := hmod₂.2 x hx (by rw [Set.mem_Ico]; omega)
  obtain ⟨hsafe₃, htest⟩ := testProg_spec (w := w) (pot := pot') hT
    (hrecs₁.congr fun x hx hx' => hsame (by rw [List.length_map] at hx'; omega)
      (by rw [List.length_map] at hx'; omega)) hpot₂ (by omega) (by omega)
    (hBw.of_le (by omega)) (fun p q c hc => hBw.of_le (by
      have h₁ := Signed.encode_le_two_mul_add_one (hpot' p)
      cases c with
      | top => rw [Signed.encodeDist_top]; omega
      | coe c =>
        have h₂ := Signed.encode_le_two_mul_add_one (hB.records (List.mem_append_left _ hc))
        rw [Signed.encodeDist_coe]
        omega)) a
  obtain ⟨hheap₂, hpotential⟩ := hheap₁.congr (t := s₂) (fun x hx => hsame (by
      simp only [FibonacciHeap.footprint, Finset.mem_Ico] at hx
      omega) (by
      simp only [FibonacciHeap.footprint, Finset.mem_Ico] at hx
      omega)) hfr₂.ge (hfit.of_le (by omega))
  have hneg := Memory.FramedTriple.of_readOnly (validHistory_signedNegProg w s (Signed.encode C))
    (clientState_signedNegProg s _) (clientResult_signedNegProg s C)
    (memoryCost_signedNegProg _ s).le
  refine ⟨cs + 3 * n + (4 * R + 1), ⟨hBw.of_le (by omega), hBw.of_le (by omega), ?_, ?_, ?_⟩, ?_⟩
  · rw [clientResult_signedNegProg]
    exact hsafe₁
  · rw [clientResult_signedNegProg, hs₁]
    exact hsafe₂
  · rw [clientResult_signedNegProg, hs₁, hs₂]
    exact hsafe₃
  have hlower := hft₂.frame_mono (S' := {x | x < lo ∨ out ≤ x ∨ potB ≤ x ∧ x < potB + n})
    fun x hx => .inr (.inr hx)
  refine Memory.FramedTriple.mono (c := 0 + (cs + (3 * n + (4 * R + 1)))) (.bind_same
    ((hneg.frame_mono (Set.empty_subset _)).mono le_rfl fun c' t ⟨hc', ht⟩ => ?_)) (by omega)
    fun _ _ => id
  subst hc' ht
  refine .bind_same ((hsearch.frame_mono fun x hx => ?_).mono le_rfl fun _ t ⟨_, ht⟩ => ?_)
  · by_cases hx' : x < out
    · exact .inl (hscratch (hx hx'))
    · exact .inr (.inl (by omega))
  subst ht
  refine .bind_same (hlower.mono le_rfl fun _ t ⟨_, ht⟩ => ?_)
  subst ht
  refine (htest.frame_mono (Set.empty_subset _)).mono le_rfl fun r t ⟨hr, ht⟩ => ?_
  subst ht
  refine ⟨?_, hheap₂, by omega, by omega⟩
  rw [hrep]
  split_ifs at hr ⊢ with hloop
  · exact ⟨hr, fun p => by simpa [pot'] using hpot₂ p⟩
  · exact hr

/-- Repair the potential after the edges into `a` have become shorter. The answer is `0` if there
is a negative loop, and `1` if not. -/
def repairProg : RepairArgs → Memory.Prog ℕ
  | ⟨mem, edges, pot, single, n, a, out⟩ => do
    let b ← leastIntoProg ((edges.recs, pot, a), edges.count)
    if b = 1 then pure 1 else
    let h ← Memory.read (pot + a)
    let c ← signedSubProg (b, h)
    repairByProg (⟨mem, edges, pot, single, n, a, out⟩, c)

/-- What the machine code of `repairProg` needs. -/
def repairSafe (w : ℕ) : RepairArgs → Memory.State → Prop
  | ⟨mem, edges, pot, single, n, a, out⟩, s =>
    let x := ((edges.recs, pot, a), edges.count)
    let b := (Memory.spec 0).clientResult s (leastIntoProg x)
    let t := (Memory.spec 0).clientState s (leastIntoProg x)
    leastIntoSafe w x s ∧ Fits w 1 ∧ (b ≠ 1 → Fits w 2 ∧ Fits w (pot + a) ∧
      Fits w (t.mem (pot + a) + 1) ∧ Fits w (b + t.mem (pot + a) + 1) ∧
      repairBySafe w (⟨mem, edges, pot, single, n, a, out⟩,
        (Memory.spec 0).clientResult t (signedSubProg (b, t.mem (pot + a)))) t)

/-- Uniform `Realizes .exact` certificate for `repairProg`. -/
theorem realizes_repairProg :
    Realizes .exact repairProg
      repairArgsWords
      WordEncoding.encode repairSafe (fun _ _ => 0) := by
  unfold repairProg
  realize [realizes_leastIntoProg, signedSubProg_realizes, realizes_repairByProg]
  all_goals
    obtain ⟨mem, edges, pot, single, n, a, out⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    first
    | exact h₁
    | exact h₂
    | obtain ⟨h₄, h₅, h₆, h₇, h₈⟩ := h₃ (by assumption)
      try simp only [clientState_signedSubProg]
      first | exact h₈ | exact h₄ | exact h₅ | exact h₆ | exact h₇.of_le (by omega)

/-- **Repairing the potential.** The program computes `STNU.repair`: the answer is `1` and the
potential in memory is the new one, or the answer is `0` if there is none. The heap is empty before
and after, and its potential pays for the search. -/
theorem repairProg_spec {w B recs lowers potB single out lo : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {O : Fin n → Fin n → WithTop ℤ} {h : Vector ℤ n} {k : Fin m}
    {s : Memory.State} (hT : T.Represents N O)
    (hh : ∀ p q, q ≠ N.act k →
      ((h[q] : ℤ) : WithTop ℤ) ≤ (h[p] : ℤ) + min (O p q) (N.lowerArc p q))
    (hB : Bounded B T N (h[·])) (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potB + p) = Signed.encode h[p])
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = N.act k then 1 else 0)
    (he : e.base + (9 * (n + 1) + 5) ≤ lo) (hDlo : D.base + (n + 1) ≤ lo)
    (hrecs_lo : lo ≤ recs) (hpot_lo : lo ≤ potB)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potB + n ≤ out) (hsingle_out : single + n ≤ out)
    (hrp : recs + 3 * (T.records N).length ≤ potB ∨ potB + n ≤ recs)
    (hdisj : Disjoint (FibonacciHeap.footprint (n + 1) e.base) D.footprint)
    (hout : out + 3 * (n + 2 + (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + (7 * n + 5 * (T.records N).length + 5 * m + 13)))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let a := N.act k
    let y : RepairArgs := ⟨⟨e, D⟩, ⟨recs, R, lowers, m⟩, potB, single, n, a, out⟩
    ∃ c, repairSafe w y s ∧
      Memory.FramedTriple w s (repairProg y) c
        {x | x < lo ∨ out ≤ x ∨ potB ≤ x ∧ x < potB + n} fun r t =>
          (match N.repair O h a with
            | none => r = 0
            | some h' => r = 1 ∧ ∀ p : Fin n, t.mem (potB + p) = Signed.encode h'[p]) ∧
          EmptyHeap hV t ∧ t.frontier ≤ s.frontier + (7 * n + 5 * R + 5 * m + 13) ∧
          c + heapPotential (n + 1) e t ≤ 178 * R + 170 * m + 168 * n + 330 +
            161 * ((n + 1) * (Nat.log 2 (n + 1) + 1)) + heapPotential (n + 1) e s := by
  intro R a y
  have ha := a.isLt
  have hpota : s.mem (potB + a) = Signed.encode h[a] := hpot a
  obtain ⟨hsafe₀, hleast⟩ := leastIntoProg_spec (w := w) (pot := (h[·])) hT hrecs hpot (by omega)
    (by omega) (hBw.of_le (by omega)) (fun p q c hc => hBw.of_le (by
      have h₁ := Signed.encode_le_two_mul_add_one (hB.pot p)
      cases c with
      | top => rw [Signed.encodeDist_top]; omega
      | coe c =>
        have h₂ := Signed.encode_le_two_mul_add_one (hB.records (List.mem_append_left _ hc))
        rw [Signed.encodeDist_coe]
        omega)) a
  obtain ⟨-, -, -, hr₀, hs₀⟩ := framedTriple_iff_realization.mp hleast
  cases hb : Finset.univ.inf fun p => ((h[p] : ℤ) : WithTop ℤ) + O p a with
  | top =>
    rw [hb] at hleast hr₀
    have hO (p : Fin n) : O p a = ⊤ := by
      have := (Finset.inf_eq_top_iff _ _).mp hb p (Finset.mem_univ p)
      simpa using this
    refine ⟨4 * R, ⟨hsafe₀, hBw.of_le (by omega), fun h => absurd hr₀ h⟩, ?_⟩
    unfold repairProg
    refine Memory.FramedTriple.mono (c := 4 * R + 0) (.bind_same
      ((hleast.frame_mono (Set.empty_subset _)).mono le_rfl fun r t ⟨hr, ht⟩ => ?_)) (by omega)
      fun _ _ => id
    subst hr ht
    rw [Signed.encodeDist_top, ite_eq_left rfl]
    framed_triple
    rw [STNU.repair_of_top hO]
    exact ⟨⟨rfl, hpot⟩, hheap, by omega, by omega⟩
  | coe b =>
    have hbound : b.natAbs ≤ 2 * B := by
      obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨a, Finset.mem_univ a⟩
        fun p => ((h[p] : ℤ) : WithTop ℤ) + O p a
      rw [hb] at hp
      have h₁ : (h[p]).natAbs ≤ B := hB.pot p
      cases e : O p a with
      | top => simp [e] at hp
      | coe c =>
        have h₂ := hB.records (List.mem_append_left _
          (STNU.Tables.mem_edgesInto.mp ((STNU.Tables.lists_edgesInto hT a).mem e)))
        rw [e] at hp
        have : b = h[p] + c := by exact_mod_cast hp
        omega
    have hba : (h[a]).natAbs ≤ B := hB.pot a
    obtain ⟨c, hsafe₁, hrun⟩ := repairByProg_spec (C := b - h[a]) hV hD hT hh hB (by omega)
      (by rw [sub_add_cancel]; exact hb) hwf hrecs hlow hpot hsingle he hDlo hrecs_lo hpot_lo
      hrecs_out hlow_out hpot_out hsingle_out hrp hdisj hout hfit hBw hheap
    have hb1 := Signed.encode_ne_one b
    have h₁ := Signed.encode_le_two_mul_add_one hbound
    have h₂ := Signed.encode_le_two_mul_add_one hba
    rw [hb, Signed.encodeDist_coe] at hleast hr₀
    have hsub := Memory.FramedTriple.of_readOnly (validHistory_signedSubProg w s _)
      (clientState_signedSubProg s _) (clientResult_signedSubProg s b h[a])
      (memoryCost_signedSubProg _ s).le
    refine ⟨4 * R + (1 + c), ⟨hsafe₀, hBw.of_le (by omega), fun _ => ?_⟩, ?_⟩
    · rw [hr₀, hs₀, hpota, clientResult_signedSubProg]
      exact ⟨hBw.of_le (by omega), hfit.of_le (by omega), hBw.of_le (by omega),
        hBw.of_le (by omega), hsafe₁⟩
    unfold repairProg
    refine .bind_same ((hleast.frame_mono (Set.empty_subset _)).mono le_rfl
      fun r t ⟨hr, ht⟩ => ?_)
    subst hr ht
    rw [ite_eq_right hb1]
    refine Memory.FramedTriple.mono (.read_bind (c := 0 + c) (by omega) ?_) (by omega)
      fun _ _ => id
    rw [hpota]
    refine .bind_same ((hsub.frame_mono (Set.empty_subset _)).mono le_rfl
      fun r u ⟨hr, hu⟩ => ?_)
    subst hr hu
    exact hrun.mono le_rfl fun r t ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, by omega⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
