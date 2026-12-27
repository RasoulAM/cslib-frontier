/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ReducedArcs
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Writing the edges of the upper-case checker's searches

`closingEdgesProg` and `repairEdgesProg` write the edges of the graphs on which the two searches of
a round run: the bounds, the first distances and the arcs. `adjacencyArraysProg` turns them into
those graphs (`STNU.Tables.edgeAdjacency_searchEdges`).

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.closingEdgesProg_spec`: it writes
  `STNU.Tables.searchEdges`, with at most `18 R + 9 m + 4 n + 3` memory operations for `R` ordinary
  edges, `m` links and `n` time-points.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.repairEdgesProg_spec`: the same for the search that
  repairs the potential, with at most `9 R + 9 m + 4 n + 6` memory operations.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks

variable {n m : ℕ}

/-- The records of the edges of a search, part by part. -/
private theorem map_edgeRecord_searchEdges (A : List (Fin n × Fin n × ℤ)) (h Δ : Fin n → ℤ)
    (S : List (Fin n × ℤ)) (C : ℤ) :
    (STNU.Tables.searchEdges A h Δ S C).map edgeRecord =
      ((List.finRange n).map fun q : Fin n => (![(q : ℕ), q, (h q + Δ q - C).toNat] : Fin 3 → ℕ)) ++
        ![n, n, 1] :: (S.map fun (p, w) => (![n, (p : ℕ), (h p + w - C).toNat] : Fin 3 → ℕ)) ++
        A.map (reducedWords 0 h) := by
  simp [STNU.Tables.searchEdges, edgeRecord, reducedWords, Function.comp_def]

/-- The first distances of the search for the edges into `t` are reduced lengths, so they are
written by the same program as the arcs. -/
private theorem map_reducedWords_edgesInto (T : STNU.Tables n m) (N : STNU (Fin n) (Fin m) ℤ)
    (h : Fin n → ℤ) (t : Fin n) :
    ((T.records N).filterMap
        (STNU.Tables.recordArc true (fun q => decide (q ≠ t)) n)).map (reducedWords (n - t) h) =
      (T.edgesInto N t).map fun (p, w) => (![n, (p : ℕ), (h p + w - h t).toNat] : Fin 3 → ℕ) := by
  rw [STNU.Tables.edgesInto, List.map_filterMap, List.map_filterMap]
  congr 1
  funext ⟨p, q, c⟩
  have hp := p.isLt.ne
  have ht : (t : ℕ) + (n - t) = n := by omega
  cases c with
  | top => simp [STNU.Tables.recordArc]
  | coe c => by_cases hq : q = t <;> simp [STNU.Tables.recordArc, reducedWords, hq, hp, ht]

/-! ### The steps -/

/-- Append the record `(a, b, c)` to the `acc` records at `out`. The answer is the new number of
records. -/
private def appendRecordProg : ℕ × ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (out, acc, a, b, c) => do
    Memory.write (out + 3 * acc) a
    Memory.write (out + 3 * acc + 1) b
    Memory.write (out + 3 * acc + 2) c
    pure (acc + 1)

/-- Uniform `Realizes .exact` certificate for `appendRecordProg`. -/
private theorem realizes_appendRecordProg :
    Realizes .exact appendRecordProg WordEncoding.encode WordEncoding.encode
      (fun w (out, acc, _) _ => Fits w (out + 3 * acc + 2) ∧ Fits w (acc + 1)) (fun _ _ => 0) := by
  unfold appendRecordProg
  realize
  all_goals
    obtain ⟨out, acc, _⟩ := d
    first | exact h.2 | exact h.1.of_le (by omega)

/-- The memory `t` differs from `s` only in the space for `cap` records at `out`, which starts with
`rows`. -/
private structure Written (w : ℕ) (s : Memory.State) (out cap : ℕ) (rows : List (Fin 3 → ℕ))
    (t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  frontier : t.frontier = s.frontier
  modifies : Memory.Modifies (Set.Ico out (out + 3 * cap)) s t
  holds : HoldsRecords 3 out rows t.mem

private theorem Written.mem_eq {w out cap a : ℕ} {s t : Memory.State} {rows : List (Fin 3 → ℕ)}
    (h : Written w s out cap rows t) (hout : out + 3 * cap ≤ s.frontier) (ha : a < out) :
    t.mem a = s.mem a :=
  h.modifies.2 a (by omega) fun h => absurd h.1 (by omega)

/-- The program `p` goes from `t` to `t'`, where the records are `rows`. -/
private structure Step (w : ℕ) (s : Memory.State) (out cap : ℕ) (p : Memory.Prog ℕ) (c : ℕ)
    (t : Memory.State) (rows : List (Fin 3 → ℕ)) (t' : Memory.State) : Prop where
  result : (Memory.spec 0).clientResult t p = rows.length
  state : (Memory.spec 0).clientState t p = t'
  triple : Memory.FramedTriple w t p c (Set.Ico out (out + 3 * cap)) fun a u =>
    a = rows.length ∧ u = t'
  written : Written w s out cap rows t'

private theorem Step.bind {w out cap c c' : ℕ} {s t t₁ t₂ : Memory.State} {p : Memory.Prog ℕ}
    {f : ℕ → Memory.Prog ℕ} {rows rows' : List (Fin 3 → ℕ)} (h : Step w s out cap p c t rows t₁)
    (h' : Step w s out cap (f rows.length) c' t₁ rows' t₂) :
    Step w s out cap (p >>= f) (c + c') t rows' t₂ where
  result := by rw [StateTransitionSpec.clientResult_bind, h.result, h.state, h'.result]
  state := by rw [StateTransitionSpec.clientState_bind, h.result, h.state, h'.state]
  triple := by
    have h₁ := h.triple
    have h₂ := h'.triple
    framed_triple
  written := h'.written

private theorem Written.appendRecord {w out cap a b c : ℕ} {s t : Memory.State}
    {rows : List (Fin 3 → ℕ)} (h : Written w s out cap rows t) (hcap : rows.length + 1 ≤ cap)
    (hout : out + 3 * cap ≤ s.frontier) (ha : Fits w a) (hb : Fits w b) (hc : Fits w c) :
    ∃ t', Step w s out cap (appendRecordProg (out, rows.length, a, b, c)) 3 t
      (rows ++ [![a, b, c]]) t' := by
  have hf := h.frontier
  let o := out + 3 * rows.length
  let t' : Memory.State := ⟨Function.update (Function.update (Function.update t.mem o a)
    (o + 1) b) (o + 2) c, t.frontier⟩
  have hne (x : ℕ) (hx : x < o ∨ o + 3 ≤ x) : t'.mem x = t.mem x := by
    change Function.update _ _ _ x = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨t', by rw [List.length_append]; rfl, rfl, ?_, ?_, hf, ?_, ?_⟩
  · dsimp only [appendRecordProg]
    framed_triple
    exact ⟨by rw [List.length_append]; rfl, rfl⟩
  · exact ((h.wf.step (o := .write o a) ⟨by omega, ha⟩).step
      (o := .write (o + 1) b) ⟨show _ < t.frontier by omega, hb⟩).step
      (o := .write (o + 2) c) ⟨show _ < t.frontier by omega, hc⟩
  · refine ⟨h.modifies.1, fun x hx hr => (hne x ?_).trans (h.modifies.2 x hx hr)⟩
    have : x < out ∨ out + 3 * cap ≤ x := by
      simpa [Set.mem_Ico, or_iff_not_imp_left] using hr
    omega
  · refine HoldsRecords.append_iff.mpr ⟨h.holds.congr fun x _ hx => hne x (.inl hx),
      HoldsRecords.singleton ?_⟩
    simp [t', o, Fin.forall_fin_succ, Function.update_apply]

private theorem exists_step_boundArcs {w potBase out cap : ℕ} {rev : Bool} {pot : Fin n → ℤ}
    {e : ℤ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p)) (hpot_out : potBase + n ≤ out)
    (hcap : n ≤ cap) (hout : out + 3 * cap ≤ s.frontier) (hfit : Fits w (s.frontier + 3))
    (hsmall : ∀ p, Fits w (Signed.encode (pot p) + Signed.encode e + 2)) :
    let x : BoundArgs × ℕ := (⟨potBase, rev.toNat, Signed.encode e, out⟩, n)
    boundArcsSafe w x s ∧ ∃ t, Step w s out cap (boundArcsProg x) (4 * n) s
      ((List.finRange n).map fun q : Fin n =>
        (![(q : ℕ), q, ((if rev then pot q else 0) + e).toNat] : Fin 3 → ℕ)) t := by
  obtain ⟨hs, h⟩ := boundArcsProg_spec (rev := rev) hwf hpot hpot_out (by omega) hfit hsmall
  obtain ⟨r, t, hr, ht, hft, hmod, hr', hfr, hwt, hh⟩ := h.exists_eq
  have hsub : Set.Ico out (out + 3 * n) ⊆ Set.Ico out (out + 3 * cap) :=
    Set.Ico_subset_Ico le_rfl (by omega)
  subst hr'
  exact ⟨hs, t, by simpa using hr, ht, by simpa using hft.frame_mono hsub, hwt, hfr,
    hmod.mono hsub, hh⟩

private theorem Written.reducedArcs {w out cap recs potBase markBase want shift source : ℕ}
    {rev : Bool} {R : List (Fin n × Fin n × WithTop ℤ)} {pot : Fin n → ℤ} {mark : Fin n → Bool}
    {rows : List (Fin 3 → ℕ)} {s t : Memory.State} (h : Written w s out cap rows t)
    (hrecs : HoldsRecords 3 recs (R.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p))
    (hmark : ∀ q : Fin n, s.mem (markBase + q) = want ↔ mark q = false)
    (hrecs_out : recs + 3 * R.length ≤ out) (hpot_out : potBase + n ≤ out)
    (hmark_out : markBase + n ≤ out) (hcap : rows.length + R.length ≤ cap)
    (hout : out + 3 * cap ≤ s.frontier) (hfit : Fits w (s.frontier + 3)) (hshift : shift ≤ n)
    (hn : 2 * n ≤ s.frontier)
    (hsmall : ∀ p q c, (p, q, c) ∈ R →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4))
    (hreduced : ∀ p q (c : ℤ), (p, q, (c : WithTop ℤ)) ∈ R → mark q = false →
      0 ≤ pot p + c - pot q) :
    let x : (ArcArgs × ℕ) × ℕ :=
      ((⟨recs, potBase, markBase, want, source, rev.toNat, shift, out⟩, R.length), rows.length)
    reducedArcsSafe w x t ∧ ∃ t', Step w s out cap (reducedArcsProg x) (9 * R.length) t
      (rows ++ (R.filterMap (STNU.Tables.recordArc rev mark source)).map
        (reducedWords shift fun p => if rev then pot p else -pot p)) t' := by
  have hf := h.frontier
  obtain ⟨hs, ht⟩ := reducedArcsProg_spec (rev := rev) (mark := mark) (want := want)
    (source := source) (shift := shift) h.wf
    (hrecs.congr fun a _ ha => h.mem_eq hout (by simp at ha; omega))
    (fun p => (h.mem_eq hout (by omega)).trans (hpot p))
    (fun q => by rw [h.mem_eq hout (by omega)]; exact hmark q) h.holds hrecs_out hpot_out
    hmark_out (by omega) (hf ▸ hfit) (hfit.of_le (by omega)) hsmall
    (fun p q c he hq _ => hreduced p q c he hq)
  obtain ⟨_, t', hres, hst, hft, hmod, rfl, hfr, hwt, hh⟩ := ht.exists_eq
  have hle := List.length_filterMap_le (STNU.Tables.recordArc rev mark source) R
  have hsub := Set.Ico_subset_Ico (show out ≤ out + 3 * rows.length by omega)
    (show out + 3 * (rows ++ (R.filterMap (STNU.Tables.recordArc rev mark source)).map
      (reducedWords shift fun p => if rev then pot p else -pot p)).length ≤ out + 3 * cap by
        simp only [List.length_append, List.length_map]; omega)
  exact ⟨hs, t', hres, hst, hft.frame_mono hsub, hwt, hfr.trans hf,
    h.modifies.trans (hmod.mono hsub), hh⟩

/-! ### The search for the edges into the end of a link -/

/-- The edges of a network in memory. -/
structure EdgeArrays where
  /-- The address of the ordinary edges. -/
  recs : ℕ
  /-- The number of ordinary edges. -/
  count : ℕ
  /-- The address of the lower-case edges. -/
  lowers : ℕ
  /-- The number of links, and so of lower-case edges. -/
  links : ℕ

/-- The four words of `EdgeArrays`. -/
word_enc_structure edgeArraysWords : EdgeArrays where
  recs : wordWords,
  count : wordWords,
  lowers : wordWords,
  links : wordWords

instance : WordEncoding EdgeArrays := ⟨4, edgeArraysWords⟩

/-- What the program for the edges into the end of a link reads and writes. -/
structure ClosingArgs where
  /-- The edges of the network. -/
  edges : EdgeArrays
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks of `t`. -/
  single : ℕ
  /-- The address of the marks of the ends of links. -/
  ends : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The end of the link. -/
  t : ℕ
  /-- The code of the number that is added to the bounds. -/
  e : ℕ
  /-- The address of the output. -/
  out : ℕ

/-- The eleven words of `ClosingArgs`. -/
word_enc_structure closingArgsWords : ClosingArgs where
  edges : edgeArraysWords,
  pot : wordWords,
  single : wordWords,
  ends : wordWords,
  n : wordWords,
  t : wordWords,
  e : wordWords,
  out : wordWords

instance : WordEncoding ClosingArgs := ⟨11, closingArgsWords⟩

/-- Write the edges of the search for the edges into `t`: the bounds, which are the potential plus
`e`, then the first distances, then the arcs of the `count` ordinary and the `links` lower-case
records. The marks at `single` are `1` for `t` and `0` elsewhere, and those at `ends` are `0` for
the executable time-points. The answer is the number of edges. -/
def closingEdgesProg : ClosingArgs → Memory.Prog ℕ
  | ⟨⟨recs, count, lowers, links⟩, pot, single, ends, n, t, e, out⟩ => do
    let a ← boundArcsProg (⟨pot, 1, e, out⟩, n)
    let a ← appendRecordProg (out, a, n, n, 1)
    let a ← reducedArcsProg ((⟨recs, pot, single, 1, n, 1, n - t, out⟩, count), a)
    let a ← reducedArcsProg ((⟨recs, pot, ends, 0, t, 1, 0, out⟩, count), a)
    reducedArcsProg ((⟨lowers, pot, single, 0, n, 1, 0, out⟩, links), a)

/-- What the machine code of `closingEdgesProg` needs. -/
def closingEdgesSafe (w : ℕ) :
    ClosingArgs → Memory.State → Prop
  | ⟨⟨recs, count, lowers, links⟩, pot, single, ends, n, t, e, out⟩, s₀ =>
    let M := Memory.spec 0
    let p₁ := boundArcsProg (⟨pot, 1, e, out⟩, n)
    let a₁ := M.clientResult s₀ p₁
    let s₁ := M.clientState s₀ p₁
    let p₂ := appendRecordProg (out, a₁, n, n, 1)
    let s₂ := M.clientState s₁ p₂
    let y₃ : (ArcArgs × ℕ) × ℕ :=
      ((⟨recs, pot, single, 1, n, 1, n - t, out⟩, count), M.clientResult s₁ p₂)
    let s₃ := M.clientState s₂ (reducedArcsProg y₃)
    let y₄ : (ArcArgs × ℕ) × ℕ :=
      ((⟨recs, pot, ends, 0, t, 1, 0, out⟩, count), M.clientResult s₂ (reducedArcsProg y₃))
    let s₄ := M.clientState s₃ (reducedArcsProg y₄)
    let y₅ : (ArcArgs × ℕ) × ℕ :=
      ((⟨lowers, pot, single, 0, n, 1, 0, out⟩, links), M.clientResult s₃ (reducedArcsProg y₄))
    t ≤ n ∧ Fits w 1 ∧ Fits w (out + 3 * a₁ + 2) ∧ Fits w (a₁ + 1) ∧
      boundArcsSafe w (⟨pot, 1, e, out⟩, n) s₀ ∧ reducedArcsSafe w y₃ s₂ ∧
      reducedArcsSafe w y₄ s₃ ∧ reducedArcsSafe w y₅ s₄

/-- Uniform `Realizes .exact` certificate for `closingEdgesProg`. -/
theorem realizes_closingEdgesProg :
    Realizes .exact closingEdgesProg WordEncoding.encode WordEncoding.encode closingEdgesSafe
      (fun _ _ => 0) := by
  unfold closingEdgesProg
  realize [realizes_boundArcsProg, realizes_appendRecordProg, realizes_reducedArcsProg]
  all_goals
    obtain ⟨⟨recs, count, lowers, links⟩, pot, single, ends, n, t, e, out⟩ := d
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ | exact h₇ |
      exact h₈

/-- **The edges of the first search in memory.** -/
theorem closingEdgesProg_spec {w recs lowers potBase single ends out : ℕ} {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {pot : Fin n → ℤ} {k : Fin m} {D : ℤ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p))
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = N.tgt k then 1 else 0)
    (hends : ∀ q : Fin n, s.mem (ends + q) = 0 ↔ ∀ j, N.tgt j ≠ q)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potBase + n ≤ out) (hsingle_out : single + n ≤ out) (hends_out : ends + n ≤ out)
    (hout : out + 3 * (n + 1 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + 3))
    (hsmall : ∀ p q c, (p, q, c) ∈ T.records N ++ N.lowerRecords →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4))
    (hbound : ∀ p, Fits w (Signed.encode (pot p) + Signed.encode (D - pot (N.tgt k)) + 2))
    (hreduced : ∀ p q (c : ℤ), (p, q, (c : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords →
      0 ≤ pot p + c - pot q) :
    let t := N.tgt k
    let all := (STNU.Tables.searchEdges (T.closingArcs N k) pot (fun _ => D) (T.edgesInto N t)
      (pot t)).map edgeRecord
    let R := (T.records N).length
    let x : ClosingArgs :=
      ⟨⟨recs, R, lowers, m⟩, potBase, single, ends, n, t, Signed.encode (D - pot t), out⟩
    closingEdgesSafe w x s ∧
      Memory.FramedTriple w s (closingEdgesProg x) (18 * R + 9 * m + 4 * n + 3)
        (Set.Ico out (out + 3 * (n + 1 + 2 * R + m))) fun a s' =>
          a = all.length ∧ all.length ≤ n + 1 + 2 * R + m ∧ s'.frontier = s.frontier ∧
            Memory.WellFormed w s' ∧ HoldsRecords 3 out all s'.mem := by
  intro t all R x
  have ht := t.isLt
  have hlowlen : N.lowerRecords.length = m := by simp [STNU.lowerRecords]
  obtain ⟨hs₁, t₁, h₁⟩ := exists_step_boundArcs (cap := n + 1 + 2 * R + m) (rev := true)
    (e := D - pot t) hwf hpot hpot_out (by omega) hout hfit hbound
  obtain ⟨t₂, h₂⟩ := h₁.written.appendRecord (a := n) (b := n) (c := 1) (by simp; omega) hout
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  obtain ⟨hs₃, t₃, h₃⟩ := h₂.written.reducedArcs (rev := true) (want := 1) (shift := n - t)
    (source := n) (mark := fun q => decide (q ≠ t)) hrecs hpot
    (fun q => by rw [hsingle]; by_cases hq : q = t <;> simp [hq, t]) hrecs_out hpot_out hsingle_out
    (by simp; omega) hout hfit (by omega) (by omega)
    (fun p q c he => hsmall p q c (List.mem_append_left _ he))
    (fun p q c he _ => hreduced p q c (List.mem_append_left _ he))
  have hle (R' : List (Fin n × Fin n × WithTop ℤ)) (mark x) :=
    List.length_filterMap_le (STNU.Tables.recordArc true mark x) R'
  have hle₃ := hle (T.records N) (fun q => decide (q ≠ t)) n
  have hle₄ := hle (T.records N) (fun q => decide (∃ j, N.tgt j = q)) t
  have hle₅ := hle N.lowerRecords (fun q => decide (q = t)) n
  obtain ⟨hs₄, t₄, h₄⟩ := h₃.written.reducedArcs (rev := true) (want := 0) (shift := 0)
    (source := t) (mark := fun q => decide (∃ j, N.tgt j = q)) hrecs hpot
    (fun q => by simp [hends]) hrecs_out hpot_out hends_out
    (by simp only [List.length_append, List.length_map, List.length_finRange,
          List.length_singleton]; omega) hout hfit (by omega) (by omega)
    (fun p q c he => hsmall p q c (List.mem_append_left _ he))
    (fun p q c he _ => hreduced p q c (List.mem_append_left _ he))
  obtain ⟨hs₅, t₅, h₅⟩ := h₄.written.reducedArcs (rev := true) (want := 0) (shift := 0)
    (source := n) (mark := fun q => decide (q = t)) hlow hpot
    (fun q => by rw [hsingle]; by_cases hq : q = t <;> simp [hq, t]) (by omega) hpot_out
    hsingle_out
    (by simp only [List.length_append, List.length_map, List.length_finRange,
          List.length_singleton]; omega) hout hfit (by omega) (by omega)
    (fun p q c he => hsmall p q c (List.mem_append_right _ he))
    (fun p q c he _ => hreduced p q c (List.mem_append_right _ he))
  simp only [hlowlen, Bool.toNat_true, ↓reduceIte] at h₁ h₂ h₃ h₄ h₅ hs₁ hs₃ hs₄ hs₅
  have hall : all = (List.finRange n).map
        (fun q : Fin n => (![(q : ℕ), q, (pot q + (D - pot t)).toNat] : Fin 3 → ℕ)) ++
      [![n, n, 1]] ++
      ((T.records N).filterMap (STNU.Tables.recordArc true (fun q => decide (q ≠ t)) n)).map
        (reducedWords (n - t) pot) ++
      ((T.records N).filterMap
        (STNU.Tables.recordArc true (fun q => decide (∃ j, N.tgt j = q)) t)).map
        (reducedWords 0 pot) ++
      (N.lowerRecords.filterMap (STNU.Tables.recordArc true (fun q => decide (q = t)) n)).map
        (reducedWords 0 pot) := by
    simp only [all, map_edgeRecord_searchEdges, STNU.Tables.closingArcs, List.map_append,
      map_reducedWords_edgesInto, List.append_assoc, List.cons_append, List.nil_append,
      add_sub_assoc, t]
  dsimp only [R, x]
  refine ⟨?_, ?_⟩
  · simp only [closingEdgesSafe, h₁.result, h₁.state, h₂.result, h₂.state, h₃.result, h₃.state,
      h₄.result, h₄.state]
    refine ⟨ht.le, hfit.of_le (by omega), hfit.of_le ?_, hfit.of_le ?_, hs₁, hs₃, hs₄, hs₅⟩ <;>
      simp only [List.length_map, List.length_finRange] <;> omega
  have h := h₁.bind (f := fun a => appendRecordProg (out, a, n, n, 1) >>= fun a =>
      reducedArcsProg ((⟨recs, potBase, single, 1, n, 1, n - t, out⟩, (T.records N).length), a) >>=
      fun a => reducedArcsProg ((⟨recs, potBase, ends, 0, t, 1, 0, out⟩, (T.records N).length), a)
      >>= fun a => reducedArcsProg ((⟨lowers, potBase, single, 0, n, 1, 0, out⟩, m), a))
    (h₂.bind (h₃.bind (h₄.bind h₅)))
  have hw := h.written
  rw [hall]
  refine h.triple.mono (by omega) fun _ _ e => ⟨e.1, ?_, e.2 ▸ hw.frontier, e.2 ▸ hw.wf,
    e.2 ▸ hw.holds⟩
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
  omega

/-! ### The search that repairs the potential -/

/-- What the program for the edges of the repair search reads and writes. -/
structure RepairEdgesArgs where
  /-- The edges of the network. -/
  edges : EdgeArrays
  /-- The address of the potential. -/
  pot : ℕ
  /-- The address of the marks of `a`. -/
  single : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The start of the search. -/
  a : ℕ
  /-- The code of the bounds. -/
  e : ℕ
  /-- The address of the output. -/
  out : ℕ

/-- The ten words of `RepairEdgesArgs`. -/
word_enc_structure repairEdgesArgsWords : RepairEdgesArgs where
  edges : edgeArraysWords,
  pot : wordWords,
  single : wordWords,
  n : wordWords,
  a : wordWords,
  e : wordWords,
  out : wordWords

instance : WordEncoding RepairEdgesArgs := ⟨10, repairEdgesArgsWords⟩

/-- Write the edges of the search that repairs the potential from `a`: the bounds, which are all
`e`, then the start `a`, then the arcs of the `count` ordinary and the `links` lower-case records.
The marks at `single` are `1` for `a` and `0` elsewhere. The answer is the number of edges. -/
def repairEdgesProg : RepairEdgesArgs → Memory.Prog ℕ
  | ⟨⟨recs, count, lowers, links⟩, pot, single, n, a, e, out⟩ => do
    let c ← boundArcsProg (⟨pot, 0, e, out⟩, n)
    let c ← appendRecordProg (out, c, n, n, 1)
    let c ← appendRecordProg (out, c, n, a, 0)
    let c ← reducedArcsProg ((⟨recs, pot, single, 0, n, 0, 0, out⟩, count), c)
    reducedArcsProg ((⟨lowers, pot, single, 0, n, 0, 0, out⟩, links), c)

/-- What the machine code of `repairEdgesProg` needs. -/
def repairEdgesSafe (w : ℕ) :
    RepairEdgesArgs → Memory.State → Prop
  | ⟨⟨recs, count, lowers, links⟩, pot, single, n, a, e, out⟩, s₀ =>
    let M := Memory.spec 0
    let p₁ := boundArcsProg (⟨pot, 0, e, out⟩, n)
    let c₁ := M.clientResult s₀ p₁
    let s₁ := M.clientState s₀ p₁
    let p₂ := appendRecordProg (out, c₁, n, n, 1)
    let c₂ := M.clientResult s₁ p₂
    let s₂ := M.clientState s₁ p₂
    let p₃ := appendRecordProg (out, c₂, n, a, 0)
    let s₃ := M.clientState s₂ p₃
    let y₄ : (ArcArgs × ℕ) × ℕ :=
      ((⟨recs, pot, single, 0, n, 0, 0, out⟩, count), M.clientResult s₂ p₃)
    let s₄ := M.clientState s₃ (reducedArcsProg y₄)
    let y₅ : (ArcArgs × ℕ) × ℕ :=
      ((⟨lowers, pot, single, 0, n, 0, 0, out⟩, links), M.clientResult s₃ (reducedArcsProg y₄))
    Fits w 1 ∧ (Fits w (out + 3 * c₁ + 2) ∧ Fits w (c₁ + 1)) ∧
      (Fits w (out + 3 * c₂ + 2) ∧ Fits w (c₂ + 1)) ∧
      boundArcsSafe w (⟨pot, 0, e, out⟩, n) s₀ ∧ reducedArcsSafe w y₄ s₃ ∧ reducedArcsSafe w y₅ s₄

/-- Uniform `Realizes .exact` certificate for `repairEdgesProg`. -/
theorem realizes_repairEdgesProg :
    Realizes .exact repairEdgesProg WordEncoding.encode WordEncoding.encode repairEdgesSafe
      (fun _ _ => 0) := by
  unfold repairEdgesProg
  realize [realizes_boundArcsProg, realizes_appendRecordProg, realizes_reducedArcsProg]
  all_goals
    obtain ⟨⟨recs, count, lowers, links⟩, pot, single, n, a, e, out⟩ := d
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    first | exact h₁ | exact h₂.1 | exact h₂.2 | exact h₃.1 | exact h₃.2 | exact h₄ | exact h₅ |
      exact h₆

/-- **The edges of the repair search in memory.** Its first distance is `0` after the reduction, so
the constant `C` is the new potential of `a` minus the old one. -/
theorem repairEdgesProg_spec {w recs lowers potBase single out : ℕ} {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {pot : Fin n → ℤ} {a : Fin n} {C : ℤ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hrecs : HoldsRecords 3 recs ((T.records N).map recordWords) s.mem)
    (hlow : HoldsRecords 3 lowers (N.lowerRecords.map recordWords) s.mem)
    (hpot : ∀ p : Fin n, s.mem (potBase + p) = Signed.encode (pot p))
    (hsingle : ∀ q : Fin n, s.mem (single + q) = if q = a then 1 else 0)
    (hrecs_out : recs + 3 * (T.records N).length ≤ out) (hlow_out : lowers + 3 * m ≤ out)
    (hpot_out : potBase + n ≤ out) (hsingle_out : single + n ≤ out)
    (hout : out + 3 * (n + 2 + (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + 3))
    (hsmall : ∀ p q c, (p, q, c) ∈ T.records N ++ N.lowerRecords →
      Fits w (Signed.encode (pot p) + Signed.encodeDist c + Signed.encode (pot q) + 4))
    (hbound : ∀ p, Fits w (Signed.encode (pot p) + Signed.encode (-C) + 2))
    (hreduced : ∀ p q (c : ℤ), (p, q, (c : WithTop ℤ)) ∈ T.records N ++ N.lowerRecords → q ≠ a →
      0 ≤ pot p + c - pot q) :
    let all := (STNU.Tables.searchEdges (T.repairArcs N a) (fun v => -pot v) pot [(a, C + pot a)]
      C).map edgeRecord
    let R := (T.records N).length
    let x : RepairEdgesArgs :=
      ⟨⟨recs, R, lowers, m⟩, potBase, single, n, a, Signed.encode (-C), out⟩
    repairEdgesSafe w x s ∧
      Memory.FramedTriple w s (repairEdgesProg x) (9 * R + 9 * m + 4 * n + 6)
        (Set.Ico out (out + 3 * (n + 2 + R + m))) fun c s' =>
          c = all.length ∧ all.length ≤ n + 2 + R + m ∧ s'.frontier = s.frontier ∧
            Memory.WellFormed w s' ∧ HoldsRecords 3 out all s'.mem := by
  intro all R x
  have ha := a.isLt
  have hlowlen : N.lowerRecords.length = m := by simp [STNU.lowerRecords]
  have hsingle' (q : Fin n) : s.mem (single + q) = 0 ↔ decide (q = a) = false := by
    rw [hsingle]
    by_cases hq : q = a <;> simp [hq]
  obtain ⟨hs₁, t₁, h₁⟩ := exists_step_boundArcs (cap := n + 2 + R + m) (rev := false)
    (e := -C) hwf hpot hpot_out (by omega) hout hfit hbound
  obtain ⟨t₂, h₂⟩ := h₁.written.appendRecord (a := n) (b := n) (c := 1) (by simp; omega) hout
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  obtain ⟨t₃, h₃⟩ := h₂.written.appendRecord (a := n) (b := a) (c := 0) (by simp; omega) hout
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  obtain ⟨hs₄, t₄, h₄⟩ := h₃.written.reducedArcs (rev := false) (want := 0) (shift := 0)
    (source := n) (mark := fun q => decide (q = a)) hrecs hpot hsingle' hrecs_out hpot_out
    hsingle_out (by simp; omega) hout hfit (by omega) (by omega)
    (fun p q c he => hsmall p q c (List.mem_append_left _ he))
    (fun p q c he hq => hreduced p q c (List.mem_append_left _ he) (by simpa using hq))
  have hle (R' : List (Fin n × Fin n × WithTop ℤ)) :=
    List.length_filterMap_le (STNU.Tables.recordArc false (fun q => decide (q = a)) n) R'
  have hle₄ := hle (T.records N)
  have hle₅ := hle N.lowerRecords
  obtain ⟨hs₅, t₅, h₅⟩ := h₄.written.reducedArcs (rev := false) (want := 0) (shift := 0)
    (source := n) (mark := fun q => decide (q = a)) hlow hpot hsingle' (by omega) hpot_out
    hsingle_out
    (by simp only [List.length_append, List.length_map, List.length_finRange,
          List.length_singleton]; omega) hout hfit (by omega) (by omega)
    (fun p q c he => hsmall p q c (List.mem_append_right _ he))
    (fun p q c he hq => hreduced p q c (List.mem_append_right _ he) (by simpa using hq))
  simp only [hlowlen, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    at h₁ h₂ h₃ h₄ h₅ hs₁ hs₄ hs₅
  have hall : all = (List.finRange n).map
        (fun q : Fin n => (![(q : ℕ), q, (-C).toNat] : Fin 3 → ℕ)) ++ [![n, n, 1]] ++
      [![n, a, 0]] ++
      ((T.records N).filterMap (STNU.Tables.recordArc false (fun q => decide (q = a)) n)).map
        (reducedWords 0 fun p => -pot p) ++
      (N.lowerRecords.filterMap (STNU.Tables.recordArc false (fun q => decide (q = a)) n)).map
        (reducedWords 0 fun p => -pot p) := by
    simp [all, map_edgeRecord_searchEdges, STNU.Tables.repairArcs]
  dsimp only [R, x]
  refine ⟨?_, ?_⟩
  · simp only [repairEdgesSafe, h₁.result, h₁.state, h₂.result, h₂.state, h₃.result, h₃.state,
      h₄.result, h₄.state]
    refine ⟨hfit.of_le (by omega), ⟨hfit.of_le ?_, hfit.of_le ?_⟩, ⟨hfit.of_le ?_, hfit.of_le ?_⟩,
        hs₁, hs₄, hs₅⟩ <;>
      simp only [List.length_append, List.length_map, List.length_finRange,
        List.length_singleton] <;> omega
  have h := h₁.bind (f := fun c => appendRecordProg (out, c, n, n, 1) >>= fun c =>
      appendRecordProg (out, c, n, a, 0) >>= fun c =>
      reducedArcsProg ((⟨recs, potBase, single, 0, n, 0, 0, out⟩, (T.records N).length), c) >>=
      fun c => reducedArcsProg ((⟨lowers, potBase, single, 0, n, 0, 0, out⟩, m), c))
    (h₂.bind (h₃.bind (h₄.bind h₅)))
  have hw := h.written
  rw [hall]
  refine h.triple.mono (by omega) fun _ _ e => ⟨e.1, ?_, e.2 ▸ hw.frontier, e.2 ▸ hw.wf,
    e.2 ▸ hw.holds⟩
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
  omega

end Cslib.Algorithms.WordRAM.TemporalNetworks
