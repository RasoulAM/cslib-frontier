/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SparseInstance
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Step
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Setup
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# The memory of the upper-case checker

`layoutProg` writes the arrays that the rounds of the upper-case checker use, from the input words
of a `SparseInstance`.

## Main results

* `TemporalNetworks.layoutProg_spec`: the arrays hold the network, with the potential `0`.
* `TemporalNetworks.realizes_layoutProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks

/-- The number of ordinary edges in memory for `M` requirements. -/
@[expose] def numRecords (n m M : ℕ) : ℕ := M + 2 * (m * n)

/-- The places of the arrays for a run that starts at the address `base`. The heap and the distance
table come first. -/
@[expose] def placesAt (base n m M : ℕ) : Places :=
  let recs := base + 10 * n + 15
  let lowers := recs + 3 * numRecords n m M
  let pot := lowers + 3 * m
  let todo := pot + 3 * n
  let stack := todo + m
  let links := stack + 2 * m + 1
  ⟨recs, lowers, pot, pot + n, pot + 2 * n, todo, stack, links, links + 7 * m⟩

/-- The places in terms of each other. -/
theorem places_eq {base n m M : ℕ} {P : Places} (hP : P = placesAt base n m M) :
    P.recs = base + 10 * n + 15 ∧ P.lowers = P.recs + 3 * (M + 2 * (m * n)) ∧
      P.pot = P.lowers + 3 * m ∧ P.single = P.pot + n ∧ P.ends = P.pot + 2 * n ∧
      P.todo = P.pot + 3 * n ∧ P.stack = P.todo + m ∧ P.links = P.stack + 2 * m + 1 ∧
      P.out = P.links + 7 * m := by
  subst hP
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What determines the places of the arrays. -/
structure LayoutArgs where
  /-- The address of the first array. -/
  base : ℕ
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of links. -/
  m : ℕ
  /-- The number of requirements. -/
  reqs : ℕ

/-- The four words of `LayoutArgs`. -/
word_enc_structure layoutArgsWords : LayoutArgs where
  base : wordWords,
  n : wordWords,
  m : wordWords,
  reqs : wordWords

instance : WordEncoding LayoutArgs := ⟨4, layoutArgsWords⟩

private def copyArgs : LayoutArgs → (ℕ × ℕ) × ℕ
  | ⟨base, n, m, M⟩ => ((4, (placesAt base n m M).recs), 3 * M)

private def intoArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | ⟨base, n, m, M⟩ => ((4 + 3 * M + 1, (placesAt base n m M).recs + 3 * M, n), m)

private def startArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | ⟨base, n, m, M⟩ => ((4 + 3 * M, (placesAt base n m M).recs + 3 * (M + m * n), n), m)

private def lowersArgs : LayoutArgs → (ℕ × ℕ) × ℕ
  | ⟨base, n, m, M⟩ => ((4 + 3 * M, (placesAt base n m M).lowers), m)

private def linksArgs : LayoutArgs → LinksArgs × ℕ
  | ⟨base, n, m, M⟩ => (⟨4 + 3 * M, (placesAt base n m M).links, (placesAt base n m M).recs + 3 * M,
      (placesAt base n m M).recs + 3 * (M + m * n), n⟩, m)

private def marksArgs : LayoutArgs → (ℕ × ℕ × ℕ) × ℕ
  | ⟨base, n, m, M⟩ => ((4 + 3 * M, (placesAt base n m M).ends, (placesAt base n m M).todo), m)

private def copyProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((src, dst), count) => Memory.copy src dst count

/-- Write the ordinary edges: the requirements, and two rows without edges for every link. -/
private def recordsProg (x : LayoutArgs) : Memory.Prog Unit := do
  copyProg (copyArgs x)
  rowsProg (intoArgs x)
  rowsProg (startArgs x)

/-- The largest number that the program computes is at most this. -/
private def layoutBound : LayoutArgs → ℕ
  | ⟨base, n, m, M⟩ => (placesAt base n m M).out + 4 * M + 20

private def recordsSafe (w : ℕ) (x : LayoutArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (copyProg (copyArgs x))
  let s₂ := (Memory.spec 0).clientState s₁ (rowsProg (intoArgs x))
  Fits w (layoutBound x) ∧ (4 + 3 * x.reqs ≤ s.frontier ∧
    (placesAt x.base x.n x.m x.reqs).recs + 3 * x.reqs ≤ s.frontier) ∧
    rowsSafe w (intoArgs x) s₁ ∧ rowsSafe w (startArgs x) s₂

private theorem realizes_recordsProg :
    Realizes .exact recordsProg WordEncoding.encode (WordEncoding.encode (α := Unit)) recordsSafe
      (fun _ _ => 0) := by
  unfold recordsProg copyProg copyArgs intoArgs startArgs placesAt numRecords
  realize [realizes_copy, realizes_rowsProg]
  all_goals
    rcases d with ⟨base, n, m, M⟩
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    first | exact h₁.1 | exact h₁.2 | exact h₂ | exact h₃ |
      (unfold layoutBound placesAt numRecords at h₀; dsimp only at h₀ ⊢; exact h₀.of_le (by omega))

/-- Write the arrays. -/
def layoutProg (x : LayoutArgs) : Memory.Prog Unit := do
  recordsProg x
  lowersProg (lowersArgs x)
  linksProg (linksArgs x)
  marksProg (marksArgs x)

/-- What the machine code of `layoutProg` needs. -/
def layoutSafe (w : ℕ) (x : LayoutArgs) (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (recordsProg x)
  let s₂ := (Memory.spec 0).clientState s₁ (lowersProg (lowersArgs x))
  let s₃ := (Memory.spec 0).clientState s₂ (linksProg (linksArgs x))
  Fits w (layoutBound x) ∧ recordsSafe w x s ∧ lowersSafe w (lowersArgs x) s₁ ∧
    linksSafe w (linksArgs x) s₂ ∧ marksSafe w (marksArgs x) s₃

/-- Uniform `Realizes .exact` certificate for `layoutProg`. -/
theorem realizes_layoutProg :
    Realizes .exact layoutProg WordEncoding.encode (WordEncoding.encode (α := Unit)) layoutSafe
      (fun _ _ => 0) := by
  unfold layoutProg lowersArgs linksArgs marksArgs placesAt numRecords
  realize [realizes_recordsProg, realizes_lowersProg, realizes_linksProg, realizes_marksProg]
  all_goals
    rcases d with ⟨base, n, m, M⟩
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ |
      (unfold layoutBound placesAt numRecords at h₀; dsimp only at h₀ ⊢; exact h₀.of_le (by omega))

/-- The tables before the first round: the requirements, and rows without edges. -/
@[expose] def SparseInstance.tables (I : SparseInstance) : STNU.Tables I.n I.m :=
  .init I.reqs

/-- The rounds before the first one, from the potential `h`. -/
@[expose] def SparseInstance.start (I : SparseInstance) (h : Vector ℤ I.n) :
    STNU.Rounds I.n I.m ℤ :=
  ⟨store finProdFinEquiv fun p => I.net.req p.1 p.2, h, List.finRange I.m, []⟩

/-- The words of the requirements and links in the input. -/
private structure HoldsInput (I : SparseInstance) (mem : ℕ → ℕ) : Prop where
  reqs : HoldsRecords 3 4
    ((I.reqs.map fun (p, q, c) => (p, q, (c : WithTop ℤ))).map recordWords) mem
  act (k : Fin I.m) : mem (4 + 3 * I.reqs.length + 4 * k) = I.act k
  tgt (k : Fin I.m) : mem (4 + 3 * I.reqs.length + 4 * k + 1) = I.tgt k
  lower (k : Fin I.m) : mem (4 + 3 * I.reqs.length + 4 * k + 2) = Signed.encode (I.lower k)
  upper (k : Fin I.m) : mem (4 + 3 * I.reqs.length + 4 * k + 3) = Signed.encode (I.upper k)

private theorem holdsInput_init (I : SparseInstance) :
    HoldsInput I (Data.init I.encode : Data 0).mem where
  reqs i hi j := by
    have hi' : i < I.reqs.length := by simpa using hi
    rw [I.init_req hi' j, List.getElem_map, List.getElem_map]
    fin_cases j <;> rfl
  act k := I.init_link k 0
  tgt k := I.init_link k 1
  lower k := I.init_link k 2
  upper k := I.init_link k 3

private theorem HoldsInput.congr {I : SparseInstance} {mem mem' : ℕ → ℕ} (h : HoldsInput I mem)
    (h' : ∀ a < 3 * I.reqs.length + 4 * I.m + 4, mem' a = mem a) : HoldsInput I mem' where
  reqs := h.reqs.congr fun a _ ha => h' a (by simp only [List.length_map] at ha; omega)
  act k := (h' _ (by omega)).trans (h.act k)
  tgt k := (h' _ (by omega)).trans (h.tgt k)
  lower k := (h' _ (by omega)).trans (h.lower k)
  upper k := (h' _ (by omega)).trans (h.upper k)

/-- The entry for `p` in the row for `j` lies in the table. -/
private theorem row_lt {n m : ℕ} (j : Fin m) (p : Fin n) : j * n + p < m * n := by
  have h : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right _ j.isLt
  have := p.isLt
  rw [Nat.succ_mul] at h
  omega

/-- **The ordinary edges in memory.** -/
private theorem recordsProg_spec (I : SparseInstance) {w base : ℕ} {s : Memory.State}
    (hbase : base = 3 * I.reqs.length + 4 * I.m + 4) (hs : HoldsInput I s.mem)
    (hwf : Memory.WellFormed w s) (hf : (placesAt base I.n I.m I.reqs.length).lowers ≤ s.frontier)
    (hw : Fits w (layoutBound ⟨base, I.n, I.m, I.reqs.length⟩)) :
    let P := placesAt base I.n I.m I.reqs.length
    let x : LayoutArgs := ⟨base, I.n, I.m, I.reqs.length⟩
    recordsSafe w x s ∧ Memory.FramedTriple w s (recordsProg x)
      (6 * I.reqs.length + 6 * (I.m * I.n) + 2 * I.m) (Set.Ico P.recs P.lowers) fun _ t =>
        t.frontier = s.frontier ∧
          HoldsRecords 3 P.recs ((I.tables.records I.net).map recordWords) t.mem := by
  intro P x
  set M := I.reqs.length with hM
  obtain ⟨p₁, p₂, -⟩ := places_eq (P := P) rfl
  change P.lowers ≤ _ at hf
  have h1 : Fits w 1 := hw.of_le (show 1 ≤ P.out + _ + _ by omega)
  have T₁ := hs.reqs.copy (dst := P.recs) (.inl (by simp only [List.length_map]; omega))
    (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) hwf
  simp only [List.length_map, ← hM] at T₁
  obtain ⟨_, s₁, -, e₁, T₁, m₁, f₁, w₁, q₁⟩ := T₁.exists_eq
  have k₁ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs ∨ P.recs + 3 * M ≤ a) :
      s₁.mem a = s.mem a := m₁.2 a ha (by rw [Set.mem_Ico]; omega)
  obtain ⟨safe₂, T₂⟩ := rowsProg_spec (src := 4 + 3 * M + 1) (dst := P.recs + 3 * M) (n := I.n)
    (m := I.m) w₁ (by omega) (by omega) h1
  obtain ⟨_, s₂, -, e₂, T₂, m₂, ⟨⟨f₂, q₂⟩, w₂⟩⟩ := (T₂.wellFormed w₁).exists_eq
  have k₂ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs + 3 * M ∨
      P.recs + 3 * M + 3 * (I.m * I.n) ≤ a) :
      s₂.mem a = s₁.mem a := m₂.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  obtain ⟨safe₃, T₃⟩ := rowsProg_spec (src := 4 + 3 * M) (dst := P.recs + 3 * (M + I.m * I.n))
    (n := I.n) (m := I.m) w₂ (by omega) (by omega) h1
  obtain ⟨_, s₃, -, e₃, T₃, m₃, f₃, q₃⟩ := T₃.exists_eq
  have k₃ (a : ℕ) (ha : a < P.recs + 3 * (M + I.m * I.n)) :
      s₃.mem a = s₂.mem a := m₃.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  refine ⟨?_, ?_⟩
  · dsimp only [recordsSafe, x]
    rw [show (Memory.spec 0).clientState s (copyProg (copyArgs ⟨base, I.n, I.m, M⟩)) = s₁ from e₁,
      show (Memory.spec 0).clientState s₁ (rowsProg (intoArgs ⟨base, I.n, I.m, M⟩)) = s₂ from e₂]
    exact ⟨hw, ⟨by omega, show P.recs + _ ≤ _ by omega⟩, safe₂, safe₃⟩
  unfold recordsProg
  refine Memory.FramedTriple.mono (c := 2 * (3 * M) + ((3 * I.n + 1) * I.m +
    (3 * I.n + 1) * I.m)) ?_ (by
      rw [show (3 * I.n + 1) * I.m = 3 * (I.m * I.n) + I.m by ring]; omega) fun _ _ => id
  refine .bind_same ((T₁.frame_mono (Set.Ico_subset_Ico (by omega) (by omega))).mono le_rfl
    fun _ t ⟨_, ht⟩ => ?_)
  rw [ht]
  refine .bind_same ((T₂.frame_mono (Set.Ico_subset_Ico (by omega) (by omega))).mono le_rfl
    fun _ t ⟨_, ht⟩ => ?_)
  rw [ht]
  refine (T₃.frame_mono (Set.Ico_subset_Ico (by omega) (by omega))).mono le_rfl
    fun _ t ⟨_, ht⟩ => ?_
  rw [ht]
  refine ⟨by omega, ?_⟩
  unfold STNU.Tables.records SparseInstance.tables STNU.Tables.init
  dsimp only
  rw [List.map_append, List.map_append, HoldsRecords.append_iff, HoldsRecords.append_iff,
    holdsRecords_rows_iff, holdsRecords_rows_iff]
  refine ⟨⟨q₁.congr fun a _ ha => ?_, fun j p i => ?_⟩, fun j p i => ?_⟩
  · simp only [List.length_map] at ha
    rw [k₃ _ (by omega), k₂ _ (by omega) (by omega)]
  · have hjp := row_lt j p
    have := i.isLt
    obtain ⟨c₀, c₁, c₂⟩ := q₂ j j.isLt p p.isLt
    rw [k₁ _ (by omega) (by omega), show 4 + 3 * M + 1 + 4 * (j : ℕ) = 4 + 3 * M + 4 * j + 1 by
      omega, hs.tgt j] at c₁
    rw [List.length_map, List.length_map, k₃ _ (by omega)]
    fin_cases i
    exacts [c₀, c₁, c₂]
  · obtain ⟨c₀, c₁, c₂⟩ := q₃ j j.isLt p p.isLt
    rw [k₂ _ (by omega) (by omega), k₁ _ (by omega) (by omega), hs.act j] at c₁
    simp only [List.length_append, List.length_map, List.length_flatMap, List.length_finRange,
      List.map_const', List.sum_replicate_nat]
    fin_cases i
    exacts [c₀, c₁, c₂]

/-- The words that the loops write are what `HoldsRound` asks for. -/
private theorem holdsRound_of_words (I : SparseInstance) {P : Places} {mem : ℕ → ℕ}
    (hrecs : HoldsRecords 3 P.recs ((I.tables.records I.net).map recordWords) mem)
    (hlowers : ∀ k : Fin I.m, mem (P.lowers + 3 * k) = I.act k ∧
      mem (P.lowers + 3 * k + 1) = I.tgt k ∧
      mem (P.lowers + 3 * k + 2) = Signed.encode (I.lower k))
    (hpot : ∀ p : Fin I.n, mem (P.pot + p) = 0) (hsingle : ∀ q : Fin I.n, mem (P.single + q) = 0)
    (hends : ∀ q : Fin I.n, mem (P.ends + q) = 0 ↔ ∀ k, I.tgt k ≠ q)
    (htodo : ∀ k : Fin I.m, mem (P.todo + k) = 1)
    (hlinks : ∀ (k : Fin I.m) (i : Fin 7), mem (P.links + 7 * k + i) =
      ![(I.tgt k : ℕ), I.act k, P.recs + 3 * I.reqs.length + 3 * (k * I.n),
        P.recs + 3 * (I.reqs.length + I.m * I.n) + 3 * (k * I.n), Signed.encode (I.upper k),
        Signed.encode (-I.lower k), Signed.encode (I.upper k - I.lower k)] i) :
    HoldsRound P I.net I.tables (I.start (Vector.replicate I.n 0)) mem := by
  refine ⟨hrecs, fun k hk i => ?_, fun p => ?_, hsingle, hends, fun k i => ?_, ?_, fun i hi => ?_⟩
  · have hk' : k < I.m := by simpa [STNU.lowerRecords] using hk
    obtain ⟨c₀, c₁, c₂⟩ := hlowers ⟨k, hk'⟩
    have hrec : I.net.lowerRecords[k]'(by simpa using hk) =
        (I.act ⟨k, hk'⟩, I.tgt ⟨k, hk'⟩, (I.lower ⟨k, hk'⟩ : WithTop ℤ)) := by
      simp [STNU.lowerRecords, SparseInstance.net]
    rw [List.getElem_map, hrec]
    fin_cases i
    exacts [c₀, c₁, c₂]
  · rw [hpot p]
    simpa [SparseInstance.start] using (Signed.encode_natCast_eq_add_self 0).symm
  · rw [hlinks k i]
    fin_cases i <;>
      first | rfl | (simp [linkWords, SparseInstance.tables, STNU.Tables.init]; ring)
  · refine (List.filter_eq_self.mpr fun j _ => ?_).symm
    simp [htodo j]
  · simp [SparseInstance.start] at hi

/-- **The layout.** From the input the program makes what `HoldsRound` asks for before the first
round, with the potential `0`, and it does not touch the heap and the distance table. -/
theorem layoutProg_spec (I : SparseInstance) {w base : ℕ} {s : Memory.State}
    (hbase : base = 3 * I.reqs.length + 4 * I.m + 4)
    (hs : s.mem = (Data.init I.encode : Data 0).mem) (hwf : Memory.WellFormed w s)
    (hf : (placesAt base I.n I.m I.reqs.length).out ≤ s.frontier)
    (hw : Fits w ((placesAt base I.n I.m I.reqs.length).out + 4 * I.reqs.length + 20))
    (hW : Fits w (4 * I.maxAbs + 4)) :
    let P := placesAt base I.n I.m I.reqs.length
    let x : LayoutArgs := ⟨base, I.n, I.m, I.reqs.length⟩
    layoutSafe w x s ∧ Memory.FramedTriple w s (layoutProg x)
      (6 * I.reqs.length + 6 * (I.m * I.n) + 22 * I.m) (Set.Ici P.recs) fun _ t =>
        t.frontier = s.frontier ∧
          HoldsRound P I.net I.tables (I.start (Vector.replicate I.n 0)) t.mem := by
  intro P x
  set M := I.reqs.length with hM
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ := places_eq (P := P) rfl
  change P.out ≤ _ at hf
  change Fits w (P.out + _ + _) at hw
  have h1 : Fits w 1 := hw.of_le (by omega)
  have hin : HoldsInput I s.mem := hs ▸ holdsInput_init I
  have hzero {a : ℕ} (ha : base ≤ a) : s.mem a = 0 := by
    rw [hs]
    exact Data.init_mem_of_length_lt (by rw [I.length_encode]; omega)
  -- The loops, one after the other.
  obtain ⟨safe₁, T₁⟩ := recordsProg_spec I hbase hin hwf (show P.lowers ≤ _ by omega) hw
  obtain ⟨_, s₁, -, e₁, T₁, m₁, ⟨⟨f₁, hrecs⟩, w₁⟩⟩ := (T₁.wellFormed hwf).exists_eq
  have k₁ (a : ℕ) (ha : a < s.frontier) (h : a < P.recs ∨ P.lowers ≤ a) :
      s₁.mem a = s.mem a :=
    m₁.2 a ha (show a ∉ Set.Ico P.recs P.lowers by rw [Set.mem_Ico]; omega)
  have in₁ : HoldsInput I s₁.mem := hin.congr fun a ha => k₁ a (by omega) (by omega)
  obtain ⟨safe₂, T₂⟩ := lowersProg_spec (src := 4 + 3 * M) (dst := P.lowers) (m := I.m) w₁
    (by omega) (by omega)
  obtain ⟨_, s₂, -, e₂, T₂, m₂, ⟨⟨f₂, q₂⟩, w₂⟩⟩ := (T₂.wellFormed w₁).exists_eq
  have k₂ (a : ℕ) (ha : a < s.frontier) (h : a < P.lowers ∨ P.pot ≤ a) :
      s₂.mem a = s₁.mem a := m₂.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  have in₂ : HoldsInput I s₂.mem := in₁.congr fun a ha => k₂ a (by omega) (by omega)
  let l (k : ℕ) : ℤ := if hk : k < I.m then I.lower ⟨k, hk⟩ else 0
  let u (k : ℕ) : ℤ := if hk : k < I.m then I.upper ⟨k, hk⟩ else 0
  obtain ⟨safe₃, T₃⟩ := linksProg_spec (src := 4 + 3 * M) (dst := P.links)
    (into := P.recs + 3 * M) (start := P.recs + 3 * (M + I.m * I.n)) (n := I.n) (m := I.m)
    (W := I.maxAbs) (l := l) (u := u) w₂ (by omega) (by omega) (hw.of_le (by omega))
    (hw.of_le (by omega))
    (fun k hk => by
      simp only [l, dite_eq_left hk]
      exact ⟨in₂.lower ⟨k, hk⟩, I.natAbs_lower_le _⟩)
    (fun k hk => by
      simp only [u, dite_eq_left hk]
      exact ⟨in₂.upper ⟨k, hk⟩, I.natAbs_upper_le _⟩) hW
  obtain ⟨_, s₃, -, e₃, T₃, m₃, ⟨f₃, q₃⟩⟩ := T₃.exists_eq
  have k₃ (a : ℕ) (ha : a < P.links) : s₃.mem a = s₂.mem a :=
    m₃.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  have in₃ : HoldsInput I s₃.mem := in₂.congr fun a ha => k₃ a (by omega)
  have high (a : ℕ) (h : P.pot ≤ a) (h' : a < P.links) : s₃.mem a = 0 := by
    rw [k₃ a h', k₂ a (by omega) (by omega), k₁ a (by omega) (by omega), hzero (by omega)]
  obtain ⟨safe₄, T₄⟩ := marksProg_spec (w := w) (s := s₃) (src := 4 + 3 * M) (ends := P.ends)
    (todo := P.todo) (n := I.n) (m := I.m) (by omega) (by omega) (by omega) h1
    (fun q hq => high _ (by omega) (by omega))
    (fun k hk => (in₃.tgt ⟨k, hk⟩).trans_lt (I.tgt ⟨k, hk⟩).isLt)
  obtain ⟨_, s₄, -, e₄, T₄, m₄, ⟨f₄, q₄, q₅⟩⟩ := T₄.exists_eq
  have k₄ (a : ℕ) (ha : a < s.frontier) (h : a < P.ends ∨ P.stack ≤ a) :
      s₄.mem a = s₃.mem a := m₄.2 a (by omega) (by rw [Set.mem_Ico]; omega)
  refine ⟨?_, ?_⟩
  · dsimp only [layoutSafe, x]
    rw [show (Memory.spec 0).clientState s (recordsProg ⟨base, I.n, I.m, M⟩) = s₁ from e₁,
      show (Memory.spec 0).clientState s₁ (lowersProg (lowersArgs ⟨base, I.n, I.m, M⟩)) = s₂ from
        e₂,
      show (Memory.spec 0).clientState s₂ (linksProg (linksArgs ⟨base, I.n, I.m, M⟩)) = s₃ from e₃]
    exact ⟨hw, safe₁, safe₂, safe₃, safe₄⟩
  unfold layoutProg
  have mono {p : Memory.Prog Unit} {a b : Memory.State} {c lo hi : ℕ}
      {u : Unit} (T : Memory.FramedTriple w a p c (Set.Ico lo hi) fun r t => r = u ∧ t = b)
      (h : P.recs ≤ lo) : Memory.FramedTriple w a p c (Set.Ici P.recs) fun _ t => t = b :=
    (T.frame_mono fun y hy => h.trans hy.1).mono le_rfl fun _ _ h => h.2
  refine Memory.FramedTriple.mono (c := (6 * M + 6 * (I.m * I.n) + 2 * I.m) +
    (6 * I.m + (11 * I.m + 3 * I.m))) ?_ (by omega) fun _ _ => id
  refine .bind_same ((mono T₁ le_rfl).mono le_rfl fun _ t ht => ?_)
  rw [ht]
  refine .bind_same ((mono T₂ (by omega)).mono le_rfl fun _ t ht => ?_)
  rw [ht]
  refine .bind_same ((mono T₃ (by omega)).mono le_rfl fun _ t ht => ?_)
  rw [ht]
  refine (mono T₄ (by omega)).mono le_rfl fun _ t ht => ?_
  rw [ht]
  have hlen : (I.tables.records I.net).length = M + 2 * (I.m * I.n) := by
    simp [STNU.Tables.records, SparseInstance.tables, STNU.Tables.init, List.length_flatMap]
    omega
  refine ⟨by omega, holdsRound_of_words I (hrecs.congr fun a _ ha => ?_) (fun k => ?_) (fun p => ?_)
    (fun q => ?_) (fun q => ?_) (fun k => q₅ k k.isLt) fun k i => ?_⟩
  · rw [List.length_map, hlen] at ha
    rw [k₄ _ (by omega) (by omega), k₃ _ (by omega), k₂ _ (by omega) (by omega)]
  · obtain ⟨c₀, c₁, c₂⟩ := q₂ k k.isLt
    simp only [k₄ _ (show P.lowers + 3 * k + 2 < _ by omega) (by omega),
      k₄ _ (show P.lowers + 3 * k + 1 < _ by omega) (by omega),
      k₄ _ (show P.lowers + 3 * k < _ by omega) (by omega),
      k₃ _ (show P.lowers + 3 * k + 2 < _ by omega), k₃ _ (show P.lowers + 3 * k + 1 < _ by omega),
      k₃ _ (show P.lowers + 3 * k < _ by omega)]
    exact ⟨c₀.trans (in₁.act k), c₁.trans (in₁.tgt k), c₂.trans (in₁.lower k)⟩
  · rw [k₄ _ (by omega) (by omega), high _ (by omega) (by omega)]
  · rw [k₄ _ (by omega) (by omega), high _ (by omega) (by omega)]
  · rw [q₄ q q.isLt]
    refine ⟨fun h j hj => h j j.isLt ?_, fun h k hk hkq => h ⟨k, hk⟩ (Fin.ext ?_)⟩
    · rw [in₃.tgt j, hj]
    · rw [← hkq, in₃.tgt ⟨k, hk⟩]
  · rw [k₄ _ (by omega) (by omega), q₃ k k.isLt i, in₂.act k, in₂.tgt k]
    simp only [l, u, dite_eq_left k.isLt]
    rfl

end Cslib.Algorithms.WordRAM.TemporalNetworks
