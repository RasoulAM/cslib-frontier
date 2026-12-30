/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec
public import CslibFrontier.Computability.PRAM.Tables
import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.JobStage

/-!
# Stages that fill tables from tables

Many synchronous programs are sequences of stages in which every processor computes one
word from a few table lookups and stores it in its own cell. This file separates what
such a stage computes from how the machine runs it.

`TableTerm ι` is a term over tables named by `ι`: constants, lookups, binary operations,
comparisons and conditionals. `TableTerm.den ρ t` is its value in the view `ρ`, which
gives the entries `ρ a x` of every table. The value mentions no memory.

A fill assigns every entry of one table, entry `x` receiving the value of a term in the
view before the stage. One stage performs fills of different tables, with one processor
per entry (`Tables.fillStage`), and `stageView ρ fs` is the view after it. What a
sequence of such stages computes is a statement about views alone (`stagesView`); the
machine is needed once, in `Tables.stages_spec`.

## Main definitions

* `Cslib.PRAM.TableTerm` with `den`, `compile`, `Safe`, `steps`, `registers`.
* `Cslib.PRAM.Fill`, `Cslib.PRAM.stageView`, `Cslib.PRAM.stagesView`: fills and the
  views after one stage and after a sequence of stages.
* `Cslib.PRAM.StageSafe`, `Cslib.PRAM.StagesSafe`: the fills of a stage, and of every
  stage of a sequence, can be run.
* `Cslib.PRAM.Tables.fillStage`, `Cslib.PRAM.Tables.stages`: the stage of a list of
  fills and the program of a sequence of them.

## Main results

* `Cslib.PRAM.Tables.Holds.evaluates`: a safe term evaluates to its value.
* `Cslib.PRAM.Tables.fillStage_spec`: a stage of fills computes its view under either
  write rule in at most `steps + 3` steps, where `steps` bounds each term.
* `Cslib.PRAM.Tables.stages_spec`: a sequence of stages computes its view.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits BinOp)

variable {M w P : ℕ}

/-- Terms over tables named by `ι`. -/
inductive TableTerm (ι : Type*) where
  /-- A constant. -/
  | lit (n : ℕ)
  /-- The entry of table `a` at the index `i`. -/
  | get (a : ι) (i : TableTerm ι)
  /-- A binary operation of the machine. -/
  | bin (op : BinOp) (s t : TableTerm ι)
  /-- One if `s < t`, else zero. -/
  | lt (s t : TableTerm ι)
  /-- One if `s = t`, else zero. -/
  | eq (s t : TableTerm ι)
  /-- `s` if `c` is not zero, else `t`. -/
  | ite (c s t : TableTerm ι)

variable {ι : Type*} {len : ι → ℕ}

namespace TableTerm

/-- The value of a term when table `a` holds `ρ a x` at index `x`. A lookup outside a
table returns whatever `ρ` has there; `Safe` excludes it. -/
@[expose] def den (ρ : ι → ℕ → ℕ) : TableTerm ι → ℕ
  | lit n => n
  | get a i => ρ a (den ρ i)
  | bin op s t => op.eval (den ρ s) (den ρ t)
  | lt s t => if den ρ s < den ρ t then 1 else 0
  | eq s t => if den ρ s = den ρ t then 1 else 0
  | ite c s t => if den ρ c = 0 then den ρ t else den ρ s

/-- Compile a lookup at a literal index to a fixed address. Only dynamic
indices need an addition at run time. -/
def compile (base : ι → ℕ) : TableTerm ι → Expr
  | lit n => .literal n
  | get a i => match i with
    | lit j => .load (.literal (base a + j))
    | _ => .readIndexed (base a) (compile base i)
  | bin op s t => .bin op (compile base s) (compile base t)
  | lt s t => .less (compile base s) (compile base t)
  | eq s t => .equal (compile base s) (compile base t)
  | ite c s t => .select (compile base c) (compile base s) (compile base t)

/-- Every lookup that is performed is inside its table, and every constant, every result
of a binary operation and the result one of an equality test fit a word. Only the
selected arm of a conditional is checked. -/
@[expose] def Safe (len : ι → ℕ) (w : ℕ) (ρ : ι → ℕ → ℕ) : TableTerm ι → Prop
  | lit n => Fits w n
  | get a i => Safe len w ρ i ∧ den ρ i < len a
  | bin op s t => Safe len w ρ s ∧ Safe len w ρ t ∧ Fits w (op.eval (den ρ s) (den ρ t))
  | lt s t => Safe len w ρ s ∧ Safe len w ρ t
  | eq s t => Safe len w ρ s ∧ Safe len w ρ t ∧ Fits w 1
  | ite c s t => Safe len w ρ c ∧ if den ρ c = 0 then Safe len w ρ t else Safe len w ρ s

/-- A bound on the instructions of the compiled term. -/
@[expose] def steps : TableTerm ι → ℕ
  | lit _ => 1
  | get _ i => match i with
    | lit _ => 2
    | _ => steps i + 3
  | bin _ s t => steps s + steps t + 1
  | lt s t => steps s + steps t + 1
  | eq s t => steps s + steps t + 1
  | ite c s t => steps c + 1 + max (steps s) (steps t)

/-- A bound on the local words of the compiled term. -/
@[expose] def registers : TableTerm ι → ℕ
  | lit _ => 1
  | get _ i => max (registers i) 2
  | bin _ s t => max (registers s) (registers t + 1)
  | lt s t => max (registers s) (registers t + 1)
  | eq s t => max (registers s) (registers t + 1)
  | ite c s t => max (registers c) (max (registers s) (registers t))

end TableTerm

/-- A fill: a table and a term for each of its entries. -/
structure Fill (len : ι → ℕ) where
  /-- The table that is filled. -/
  table : ι
  /-- The term whose value entry `x` receives. -/
  term : Fin (len table) → TableTerm ι

open Classical in
/-- The view after a stage that performs the fills `fs` in the view `ρ`: the entries of
a filled table hold the values of its terms in `ρ`, and everything else is as in `ρ`.
The first fill of a table counts. -/
@[expose] noncomputable def stageView (ρ : ι → ℕ → ℕ) : List (Fill len) → ι → ℕ → ℕ
  | [] => ρ
  | f :: fs => fun b x =>
    if h : b = f.table ∧ x < len f.table then (f.term ⟨x, h.2⟩).den ρ else stageView ρ fs b x

/-- A table that no fill names is unchanged. -/
theorem stageView_of_forall_ne (ρ : ι → ℕ → ℕ) {fs : List (Fill len)} {b : ι}
    (h : ∀ f ∈ fs, f.table ≠ b) : stageView ρ fs b = ρ b := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    funext x
    have hne : ¬(b = f.table ∧ x < len f.table) := fun hb => h f List.mem_cons_self hb.1.symm
    simp only [stageView, hne, ↓reduceDIte, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- A filled entry holds the value of its term. -/
theorem stageView_of_mem (ρ : ι → ℕ → ℕ) {fs : List (Fill len)}
    (apart : (fs.map Fill.table).Nodup) {f : Fill len} (hf : f ∈ fs) (x : Fin (len f.table)) :
    stageView ρ fs f.table x = (f.term x).den ρ := by
  induction fs with
  | nil => exact absurd hf List.not_mem_nil
  | cons g fs ih =>
    obtain ⟨hg, apart⟩ := List.nodup_cons.1 apart
    rcases List.mem_cons.1 hf with rfl | hf
    · simp only [stageView, x.isLt, and_self, ↓reduceDIte, Fin.eta]
    · have hne : ¬(f.table = g.table ∧ x.val < len g.table) := fun hb =>
        hg (hb.1 ▸ List.mem_map_of_mem hf)
      simp only [stageView, hne, ↓reduceDIte, ih apart hf]

/-- The fills `fs` can be run as one stage in the view `ρ`: they are of different tables
with at most `L` entries in all, and their terms are safe in `ρ` and within the bounds. -/
structure StageSafe (w L steps registers : ℕ) (ρ : ι → ℕ → ℕ) (fs : List (Fill len)) :
    Prop where
  /-- The fills are of different tables. -/
  apart : (fs.map Fill.table).Nodup
  /-- The filled tables have at most `L` entries in all. -/
  count : (fs.map fun f => len f.table).sum ≤ L
  /-- Every term is safe in the view. -/
  safe : ∀ f ∈ fs, ∀ x, (f.term x).Safe len w ρ
  /-- Every term is within the bound on instructions. -/
  steps_le : ∀ f ∈ fs, ∀ x, (f.term x).steps ≤ steps
  /-- Every term is within the bound on local words. -/
  registers_le : ∀ f ∈ fs, ∀ x, (f.term x).registers ≤ registers

/-- The view after a sequence of stages. -/
@[expose] noncomputable def stagesView (ρ : ι → ℕ → ℕ) :
    List (List (Fill len)) → ι → ℕ → ℕ :=
  List.foldl stageView ρ

/-- Every stage of the sequence can be run in the view it starts in. -/
@[expose] def StagesSafe (w L steps registers : ℕ) (ρ : ι → ℕ → ℕ) :
    List (List (Fill len)) → Prop
  | [] => True
  | fs :: l => StageSafe w L steps registers ρ fs ∧
      StagesSafe w L steps registers (stageView ρ fs) l

/-- The view after two sequences of stages run one after the other. -/
theorem stagesView_append (ρ : ι → ℕ → ℕ) (l₁ l₂ : List (List (Fill len))) :
    stagesView ρ (l₁ ++ l₂) = stagesView (stagesView ρ l₁) l₂ :=
  List.foldl_append

/-- Two sequences of stages can be run one after the other when the first can be run and
the second can be run in the view the first leaves. -/
theorem stagesSafe_append {L steps registers : ℕ} {ρ : ι → ℕ → ℕ}
    {l₁ l₂ : List (List (Fill len))} :
    StagesSafe w L steps registers ρ (l₁ ++ l₂) ↔ StagesSafe w L steps registers ρ l₁ ∧
      StagesSafe w L steps registers (stagesView ρ l₁) l₂ := by
  induction l₁ generalizing ρ with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons fs l ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

namespace Tables

variable {T : Tables len M}

/-- **A safe term evaluates to its value** on every memory that holds the tables. -/
theorem Holds.evaluates {ρ : ι → ℕ → ℕ} {memory : Memory M w} (holds : T.Holds ρ memory)
    (width : M ≤ 2 ^ w) {t : TableTerm ι} (safe : t.Safe len w ρ) :
    Evaluates memory (t.compile fun a => (T.block a).base) (t.den ρ) t.steps t.registers := by
  induction t with
  | lit n => exact Evaluates.literal memory safe
  | get a i ih =>
    let j : Fin (len a) := ⟨i.den ρ, safe.2⟩
    have fit := Fin.val_lt_of_le ((T.block a).cell j) width
    rw [TableTerm.den, ← holds a j]
    have h := (ih safe.1).readIndexed (addr := (T.block a).cell j) rfl fit
    cases i with
    | lit k => exact (Evaluates.readAt _ _ fit).mono le_rfl (le_max_left ..)
    | _ => exact h
  | bin op s t ihs iht => exact (ihs safe.1).bin (iht safe.2.1) safe.2.2
  | lt s t ihs iht => exact (ihs safe.1).less (iht safe.2)
  | eq s t ihs iht => exact (ihs safe.1).equal (iht safe.2.1) safe.2.2
  | ite c s t ihc ihs iht =>
    refine (ihc safe.1).select ?_
    have hsafe := safe.2
    by_cases hc : c.den ρ = 0
    · simp only [TableTerm.den, hc, ↓reduceIte] at hsafe ⊢
      exact (iht hsafe).mono (le_max_right _ _) (le_max_right _ _)
    · simp only [TableTerm.den, hc, ↓reduceIte] at hsafe ⊢
      exact (ihs hsafe).mono (le_max_left _ _) (le_max_left _ _)

variable (T)

/-- The stage that performs the fills `fs`: one processor for each entry stores the value
of the entry's term in the entry's cell. -/
def fillStage (fs : List (Fill len)) : Stage P :=
  stageOf ((fs.sigma fun f => List.finRange (len f.table)).map fun j =>
    .store (.literal ((T.block j.fst.table).cell j.snd).val)
      ((j.fst.term j.snd).compile fun a => (T.block a).base))

/-- **A stage of fills computes its view.** If the memory holds the view `ρ` and the
fills can be run in `ρ` by `L ≤ P` processors, then afterwards the memory holds the view
of the stage, and only cells of the filled tables have changed. The stage takes at most
`steps + 3` steps, where `steps` bounds each term. -/
theorem fillStage_spec (fs : List (Fill len)) {L steps registers : ℕ} (lanes : L ≤ P)
    {memory : Memory M w} (width : M ≤ 2 ^ w) {ρ : ι → ℕ → ℕ} (holds : T.Holds ρ memory)
    (safe : StageSafe w L steps registers ρ fs) (rule : WriteRule) :
    (Program.stage (T.fillStage fs) : Program P).FramedSpec rule memory
      (⋃ f ∈ fs, Set.range (T.block f.table).cell)
      ⟨steps + 3, 1 + L * (steps + 2), M + L * (registers + 1)⟩
      (T.Holds (stageView ρ fs)) := by
  have hlen : (fs.sigma fun f => List.finRange (len f.table)).length =
      (fs.map fun f => len f.table).sum := by
    simp [List.sigma, List.length_flatMap]
  have h := storeStage_spec (P := P) (t := steps + 2) (r := registers + 1) (rule := rule)
    (memory := memory) (written := ⋃ f ∈ fs, Set.range (T.block f.table).cell)
    (fs.sigma fun f => List.finRange (len f.table))
    (fun j => .store (.literal ((T.block j.fst.table).cell j.snd).val)
      ((j.fst.term j.snd).compile fun a => (T.block a).base))
    (hlen.le.trans safe.count) lanes
    (List.Nodup.sigma (List.Nodup.of_map _ safe.apart) fun _ => List.nodup_finRange _)
    (fun j _ => (T.block j.fst.table).cell j.snd) (fun j _ => (j.fst.term j.snd).den ρ)
    ?_ ?_ ?_
  · refine h.withFrame.mono subset_rfl ⟨(Nat.add_comm 1 (steps + 2)).le, le_rfl, le_rfl⟩ ?_
    rintro m ⟨hmod, hpost⟩ a x
    by_cases hex : ∃ f ∈ fs, f.table = a
    · obtain ⟨f, hf, rfl⟩ := hex
      rw [stageView_of_mem ρ safe.apart hf x]
      exact hpost ⟨f, x⟩ (List.mem_sigma.2 ⟨hf, List.mem_finRange x⟩)
    · rw [stageView_of_forall_ne ρ fun f hf hfa => hex ⟨f, hf, hfa⟩, ← holds a x, hmod]
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro f hf ⟨y, hy⟩
      exact hex ⟨f, hf, (T.cell_eq_iff.1 hy).1⟩
  · rintro ⟨f, x⟩ hj
    have hf := (List.mem_sigma.1 hj).1
    simpa only [Fin.ext_iff, Nat.add_comm 1 steps, max_eq_right (Nat.le_add_left 1 registers)]
      using (Evaluates.literal memory (Fin.val_lt_of_le ((T.block f.table).cell x) width)).store
        ((holds.evaluates width (safe.safe f hf x)).mono (safe.steps_le f hf x)
          (safe.registers_le f hf x)) (Fin.isLt _)
  · rintro ⟨f, x⟩ hj ⟨g, y⟩ hk h
    obtain ⟨hab, hxy⟩ := T.cell_eq_iff.1 h
    obtain rfl := List.inj_on_of_nodup_map safe.apart (List.mem_sigma.1 hj).1
      (List.mem_sigma.1 hk).1 hab
    obtain rfl : x = y := Fin.ext hxy
    rfl
  · exact fun ⟨f, x⟩ hj => Set.mem_iUnion₂.2 ⟨f, (List.mem_sigma.1 hj).1, x, rfl⟩

/-- The program of a sequence of stages of fills. -/
def stages : List (List (Fill len)) → Program P
  | [] => .skip
  | fs :: l => (Program.stage (T.fillStage fs)).seq (stages l)

/-- **A sequence of stages computes its view.** If the memory holds the view `ρ` and the
stages can be run from `ρ` on, the program runs, the memory then holds the view of the
sequence, and only cells of the filled tables have changed. -/
theorem stages_spec (l : List (List (Fill len))) {L steps registers : ℕ} (lanes : L ≤ P)
    {memory : Memory M w} (width : M ≤ 2 ^ w) {ρ : ι → ℕ → ℕ} (holds : T.Holds ρ memory)
    (safe : StagesSafe w L steps registers ρ l) (rule : WriteRule) :
    (T.stages l : Program P).FramedSpec rule memory
      (⋃ fs ∈ l, ⋃ f ∈ fs, Set.range (T.block f.table).cell)
      ⟨l.length * (steps + 3), l.length * (1 + L * (steps + 2)), M + L * (registers + 1)⟩
      (T.Holds (stagesView ρ l)) := by
  induction l generalizing ρ memory with
  | nil =>
    exact ⟨_, Program.run_skip _ _, Modifies.refl _ _,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩, holds⟩
  | cons fs l ih =>
    refine ((T.fillStage_spec fs lanes width holds safe.1 rule).seq
      fun _ state => ih state safe.2).mono ?_ ?_ fun _ h => h
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, subset_rfl]
    · simp [Usage.le_iff, Nat.succ_mul]
      omega

end Tables

end Cslib.PRAM
