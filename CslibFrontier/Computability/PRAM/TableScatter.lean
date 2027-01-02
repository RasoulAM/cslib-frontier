/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableStage
import CslibFrontier.Computability.PRAM.GuardedScatter

/-!
# Parallel batches of guarded table assignments

A batch may leave holes or use more processors than the length of its output table.
It computes its guard, destination index and value from the same snapshot as all
other batches in the stage. A false guard needs no valid destination.

* `Batch.Step` specifies a simultaneous update on views, including the unchanged cells.
* `Tables.batches_spec` compiles a sequence of updates to a framed machine program.
-/

public section

namespace Cslib.PRAM

/-- A conditional store with a computed index. -/
structure TableStore (ι : Type*) where
  /-- A nonzero value enables the write. -/
  test : TableTerm ι
  /-- Index within the target table. -/
  index : TableTerm ι
  /-- Word to store. -/
  data : TableTerm ι

/-- The processors assigned to one table in a stage. -/
structure Batch (ι : Type*) where
  /-- Target of all stores in the batch. -/
  table : ι
  /-- Number of processors, including any that turn out to be inactive. -/
  count : ℕ
  /-- The store instruction of each processor. -/
  job : Fin count → TableStore ι

variable {ι : Type*} {len : ι → ℕ} {M P w L t r : ℕ} {ρ σ τ : ι → ℕ → ℕ}

/-- A positive literal allows the compiler to omit the branch. -/
@[expose] def TableTerm.unconditional : TableTerm ι → Bool
  | .lit (_ + 1) => true
  | _ => false

/-- Extra instructions beyond loading a literal address. -/
@[expose] def TableTerm.offsetSteps (e : TableTerm ι) : ℕ :=
  match e with
  | .lit _ => 0
  | _ => e.steps + 1

/-- Lane budget beyond one address literal and one store. For a full table
assignment only the data expression contributes to the time bound. -/
@[expose] def TableStore.Bounded (e : TableStore ι) (t r : ℕ) : Prop :=
  (if e.test.unconditional then 0 else e.test.steps + 1) +
    e.index.offsetSteps + e.data.steps ≤ t ∧
    e.test.registers ≤ r ∧ e.index.registers ≤ r ∧ e.data.registers ≤ r

namespace Batch

/-- A processor with a nonzero test writes a word. -/
@[expose] def Active (b : Batch ι) (ρ : ι → ℕ → ℕ) (i : Fin b.count) : Prop :=
  (b.job i).test.den ρ ≠ 0

/-- Correctness of the proposed output of one batch on the initial view `ρ`. -/
structure Effect (len : ι → ℕ) (w t r : ℕ) (ρ : ι → ℕ → ℕ) (b : Batch ι)
    (out : ℕ → ℕ) : Prop where
  /-- Only a test that the compiler emits must be safe. -/
  test : ∀ i, (b.job i).test.unconditional = false → (b.job i).test.Safe len w ρ
  /-- Only an active lane needs to compute an index and value. -/
  store : ∀ i, b.Active ρ i → (b.job i).index.Safe len w ρ ∧
    (b.job i).index.den ρ < len b.table ∧ (b.job i).data.Safe len w ρ
  /-- The test, index and value fit a shared lane budget. -/
  bound : ∀ i, (b.job i).Bounded t r
  /-- No collisions on the selected indices. -/
  exclusive : ∀ i j, b.Active ρ i → b.Active ρ j →
    (b.job i).index.den ρ = (b.job j).index.den ρ → i = j
  /-- Values of the selected cells. -/
  hit : ∀ i, b.Active ρ i → out ((b.job i).index.den ρ) = (b.job i).data.den ρ
  /-- All other entries of this table keep their values. -/
  miss : ∀ x < len b.table, (∀ i, b.Active ρ i → (b.job i).index.den ρ ≠ x) →
    out x = ρ b.table x

/-- One simultaneous step using at most `L` lanes. -/
structure Step (len : ι → ℕ) (w L t r : ℕ) (ρ : ι → ℕ → ℕ) (bs : List (Batch ι))
    (σ : ι → ℕ → ℕ) : Prop where
  /-- Distinct batches target distinct tables. -/
  apart : (bs.map Batch.table).Nodup
  /-- Space for all processors. -/
  count : (bs.map Batch.count).sum ≤ L
  /-- Effects of all batches. -/
  writes : ∀ b ∈ bs, b.Effect len w t r ρ (σ b.table)
  /-- No other table changes. -/
  frame : ∀ a, a ∉ bs.map Batch.table → σ a = ρ a

/-- Successive snapshots witnessing an execution. -/
inductive Run (len : ι → ℕ) (w L t r : ℕ) :
    (ι → ℕ → ℕ) → List (List (Batch ι)) → (ι → ℕ → ℕ) → Prop where
  /-- The empty sequence leaves the view unchanged. -/
  | nil (ρ : ι → ℕ → ℕ) : Run len w L t r ρ [] ρ
  /-- One step followed by the rest of the execution. -/
  | cons {ρ σ τ : ι → ℕ → ℕ} {bs l : _} : Step len w L t r ρ bs σ → Run len w L t r σ l τ →
      Run len w L t r ρ (bs :: l) τ

/-- Concatenate two traces. -/
theorem Run.append {x y} (h : Run len w L t r ρ x σ) (k : Run len w L t r σ y τ) :
    Run len w L t r ρ (x ++ y) τ := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

/-- All lanes in a stage, identified by their batch and index. -/
private def jobs (bs : List (Batch ι)) : List ((b : Batch ι) × Fin b.count) :=
  bs.sigma fun b => List.finRange b.count

variable {bs : List (Batch ι)}

private theorem member (i : Fin (jobs bs).length) :
    ((jobs bs).get i).fst ∈ bs :=
  (List.mem_sigma.1 ((jobs bs).get_mem i)).1

private theorem job_exists {b : Batch ι} (hb : b ∈ bs) (j : Fin b.count) :
    ∃ i, (jobs bs).get i = ⟨b, j⟩ :=
  List.mem_iff_get.1 (List.mem_sigma.2 ⟨hb, List.mem_finRange j⟩)

private theorem Step.length (h : Step len w L t r ρ bs σ) : (jobs bs).length ≤ L := by
  simpa [jobs, List.sigma, List.length_flatMap] using h.count

private theorem Step.unique (h : Step len w L t r ρ bs σ)
    {i j : Fin (jobs bs).length}
    (hi : ((jobs bs).get i).fst.Active ρ ((jobs bs).get i).snd)
    (hj : ((jobs bs).get j).fst.Active ρ ((jobs bs).get j).snd)
    (eq : ((jobs bs).get i).fst.table = ((jobs bs).get j).fst.table ∧
      (((jobs bs).get i).fst.job ((jobs bs).get i).snd).index.den ρ =
        (((jobs bs).get j).fst.job ((jobs bs).get j).snd).index.den ρ) :
    i = j := by
  have nodup : (jobs bs).Nodup :=
    List.Nodup.sigma (List.Nodup.of_map _ h.apart) fun _ => List.nodup_finRange _
  apply nodup.get_inj_iff.mp
  have bi := member i
  have bj := member j
  generalize (jobs bs).get i = p, (jobs bs).get j = q at *
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  obtain rfl : a = b := List.inj_on_of_nodup_map h.apart bi bj eq.1
  obtain rfl : x = y := (h.writes a bi).exclusive x y hi hj eq.2
  rfl

-- Keep one closure per batch in the generated program. Only the proof
-- enumerates the complete list of (batch, index) pairs.
private def dispatch (code : (b : Batch ι) → Fin b.count → Lane) : List (Batch ι) → ℕ → Lane
  | [], _ => .idle
  | b :: bs, i => if h : i < b.count then code b ⟨i, h⟩ else dispatch code bs (i - b.count)

private theorem dispatch_eq (code : (b : Batch ι) → Fin b.count → Lane)
    (bs : List (Batch ι)) :
    (⟨fun i => dispatch code bs i⟩ : Stage P) =
      Stage.prefix P (fun i => code ((jobs bs).get i).fst ((jobs bs).get i).snd) := by
  have lookup (i : ℕ) :
      dispatch code bs i = ((jobs bs)[i]?.map (fun p => code p.1 p.2)).getD .idle := by
    induction bs generalizing i with
    | nil => simp [dispatch, jobs, List.sigma]
    | cons b bs ih =>
      have h : jobs (b :: bs) = (List.finRange b.count).map (Sigma.mk b) ++ jobs bs := rfl
      rw [dispatch, h]
      split
      · rename_i lt
        rw [List.getElem?_append_left (by simpa using lt)]
        simp [lt]
      · rename_i le
        rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt le)]
        simp [ih]
  unfold Stage.prefix
  apply congrArg Stage.mk
  funext i
  rw [lookup]
  split
  · rename_i lt
    simp [lt]
  · rename_i le
    simp [List.getElem?_eq_none (Nat.le_of_not_gt le)]

end Batch

namespace Tables

open Batch

variable {bs : List (Batch ι)} {memory : Memory M w} {T : Tables len M}

/-- All rows of the tables that the batch list may write. -/
def targets (T : Tables len M) (bs : List (Batch ι)) : Set (Fin M) :=
  ⋃ b ∈ bs, Set.range (T.block b.table).cell

theorem targets_subset {U : Set (Fin M)}
    (within : ∀ b ∈ bs, Set.range (T.block b.table).cell ⊆ U) : T.targets bs ⊆ U :=
  Set.iUnion₂_subset within

private def address (base : ι → ℕ) (a : ι) (e : TableTerm ι) : Expr :=
  match e with
  | .lit x => .literal (base a + x)
  | _ => .bin .add (.literal (base a)) (e.compile base)

private def laneCode (T : Tables len M) (b : Batch ι) (i : Fin b.count) : Lane :=
  let base := fun a => (T.block a).base
  let job := b.job i
  let store := Lane.store (address base b.table job.index) (job.data.compile base)
  if job.test.unconditional then store else .branch (job.test.compile base) store .idle

/-- Scatter into the target tables, with literal addresses and unconditional
stores for fills. The batch counts determine each processor's assignment. -/
def scatter (T : Tables len M) (bs : List (Batch ι)) : Stage P :=
  ⟨fun i => dispatch T.laneCode bs i⟩

private def dest (T : Tables len M) (h : Step len w L t r ρ bs σ)
    (i : Fin (jobs bs).length)
    (hi : ((jobs bs).get i).fst.Active ρ ((jobs bs).get i).snd) : Fin M :=
  let j := (jobs bs).get i
  (T.block j.fst.table).cell
    ⟨(j.fst.job j.snd).index.den ρ, ((h.writes j.fst (member i)).store j.snd hi).2.1⟩

private theorem scatter_post (holds : T.Holds ρ memory) (h : Step len w L t r ρ bs σ)
    {after : Memory M w} (frame : Modifies {a | ∃ i hi, T.dest h i hi = a} memory after)
    (values : ∀ i hi, (after (T.dest h i hi)).val =
      (((jobs bs).get i).fst.job ((jobs bs).get i).snd).data.den ρ) :
    T.Holds σ after := by
  intro a x
  by_cases hw : ∃ i hi, T.dest h i hi = (T.block a).cell x
  · obtain ⟨i, hi, eq⟩ := hw
    rw [← eq, values]
    obtain ⟨rfl, ind⟩ := T.cell_eq_iff.1 eq
    exact ((congrArg (σ _) ind.symm).trans
      ((h.writes _ (member i)).hit _ hi)).symm
  rw [frame hw, holds]
  symm
  by_cases ha : a ∈ bs.map Batch.table
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    apply (h.writes b hb).miss _ x.isLt
    intro j hj eq
    obtain ⟨i, hi⟩ := job_exists hb j
    apply hw
    refine ⟨i, by rw [hi]; exact hj, T.cell_eq_iff.2 ?_⟩
    change ((jobs bs).get i).fst.table = _ ∧
      (((jobs bs).get i).fst.job ((jobs bs).get i).snd).index.den ρ = _
    rw [hi]
    exact ⟨rfl, eq⟩
  rw [h.frame a ha]

/-- All and only active stores execute, under either write rule. -/
theorem scatter_spec (lanes : L ≤ P) (width : M ≤ 2 ^ w) (holds : T.Holds ρ memory)
    (h : Step len w L t r ρ bs σ) (rule : WriteRule) :
    (Program.stage (T.scatter bs) : Program P).FramedSpec rule memory (T.targets bs)
      ⟨t + 3, 1 + L * (t + 2), M + L * (r + 1)⟩ (T.Holds σ) := by
  rw [scatter, dispatch_eq]
  let base := fun a => (T.block a).base
  let lane := fun (i : Fin (jobs bs).length) => ((jobs bs).get i).fst.job ((jobs bs).get i).snd
  have bound (i) : (lane i).Bounded t r := (h.writes _ (member i)).bound _
  refine (scatterIf_spec_of_cost (mem := memory) (dest := T.dest h)
    (guard := fun i => (lane i).test.compile base)
    (address := fun i => address base ((jobs bs).get i).fst.table (lane i).index)
    (value := fun i => (lane i).data.compile base)
    (always := fun i => (lane i).test.unconditional) ?_
    (data := fun i => (lane i).data.den ρ)
    (written := {a | ∃ i hi, T.dest h i hi = a})
    (t := fun i => (lane i).test.steps) (s := fun i => (lane i).index.offsetSteps + 1)
    (d := fun i => (lane i).data.steps) (r := r) (u := r + 1) (v := r) (k := t + 2)
    (h.length.trans lanes) ?_ ?_ ?_ ?_ (fun i hi => ⟨i, hi, rfl⟩)
    (fun _ _ hi hj eq => h.unique hi hj (T.cell_eq_iff.1 eq)) rule).withFrame.mono ?_ ?_ ?_
  · intro i hi
    change (lane i).test.den ρ ≠ 0
    unfold TableTerm.unconditional at hi
    split at hi
    · rename_i eq
      rw [eq]
      exact Nat.succ_ne_zero _
    · contradiction
  · intro i dyn
    have safe := (h.writes _ (member i)).test ((jobs bs).get i).snd dyn
    exact ⟨_, (holds.evaluates width safe).mono le_rfl (bound i).2.1, Iff.rfl⟩
  · intro i hi
    have fits := Fin.val_lt_of_le (T.dest h i hi) width
    unfold address
    split
    · rename_i x eq
      have he : (T.dest h i hi).val = (T.block ((jobs bs).get i).fst.table).base + x := by
        change _ + (lane i).index.den ρ = _
        rw [eq]
        rfl
      rw [← he]
      exact (Evaluates.literal memory fits).mono (by omega) (by omega)
    · rename_i dyn
      have safe := ((h.writes _ (member i)).store _ hi).1
      have base : WordRAM.Fits w (T.block ((jobs bs).get i).fst.table).base :=
        lt_of_le_of_lt (Nat.le_add_right _ _) fits
      have steps : (lane i).index.offsetSteps = (lane i).index.steps + 1 := by
        unfold TableTerm.offsetSteps
        split
        · rename_i x eq
          exact (dyn x eq).elim
        · rfl
      rw [steps]
      exact ((Evaluates.literal memory base).bin (op := .add)
        ((holds.evaluates width safe).mono le_rfl (bound i).2.2.1) fits).mono
          (by rw [Nat.add_comm 1]) (by omega)
  · intro i hi
    have safe := ((h.writes _ (member i)).store _ hi).2.2
    exact (holds.evaluates width safe).mono le_rfl (bound i).2.2.2
  · intro i
    have := (bound i).1
    omega
  · rintro _ ⟨i, hi, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨_, member i, _, rfl⟩
  · exact ⟨by dsimp; omega, Nat.add_le_add_left (Nat.mul_le_mul h.length le_rfl) _,
      Nat.add_le_add_left (Nat.mul_le_mul h.length (by omega)) _⟩
  · exact fun _ post => scatter_post holds h post.1 post.2

/-- Compile a sequence of simultaneous updates. -/
def batches (T : Tables len M) : List (List (Batch ι)) → Program P
  | [] => .skip
  | bs :: l => (Program.stage (T.scatter bs)).seq (batches T l)

/-- **Execution of a trace on tables**, with a common bound per barrier. -/
theorem batches_spec {l} {k : ℕ} (lanes : L ≤ P) (width : M ≤ 2 ^ w) (holds : T.Holds ρ memory)
    (h : Run len w L t r ρ l σ) (rule : WriteRule) (bound : l.length ≤ k) :
    (T.batches l : Program P).FramedSpec rule memory (⋃ bs ∈ l, T.targets bs)
      ⟨k * (t + 3), k * (1 + L * (t + 2)), M + L * (r + 1)⟩
      (T.Holds σ) := by
  induction h generalizing memory k with
  | nil =>
    exact ⟨_, Program.run_skip _ _, Modifies.refl _ _,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩, holds⟩
  | cons s _ ih =>
    obtain _ | k := k
    · simp at bound
    refine ((scatter_spec lanes width holds s rule).seq fun _ state =>
      ih state (Nat.le_of_succ_le_succ bound)).mono
      ?_ ?_ fun _ post => post
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, subset_rfl]
    · simp [Usage.le_iff, Nat.succ_mul]
      omega

end Tables

end Cslib.PRAM
