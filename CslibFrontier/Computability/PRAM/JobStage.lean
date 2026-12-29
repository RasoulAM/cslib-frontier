/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec

/-!
# Stages that run a list of jobs

A stage is often given as a list of jobs, each run by one processor: job `k` of the list
is the lane of processor `k`, and the remaining processors idle.

## Main results

* `mappedStage_spec` implements a list of jobs with pairwise exclusive writes, under
  either write rule. For at most *k* jobs with *t* steps and *r* registers each it bounds
  the stage by `1 + t` steps, `1 + k * t` work and `M + k * r` live words.
* `storeStage_spec` is the case in which every job stores a word.
-/

public section

namespace Cslib.PRAM

variable {M P : ℕ}

/-- A prefix of processors executes the listed lanes in order of processor ID. -/
@[expose] def stageOf (code : List Lane) : Stage P :=
  Stage.prefix P code.get

/-- The stage performs exactly the scheduled stores, with optional idle lanes. -/
theorem mappedStage_spec {Job : Type*} {w t r : ℕ} {rule : WriteRule} {memory : Memory M w}
    (jobs : List Job) (code : Job → Lane) {slots : ℕ} (count : jobs.length ≤ slots)
    (capacity : slots ≤ P)
    (nodup : jobs.Nodup) {written : Set (Fin M)}
    (effect : ∀ j ∈ jobs, Option (ℕ × ℕ))
    (eval : ∀ j (h : j ∈ jobs), ∃ out, (code j).eval memory = some out ∧
      out.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) = effect j h ∧
      out.steps ≤ t ∧ out.registers ≤ r)
    (unique : ∀ j (hj : j ∈ jobs) k (hk : k ∈ jobs), ∀ a x y,
      effect j hj = some (a, x) → effect k hk = some (a, y) → j = k)
    (frame : ∀ j (hj : j ∈ jobs) (a : Fin M) x, effect j hj = some (a.val, x) → a ∈ written) :
    (Program.stage (stageOf (jobs.map code) : Stage P)).FramedSpec rule memory written
      ⟨1 + t, 1 + slots * t, M + slots * r⟩
      (fun out => ∀ j (hj : j ∈ jobs) (a : Fin M) x,
        effect j hj = some (a.val, x) → (out a).val = x) := by
  classical
  let codeList := jobs.map code
  let job (i : Fin codeList.length) := jobs.get (i.cast (List.length_map ..))
  have mem (i : Fin codeList.length) : job i ∈ jobs := List.get_mem _ _
  have workers : codeList.length ≤ P := by
    simpa only [codeList, List.length_map] using count.trans capacity
  have run (i : Fin codeList.length) :
      ∃ out, (codeList.get i).eval memory = some out ∧
        out.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) =
          effect (job i) (mem i) ∧
        out.steps ≤ t ∧ out.registers ≤ r := by
    simpa only [codeList, job, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      using eval (job i) (mem i)
  choose output executed effects time live using run
  have output_unique : Stage.Exclusive output := by
    intro p q a b pa qb same
    have pa' : effect (job p) (mem p) = some (a.address.val, a.word.val) := by
      rw [← effects, pa, Option.map_some]
    have qb' : effect (job q) (mem q) = some (a.address.val, b.word.val) := by
      rw [← effects, qb, Option.map_some, same]
    have sameJob := unique (job p) (mem p) (job q) (mem q) _ _ _ pa' qb'
    exact Fin.ext (nodup.eq_of_getElem_eq _ _ sameJob)
  have inFrame {p : Fin codeList.length} {wr : Write M w} (submit : (output p).value = some wr) :
      wr.address ∈ written := by
    apply frame (job p) (mem p) _ wr.word.val
    rw [← effects, submit, Option.map_some]
  obtain ⟨out, ran, kept, charged, assigned⟩ :=
    Stage.prefix_framedSpec (lanes := codeList.get) (rule := rule) (before := memory)
      (written := written) (post := fun m => ∀ ⦃i wr⦄, (output i).value = some wr →
        m wr.address = wr.word) workers output executed (fun _ => output_unique) (fun _ _ h =>
          inFrame h) time live (fun _ commit _ _ sent => commit.written output_unique sent)
  refine ⟨out, ran, kept, ?_, ?_⟩
  · simp only [codeList, List.length_map] at charged
    exact ⟨charged.1, charged.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _),
      charged.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)⟩
  · intro j hj a x effectAt
    obtain ⟨k, hk⟩ := List.get_of_mem hj
    let lane : Fin codeList.length := k.cast ((List.length_map (as := jobs) code).symm)
    have atLane : effect (job lane) (mem lane) = some (a.val, x) := by
      have same : job lane = j := hk
      exact same.symm ▸ effectAt
    have submitted := (effects lane).trans atLane
    cases sent : (output lane).value with
    | none => simp only [sent, Option.map_none, reduceCtorEq] at submitted
    | some wr =>
      rw [sent, Option.map_some, Option.some.injEq, Prod.mk.injEq] at submitted
      rw [← Fin.ext submitted.1, assigned sent, submitted.2]

/-- When every job stores a word, it suffices to give injective destinations
in the frame and prove the evaluation at each scheduled index. -/
theorem storeStage_spec {Job : Type*} {w t r slots : ℕ} {rule : WriteRule}
    {memory : Memory M w}
    (jobs : List Job) (code : Job → Lane) (count : jobs.length ≤ slots) (capacity : slots ≤ P)
    (nodup : jobs.Nodup) {written : Set (Fin M)}
    (dest : ∀ j ∈ jobs, Fin M) (value : ∀ j ∈ jobs, ℕ)
    (eval : ∀ j (h : j ∈ jobs), ∃ out, (code j).eval memory = some out ∧
      (∃ wr, out.value = some wr ∧ wr.address = dest j h ∧ wr.word.val = value j h) ∧
      out.steps ≤ t ∧ out.registers ≤ r)
    (unique : ∀ j (hj : j ∈ jobs) k (hk : k ∈ jobs), dest j hj = dest k hk → j = k)
    (frame : ∀ j (h : j ∈ jobs), dest j h ∈ written) :
    (Program.stage (stageOf (jobs.map code) : Stage P)).FramedSpec rule memory written
      ⟨1 + t, 1 + slots * t, M + slots * r⟩
      (fun out => ∀ j (h : j ∈ jobs), (out (dest j h)).val = value j h) := by
  refine (mappedStage_spec (t := t) (r := r) jobs code count capacity nodup
    (fun j h => some ((dest j h).val, value j h)) ?_ ?_ ?_).map ?_
  · intro j h
    obtain ⟨out, ran, ⟨wr, sent, addr, val⟩, steps, regs⟩ := eval j h
    exact ⟨out, ran, by rw [sent, Option.map_some, addr, val], steps, regs⟩
  · intro j hj k hk a x y e f
    have same := (congrArg Prod.fst (Option.some.inj e)).trans
      (congrArg Prod.fst (Option.some.inj f)).symm
    exact unique j hj k hk (Fin.ext same)
  · intro j h a x e
    have same : dest j h = a := Fin.ext (congrArg Prod.fst (Option.some.inj e))
    exact same ▸ frame j h
  · exact fun _ done j h => done j h _ _ rfl

end Cslib.PRAM
