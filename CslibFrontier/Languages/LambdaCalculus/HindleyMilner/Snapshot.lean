/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Iteration
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.JobArrows
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution

/-!
# Intermediate answers of synchronous let inference

A snapshot records completed solves and the entries published for
later jobs. A ready answer is exact, and a contradiction even in an
early snapshot is conclusive. Exhaustion instead comes with a witness
needing more space than the selected slot size.

## Main results

* `RoundTable.Snapshot.live` rules out unused constructors in the input slots.
* `RoundTable.Concludes.iff` identifies each conclusive result with the
  original HM judgment.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open IndexedTypeGraph ScopedRow

universe u v

/-- The three outcomes of a run with bounded instance slots. -/
inductive Verdict
  /-- A snapshot contained inconsistent equations. -/
  | rejected
  /-- The returned signature describes the entire family of result types. -/
  | complete (s : Signature)
  /-- A larger slot is needed to proceed. -/
  | exhausted

/-- The type family represented by a successful answer. -/
@[expose] def Verdict.Admits {Base : Type u} {X : Type v} (v : Verdict)
    (a : Mono Base X) : Prop :=
  match v with
  | .complete s => s.Admits a
  | _ => False

namespace RoundTable

variable {Base : Type u} {X : Type v} {rs : List Region} {b t : ℕ}
  {table : ℕ → Slot b}

theorem Snapshot.live (snap : Snapshot rs Base t table) (i : ℕ) :
    (table i).signature.Live := by
  cases snap with
  | initial => exact Slot.blank_live _
  | update =>
    rename_i answers _ _ _ _ _
    rcases savedTable_cases b answers i with blank | ⟨_, _, saved⟩
    · rw [blank]; exact Slot.blank_live _
    · rw [saved]; exact Slot.save_live _

/-- An exact representation of the output of one job in the next pass. -/
structure Represents (Base : Type u) (X : Type v) (table : ℕ → Slot b) (r : Region)
    (s : Signature) : Prop where
  /-- The descriptor equations have a principal valuation. -/
  generic : ∃ τ : Fin s.size → Mono Base (Fin s.size), s.edges.Generic τ
  /-- The same arrow bound applies before padding. -/
  count : s.trim.edges.count ≤ arrowCost (fun i => (table i).edges.count) r
  /-- The root realizes precisely the types of the job. -/
  types : ∀ a : Mono Base X, s.Admits a ↔ Possible table r a

/-- Reading a solved job supplies the type family, a principal valuation
and a bound on how many constructors can survive compaction. -/
theorem Valid.represents {n M w waves : ℕ} {rows : Fin n → ScopedRow n}
    {layout : InferenceLayout n M} {mem : PRAM.Memory M w}
    (v : Valid rs table rows) (res : InferenceResult layout Base rows mem waves)
    {j : Fin rs.length} {s : Signature} (read : output layout mem (v.result j) = some s)
    (X : Type v) : Represents Base X table (rs.get j) s := by
  have accept := (output_isSome_iff _).mp (Option.isSome_of_eq_some read)
  refine ⟨output_generic res read, v.result_count res j read, fun a => ?_⟩
  rw [← v.at_job res accept, read]
  simp

/-- The reason to stop after attempting a further simultaneous update. -/
inductive Concludes (rs : List Region) (Base : Type u) (X : Type v) (b : ℕ)
    (last : Fin rs.length) : Verdict → Prop
  /-- Some job has no consistent assignment. -/
  | rejected {t : ℕ} {table : ℕ → Slot b} : Snapshot rs Base t table →
      (¬ ∀ j : Fin rs.length, ∃ a : Mono Base X, Possible table (rs.get j) a) →
      Concludes rs Base X b last .rejected
  /-- The root job now sees exact inputs. -/
  | complete {t : ℕ} {s : Signature} {table : ℕ → Slot b} : Snapshot rs Base t table →
      Schedule.time rs last ≤ t + 1 → Represents Base X table (rs.get last) s →
      Concludes rs Base X b last (.complete s)
  /-- The root is still pending and a job cannot publish its full result. -/
  | exhausted {t : ℕ} {s : Signature} {table : ℕ → Slot b} : Snapshot rs Base t table →
      t + 1 < Schedule.time rs last → ∀ j : Fin rs.length,
      Demanded rs j → Represents Base X table (rs.get j) s → b + 1 < s.trim.size →
      Concludes rs Base X b last .exhausted

theorem Concludes.iff {p : Plan} {e : Expr} {Δ : List (Mono Base X)} {a : Mono Base X}
    {last : Fin (p.jobs Δ.length).length} {v : Verdict}
    (h : Concludes (p.jobs Δ.length) Base X b last v)
    (eq : plan Δ.length e = some p) (root : last.val = p.defs.length)
    (space : v ≠ .exhausted) :
    v.Admits (Region.curry Δ a) ↔ Typing (Δ.map Scheme.mono) e a := by
  have ord := Plan.ordered_jobs (plan_ordered eq)
  obtain ⟨db, solved⟩ := Plan.exists_solved ord Base X
  have ordered := plan_ordered eq
  cases h with
  | rejected snap bad =>
    have inv := snap.on_plan ordered solved
    exact ⟨False.elim, fun ty => bad (inv.all_possible eq solved ty)⟩
  | complete snap ready exactRep =>
    have get : (p.jobs Δ.length).get last = Region.abstract Δ.length p.root := by
      have found := p.last_job Δ.length
      rw [← root, List.getElem?_eq_getElem last.isLt] at found
      exact Option.some.inj found
    rw [get] at exactRep
    rw [root] at ready
    exact (exactRep.types _).trans ((snap.on_plan ordered solved).last_iff eq solved ready)
  | exhausted => exact (space rfl).elim

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
