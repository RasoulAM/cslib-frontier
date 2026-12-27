/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Snapshot
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.JobDepth
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution

/-!
# A capacity-independent depth bound for every snapshot

The input of each solve consists of disjoint jobs, with no gaps between
them. The individual assignments can therefore be pasted together with
the same bound on every numerical port. Once the root is ready, each
assignment restricts back to a typing in the final declaration families.

## Main results

* `RoundTable.Snapshot.depth` bounds all snapshots by the plan depth.
* `RoundTable.Snapshot.depth_iff` gives equality at a ready snapshot.
* `RoundTable.Snapshot.waves_eq` shows the final successful solve takes
  one leaf wave plus the principal depth in arrow waves.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow

namespace RoundTable

variable {b n t d : ℕ} {p : Plan} {e : Expr} {rs : List Region} {table : ℕ → Slot b}

/-- An assignment of all numerical ports to depth at most `d`. -/
@[expose] def JointDepth (rs : List Region) (table : ℕ → Slot b) (d : ℕ) : Prop :=
  let rows := (batchRows b rs table).get
  ∃ τ : Fin (2 * volume b rs) → Mono Empty Unit,
    (∀ i, ((rows i).constraint i).Holds τ) ∧ ∀ p, (τ p).arrowDepth ≤ d

private theorem cover (b : ℕ) (rs : List Region) (q : Fin (2 * volume b rs)) :
    ∃ j i, Assembly.ports (addr b rs j) i = q := by
  obtain ⟨⟨r, k⟩, rfl⟩ := (requestEquiv _).surjective q
  obtain ⟨⟨j, i⟩, rfl⟩ := (place b rs).surjective r
  exact ⟨j, _, Assembly.ports_apply (addr b rs j) i k⟩

namespace Snapshot

variable (snap : Snapshot (p.jobs n) Empty t table) (ord : p.Ordered n 0)

include snap ord in
theorem depth (le : p.principalDepth n ≤ d) : JointDepth (p.jobs n) table d := by
  have jobs := Plan.ordered_jobs ord
  obtain ⟨_, solved, ok⟩ := Plan.principalDepth_le_iff.mp le
  have each (j : Fin (p.jobs n).length) :=
    have get := List.getElem?_eq_getElem j.isLt
    snap.job_depth (snap.on_plan ord solved) get (by simpa using jobs _ _ get) (ok j)
  choose σ sol bound using each
  let arr := assembly b (p.jobs n) (fun j => refresh table ((p.jobs n).get j))
  obtain ⟨τ, solved, atJob⟩ := arr.extend (unknown ()) (σ := σ) sol
  refine ⟨τ, solved, fun q => ?_⟩
  obtain ⟨j, i, rfl⟩ := cover b (p.jobs n) q
  change ((τ ∘ arr.view j) i).arrowDepth ≤ d
  rw [atJob j]
  exact bound j i

variable (eq : plan n e = some p) (ready : p.levels n ≤ t + 1)

include snap eq ready in
theorem depth_iff : JointDepth (p.jobs n) table d ↔ p.principalDepth n ≤ d := by
  have ordered := plan_ordered eq
  refine ⟨?_, snap.depth ordered⟩
  rintro ⟨τ, sol, bound⟩
  have jobs := Plan.ordered_jobs ordered
  obtain ⟨_, solved⟩ := Plan.exists_solved jobs Empty Unit
  refine Plan.principalDepth_le_iff.mpr ⟨_, solved, ?_⟩
  intro j
  have inv := snap.on_plan ordered solved
  have get := List.getElem?_eq_getElem j.isLt
  have exactInputs := inv.exact_inputs jobs get ((Plan.time_le_root eq).trans ready)
  let arr := assembly b (p.jobs n) (fun j => refresh table ((p.jobs n).get j))
  exact depth_of_job (jobs _ _ get) (fun i h a => (exactInputs i h a).mp)
    ((arr.solutions_iff.mp sol).1 j)
    (fun q => bound (arr.view j q))

include snap eq ready in
theorem waves_eq {M w waves : ℕ} {layout : InferenceLayout (p.rowCount n b) M}
    {mem : Memory M w}
    (result : InferenceResult layout Empty
      (batchRows b (p.jobs n) table).get mem waves)
    (accept : layout.Accepts mem) :
    (waves : ℕ∞) = p.principalDepth n + 1 := by
  obtain ⟨τ, solves, small⟩ := output_small result accept
  have pos := small (jobRoot b (p.jobs n) (p.lastIndex n))
  have le : p.principalDepth n ≤ (↑(waves - 1 : ℕ) : ℕ∞) :=
    (snap.depth_iff eq ready).mp ⟨τ, solves, fun i => Nat.le_sub_one_of_lt (small i)⟩
  obtain ⟨d, value⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt
    (lt_of_le_of_lt le (ENat.natCast_lt_top _)))
  obtain ⟨σ, bounded, ok⟩ := (snap.depth_iff eq ready).mpr value.ge
  obtain ⟨wf, h⟩ := height_bound_of_solution bounded ok
  have maxWaves := result.waves_le_height wf h
  rw [← value] at le ⊢
  have minWaves := ENat.natCast_le_natCast.mp le
  rw [show waves = d + 1 by omega]
  simp

end Snapshot

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
