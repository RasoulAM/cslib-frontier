/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.InferenceCost
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchDepth

/-!
# Cost of parallel HM at the depth of the source plan

The PRAM programs do not take a depth or dependency clock as an argument.
A typing of the jobs bounds the height at *every* call to unification,
including runs that stop before the root is ready. The last solve
of a successful run attains the minimum. The joint depth accounts for
all intermediate types, even those hidden in the result.

## Main results

* `Kernel.bounded_of_plan` discharges the machine-side depth premise.
* `Batch.Estimate.principal_cost` applies this bound to a fixed-capacity run.
* `Batch.final_waves` identifies the depth attained at successful completion.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph RoundTable

variable {rule : WriteRule} {n b d : ℕ} {p : Plan} {e : Expr}

namespace Kernel

private theorem field_ext {x y : ScopedRow n} (eq : ∀ c, x.field c = y.field c) :
    x = y := by
  have tag := eq 0
  have a := eq 1
  have b := eq 2
  cases x <;> cases y <;> simp [ScopedRow.field] at tag a b ⊢ <;> omega

theorem bounded_of_plan (k : Kernel rule (p.rowCount n b))
    {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    (ord : p.Ordered n 0) (hw : p.wiring n b = some net)
    (small : p.principalDepth n ≤ d) :
    k.Bounded net (RoundTable.input b (p.jobs n)).get Empty d := by
  intro mem rows reached running code
  have jobs := Plan.ordered_jobs ord
  obtain ⟨_, table, snap, saved⟩ := reached.snapshot jobs
    (realizes jobs hw) running Empty
  have same : rows = net.rows (RoundTable.input b (p.jobs n)).get table :=
    funext fun i => field_ext fun c => (code i c).symm.trans (saved i c)
  rw [same, update_rows hw]
  obtain ⟨_, sol, bound⟩ := snap.depth ord small
  exact .inr (height_bound_of_solution sol bound)

end Kernel

namespace Batch

variable {machine : ∀ n, Kernel rule n} {time lanes words : ℕ} {bits : ℕ → ℕ}
  {ans : Answer} {g : Signature}
  (est : Estimate machine time lanes words bits)

include est in
theorem Estimate.principal_cost (ord : p.Ordered n 0) (ran : run machine n b p = some ans)
    (small : p.principalDepth n ≤ d) :
    (machine (p.rowCount n b)).BatchCost d (p.levels n) time lanes words
      (bits (p.rowCount n b)) ans.usage := by
  obtain ⟨net, hw⟩ := Plan.exists_wiring b ord
  exact est.cost ord hw ran ((machine _).bounded_of_plan ord hw small)

theorem final_waves (eq : plan n e = some p) (ran : run machine n b p = some ans)
    (done : ans.verdict = .complete g) :
    let k := machine (p.rowCount n b)
    ∃ net out, p.wiring n b = some net ∧ p.invoke n b k = some out ∧
      out.usage = ans.usage ∧ k.verdict net out.memory = .complete g ∧
      ∃ last : k.FinalPass net (input b (p.jobs n)).get Empty out.memory,
        (last.waves : ℕ∞) = p.principalDepth n + 1 := by
  obtain ⟨net, hw, hmap⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨out, hrun, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have invoked : p.invoke n b (machine (p.rowCount n b)) = some out := by
    simp only [Plan.invoke, hw, hrun, Option.bind_some]
  obtain ⟨net', hw', fin⟩ := p.finished (plan_ordered eq) invoked Empty Unit
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  obtain ⟨last⟩ := fin.2 g done
  refine ⟨net, out, hw, invoked, rfl, done, last, ?_⟩
  obtain ⟨ready, solved⟩ := last.onPlan hw
  exact last.snapshot.waves_eq eq ready solved last.accepts

theorem finite_of_complete (eq : plan n e = some p)
    (ran : run machine n b p = some ans) (done : ans.verdict = .complete g) :
    p.principalDepth n ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, _, _, waves⟩ := final_waves eq ran done
  intro infinite
  rw [infinite, top_add] at waves
  exact (ENat.natCast_ne_top _) waves

end Batch

end Cslib.LambdaCalculus.HindleyMilner
