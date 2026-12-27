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

theorem bounded_of_plan (k : Kernel rule (p.rowCount n b)) (ord : p.Ordered n 0)
    (small : p.principalDepth n ≤ d) :
    k.Bounded (p.wiring n b) (RoundTable.input b (p.jobs n)).get Empty d := by
  intro mem rows reached running code
  have jobs := Plan.ordered_jobs ord
  obtain ⟨_, table, snap, saved⟩ := reached.snapshot jobs
    (realizes b (p.lastIndex n) jobs) running Empty
  have same : rows = (p.wiring n b).rows (RoundTable.input b (p.jobs n)).get table :=
    funext fun i => field_ext fun c => (code i c).symm.trans (saved i c)
  rw [same, Plan.wiring, update_rows b _ jobs]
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
      (bits (p.rowCount n b)) ans.usage :=
  est.cost ord ran ((machine _).bounded_of_plan ord small)

theorem final_waves (eq : plan n e = some p) (ran : run machine n b p = some ans)
    (done : ans.verdict = .complete g) :
    let k := machine (p.rowCount n b)
    let net := p.wiring n b
    ∃ out, p.invoke n b k = some out ∧
      out.usage = ans.usage ∧ k.verdict net out.memory = .complete g ∧
      ∃ last : k.FinalPass net (input b (p.jobs n)).get Empty out.memory,
        (last.waves : ℕ∞) = p.principalDepth n + 1 := by
  obtain ⟨out, invoked, rfl⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨last⟩ := (p.finished (plan_ordered eq) invoked Empty Unit).2 g done
  refine ⟨out, invoked, rfl, done, last, ?_⟩
  obtain ⟨ready, solved⟩ := last.onPlan (plan_ordered eq)
  exact last.snapshot.waves_eq eq ready solved last.accepts

theorem finite_of_complete (eq : plan n e = some p)
    (ran : run machine n b p = some ans) (done : ans.verdict = .complete g) :
    p.principalDepth n ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, waves⟩ := final_waves eq ran done
  intro infinite
  rw [infinite, top_add] at waves
  exact (ENat.natCast_ne_top _) waves

end Batch

end Cslib.LambdaCalculus.HindleyMilner
