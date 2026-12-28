/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchCost
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ParallelHM

/-!
# Resource bounds for the result returned by HM inference

Write `N` for the rows, `R` for the number of dependency levels and `D`
for a depth bound on the actual joint solves, including failures. For both
machines the span is `O(1 + R (D+1) log²(N+2))`. Work is at most the
span bound times `O(N+1)`. Processors and live words are linear in `N+1`,
and the words have logarithmic width. `D = 3N` is valid unconditionally.

The program starts with the compiled rows and fixed wiring and ends at the
shared output graph or error. Generating that input and unfolding the graph
are outside the bound. `Plan.rowCount_le` bounds `N` by a function of
source size, lambda depth, outer depth and slot capacity. For the syntax-derived
reserve, `Plan.reserved_rows_le` gives a bound exponential in source size.

## Main results

* `Batch.minCrcw_estimate` and `Batch.crew_estimate` certify both machines.
* `Batch.Estimate.cost` applies a depth bound to any fixed-capacity execution.
* `Batch.Estimate.execute` bounds the total algorithm including type errors.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

namespace Batch

universe u

variable {rule : WriteRule} {machine : ∀ n, Kernel rule n}
  {n b d time lanes words : ℕ} {bits : ℕ → ℕ} {p : Plan} {e : Expr}
  {Base : Type u} {ans : Answer}

/-- Size-independent coefficients for the resource bounds. -/
@[expose] def Estimate (machine : ∀ n, Kernel rule n) (time lanes words : ℕ)
    (bits : ℕ → ℕ) : Prop :=
  ∀ {n b p d ans}, Measured machine n b p d ans →
    (machine (p.rowCount n b)).BatchCost d (p.levels n) time lanes words
      (bits (p.rowCount n b)) ans.usage

theorem minCrcw_estimate : Estimate Kernel.minCrcw 2989 16 145
    (fun m => 7 + Nat.clog 2 (m + 1)) := by
  rintro n b p d _ ⟨_, out, _, run, rfl, cost⟩
  exact Kernel.minCrcw_batch_cost run cost

theorem crew_estimate : Estimate Kernel.crew 302760 252 2400
    (fun m => 9 + 3 * Nat.clog 2 (m + 1)) := by
  rintro n b p d _ ⟨_, out, _, run, rfl, cost⟩
  exact Kernel.crew_batch_cost run cost

variable (est : Estimate machine time lanes words bits)

include est in
theorem Estimate.cost {net : Wiring (p.jobs n).length (p.rowCount n b) b}
    (ord : p.Ordered n 0) (hw : p.wiring n b = some net) (ran : run machine n b p = some ans)
    (bound : (machine (p.rowCount n b)).Bounded net (input b (p.jobs n)).get Base d) :
    (machine (p.rowCount n b)).BatchCost d (p.levels n) time lanes words
      (bits (p.rowCount n b)) ans.usage := by
  obtain ⟨_, ok, measured, _⟩ := measured machine ord hw Unit bound
  obtain rfl := Option.some.inj (ok.symm.trans ran)
  exact est measured

include est in
theorem Estimate.execute (eq : plan n e = some p) :
    let N := p.rowCount n (reserve (p.jobs n))
    ∃ ans, Batch.execute machine n e = some ans ∧ ans.verdict ≠ .exhausted ∧
      (machine N).BatchCost (3 * N) (p.levels n) time lanes words (bits N) ans.usage := by
  obtain ⟨ans, done, enough, measured⟩ := total machine eq
  exact ⟨ans, done, enough, est measured⟩

end Batch

end Cslib.LambdaCalculus.HindleyMilner
