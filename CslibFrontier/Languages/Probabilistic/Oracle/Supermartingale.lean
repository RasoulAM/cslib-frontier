/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Expected potentials of stateful oracles

Private samples leave the state untouched. At an external call the bound on the
next expected potential applies at the state reached by that branch of the program.

## Main results

* `Cslib.ProbOracleComp.runWith_supermartingale` propagates a one-call expectation
  bound through an arbitrary adaptive caller.
-/

public section

open scoped ENNReal
open Cslib.Probability.PMF (tsum_bind_mul tsum_pure_mul tsum_mul_mono_support
  tsum_mul_le_of_support)

namespace Cslib.ProbOracleComp

variable {Query τ α : Type} {spec : Query → Type}

/-- **A run against a stateful oracle whose calls do not increase `Φ` in expectation** does not
increase it. -/
theorem runWith_supermartingale (o : (q : Query) → StateT τ PMF (spec q)) (Φ : τ → ℝ≥0∞)
    (ho : ∀ q t, ∑' y, o q t y * Φ y.2 ≤ Φ t) (Z : ProbOracleComp spec α) (t : τ) :
    ∑' y, runWith o Z t y * Φ y.2 ≤ Φ t := by
  induction Z using ProbOracleComp.induction generalizing t with
  | pure a =>
    rw [runWith_pure, tsum_pure_mul]
  | sample_bind n cont ih =>
    rw [runWith_sample_bind, tsum_bind_mul]
    exact tsum_mul_le_of_support _ fun i _ => ih i t
  | query_bind q cont ih =>
    rw [runWith_bind, runWith_query, tsum_bind_mul]
    exact (tsum_mul_mono_support _ fun x _ => ih x.1 x.2).trans (ho q t)

end Cslib.ProbOracleComp
