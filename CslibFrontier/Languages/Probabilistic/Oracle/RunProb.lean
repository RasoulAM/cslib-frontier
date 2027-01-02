/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.PMF.UniformEval

/-!
# `tsum` probability identities for `ProbComp.bind` and `ProbOracleComp.run`

General real-valued bind identities and bounds that do not require `Fintype` on the intermediate
output type `α`.

## Main results

* `Cslib.ProbComp.probability_bind_tsum`: `Pr[source >>= next]` as a `tsum` over `α`.
* `Cslib.ProbComp.tsum_bind_unifFin_mul`: unfold an expectation after a `unifFin` query node.
* `Cslib.ProbOracleComp.prob_run_bind_eq`: congruence for `Pr[(p >>= f).run O]`.
* `Cslib.ProbOracleComp.prob_run_bind_le`: uniform upper bound for `Pr[(p >>= f).run O]`.
-/

public section

open Cslib.Probability
open scoped Cslib.Probability

namespace Cslib.ProbComp

/-- Unfolds the success probability of a bind into a `tsum` without requiring `Fintype α`. -/
theorem probability_bind_tsum {α : Type} (source : ProbComp α) (next : α → ProbComp Bool) :
    Pr[source >>= next] = ∑' a, (eval source a).toReal * Pr[next a] := by
  rw [eval_bind, Probability.PMF.bind_apply_toReal_tsum]

/-- Unfold a `[0, 1]`-bounded real expectation after a single uniform `Fin (d + 1)` query node. -/
theorem tsum_bind_unifFin_mul {α : Type} {d : ℕ}
    (cont : Fin (d + 1) → ProbComp α) (e : α → ℝ) (he : ∀ v, 0 ≤ e v ∧ e v ≤ 1) :
    ∑' v, (eval (PFunctor.FreeM.bind (OracleComp.query d) cont) v).toReal * e v =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), ∑' v, (eval (cont c) v).toReal * e v := by
  have hsum_c (c : Fin (d + 1)) : Summable fun v =>
      ((unifFin d).eval c).toReal * ((eval (cont c)) v).toReal * e v :=
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (he v).1)
      (fun v => mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (he v).2)
      ((Probability.PMF.summable_toReal (eval (cont c))).mul_left _)
  rw [show eval (PFunctor.FreeM.bind (OracleComp.query d) cont) =
      (eval (unifFin d)).bind fun c => eval (cont c) from eval_bind _ _]
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun c _ => hsum_c c), eval_unifFin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    simp_rw [mul_assoc, tsum_mul_left, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_fin]

end Cslib.ProbComp

namespace Cslib.ProbOracleComp

/-- Congruence under a bind for the success probability of running an oracle program against `O`. -/
theorem prob_run_bind_eq {Query α : Type} {spec : Query → Type}
    (p : ProbOracleComp spec α) (f g : α → ProbOracleComp spec Bool)
    (O : (q : Query) → ProbComp (spec q))
    (h : ∀ v, Pr[(f v).run O] = Pr[(g v).run O]) :
    Pr[(p >>= f).run O] = Pr[(p >>= g).run O] := by
  rw [run_bind, run_bind, ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
  exact tsum_congr fun v => congrArg _ (h v)

/-- Uniform upper bound under a bind for the success probability of running an oracle program
against `O`. -/
theorem prob_run_bind_le {Query α : Type} {spec : Query → Type}
    (p : ProbOracleComp spec α) (f : α → ProbOracleComp spec Bool)
    (O : (q : Query) → ProbComp (spec q)) {C : ℝ}
    (h : ∀ v, Pr[(f v).run O] ≤ C) :
    Pr[(p >>= f).run O] ≤ C := by
  rw [run_bind, ProbComp.probability_bind_tsum]
  refine (Summable.tsum_le_tsum (g := fun v => (ProbComp.eval (p.run O) v).toReal * C)
    (fun v => mul_le_mul_of_nonneg_left (h v) ENNReal.toReal_nonneg)
    (Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _))
      (Probability.PMF.summable_toReal _))
    ((Probability.PMF.summable_toReal _).mul_right C)).trans_eq ?_
  rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]

end Cslib.ProbOracleComp
