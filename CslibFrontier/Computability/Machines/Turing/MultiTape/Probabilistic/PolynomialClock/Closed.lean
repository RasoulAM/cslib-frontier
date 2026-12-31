/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PolynomialClock
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Compiled unary clocks for closed fair-coin machines

For a closed machine, the unary budget compiler preserves the output of the budgeted source
run and halts even if the source is still running when its budget expires.

## Main results

* `Turing.MultiTapePTM.PolynomialClock.eval_runClosed_compile`: output and halting at any
  clock covering preparation and budget consumption.
-/

public section

namespace Turing.MultiTapePTM.PolynomialClock

open Cslib MultiTapeMachine MultiTapeTM

/-- Suppose that by `time` steps `prepare` has halted with all heads at their starting cells
and empty output. The last work tape has `budget` consecutive true bits starting at cell zero,
and all other work-tape cells are blank. The compiled closed machine halts by any step bound
covering `time + (2 * budget + 1)` and has exactly the source's output distribution after `budget`
steps, whether or not the source has halted. -/
theorem eval_runClosed_compile {k r : ℕ} {State PrepareState : Type}
    (machine : MultiTapePTM k Bool State) (prepare : MultiTapeTM (r + 1) Bool PrepareState)
    (input : List Bool) {budget time total : ℕ}
    (hprepare : prepare.runFrom (prepare.initCfg input) time =
      wordsCfg input none (Function.update (fun _ => []) (Fin.last r)
        (List.replicate budget true)) [])
    (hle : time + (2 * budget + 1) ≤ total) :
    ProbComp.eval ((compile machine prepare).runClosed total input) =
      ProbComp.eval (machine.runClosed budget input) ∧
    ∀ final ∈ (ProbComp.eval ((compile machine prepare).runClosedConfigFrom total
      ((compile machine prepare).initialConfig input))).support, final.tapes.state = none := by
  have hrun := run_interpret_compile machine prepare (ProbComp.uniform Bool) Empty.elim
    (fun q s => (·, s) <$> ProbComp.unifOracle q)
    (Probability.PMF.uniformOfFintype Bool) (fun s => by
      have hu := ProbComp.eval_uniform Bool
      simp only [ProbComp.eval, OracleComp.evalWith_eq_interpret] at hu
      rw [OracleComp.run_interpret_stateless, PMF.monad_map_eq_map, hu])
    input budget time (total - (time + (2 * budget + 1))) () hprepare
  rw [← Nat.add_assoc, Nat.add_sub_cancel' hle] at hrun
  refine ⟨?_, fun final hfinal => ?_⟩
  · have hout := congrArg (PMF.map fun res => res.1.tapes.output) hrun
    rw [OracleComp.run_interpret_stateless, OracleComp.run_interpret_stateless] at hout
    simp only [pmf_norm] at hout
    simpa only [runClosed, run, runFrom, ProbComp.eval, OracleComp.evalWith_eq_interpret,
      OracleComp.interpret_map, finish, Sequential.right, Turing.Cfg.mapState,
      AuxiliaryTape.stopped_output, Config.embed, embed, PMF.monad_map_eq_map] using hout
  · rw [runClosedConfigFrom, ProbComp.eval, OracleComp.evalWith_eq_interpret] at hfinal
    have hmem := (PMF.mem_support_map_iff (fun a => (a, ())) _ (final, ())).mpr ⟨final, hfinal, rfl⟩
    rw [← PMF.monad_map_eq_map, ← OracleComp.run_interpret_stateless, hrun] at hmem
    obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact (congrArg (fun x => x.1.tapes.state) heq).symm

end Turing.MultiTapePTM.PolynomialClock
