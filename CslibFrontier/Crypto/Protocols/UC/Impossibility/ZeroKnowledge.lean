/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledgeWitness
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SplitSession
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Extraction from plain-model UC zero knowledge

In the plain model, the simulator of a UC zero-knowledge protocol can be turned against the
protocol. The simulator `S1` for a corrupted verifier must convince an honest verifier given the
statement only, and the simulator `S0` for a corrupted prover must extract a witness from whoever
convinces that verifier. Running `S0` against `S1` therefore finds a witness from the statement
alone. This is the argument of [CanettiFischlin2001] for commitments, applied to witness-submission
zero knowledge `fzk R`.

The bound is unconditional and holds for every protocol, every relation, every pair of simulators
and every message schedule:

`Pr[verifier accepts] <= Pr[extractor finds a witness] + advantage 1 + advantage 0`.

"No setup" enters through the acceptance experiment `zkSplitGame`: the honest prover and the honest
verifier run in two independent sessions that share only the messages carried by the schedule. A
protocol that needs a common reference string or a hybrid functionality is not complete in this
experiment. `CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgePlainModel` shows that for
message-passing protocols it is the usual honest run.

## Model boundary

Corruption is static, the network port is the pull port of `CslibFrontier.Crypto.Protocols.UC`, and
the adversary is the dummy adversary. The budgets in this file count oracle calls and private
samples. They do not bound local computation, so this file does not state an impossibility: with
unbounded local computation a simulator may search for a witness. The impossibility for strict-PPT
simulators is in `CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeComputational`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zkSplitGame`, `Cslib.Crypto.Protocols.UC.zkSplitAcceptProb`: acceptance
  when the two honest parties run in independent sessions.
* `Cslib.Crypto.Protocols.UC.corruptVerifierEnv`, `Cslib.Crypto.Protocols.UC.corruptProverEnv`: the
  two distinguishers. Only the first one is given the witness.
* `Cslib.Crypto.Protocols.UC.extractWitness`: the extractor, a function of the statement.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fzk_corruptVerifierEnv`: the ideal world of the first
  distinguisher is the real world of the second one.
* `Cslib.Crypto.Protocols.UC.succProbability_ideal_corruptProverEnv_le`: in the ideal world the
  second distinguisher accepts only if the extractor has a witness.
* `Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_extract_add_advantage`: the trade-off.
* `Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_of_indistinguishableWithin`: the trade-off with
  explicit call budgets.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_extractWitness`: call budget of the extractor.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

/-! ### Split sessions -/

section Split

variable {X W NQ NR : Type}

/-- Everything an environment facing the dummy adversary can ask in a session of a two-party
zero-knowledge protocol with network port `NQ`, `NR`. -/
abbrev zkSessionSpec (X W NQ NR : Type) :
    (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) NQ → Type :=
  execSpec 2 (ZKInput X W) (ZKOutput X) (RoutedNetQ 2 (ZKInput X W) NQ) (RoutedNetR (ZKOutput X) NR)

/-- An environment for a two-party zero-knowledge protocol facing the dummy adversary. -/
abbrev ZKEnvironment (X W NQ NR : Type) : Type :=
  Environment 2 (ZKInput X W) (ZKOutput X) (RoutedNetQ 2 (ZKInput X W) NQ)
    (RoutedNetR (ZKOutput X) NR)

/-- A dummy-adversary simulator for `fzk`. -/
abbrev ZKSim (X W NQ NR : Type) : Type 1 :=
  FzkAdversary X W (RoutedNetQ 2 (ZKInput X W) NQ) (RoutedNetR (ZKOutput X) NR)

/-- A message schedule for the statement `x`: a program that talks to a session with an honest
prover on the left and to a session with an honest verifier on the right. The witness is not an
input. -/
abbrev ZKSchedule (X W NQ NR : Type) : Type :=
  ℕ → X → ProbOracleComp (zkSessionSpec X W NQ NR ⊕ₒ zkSessionSpec X W NQ NR) PUnit

/-- The session of `pi` in which only the verifier is corrupted, so the prover is run honestly. -/
@[expose] def zkProverSession (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (κ : ℕ) :
    Machine OracleSpec.empty (zkSessionSpec X W NQ NR) :=
  corruptRouter {1} (π κ {1})

/-- The session of `pi` in which only the prover is corrupted, so the verifier is run honestly. -/
@[expose] def zkVerifierSession (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (κ : ℕ) :
    Machine OracleSpec.empty (zkSessionSpec X W NQ NR) :=
  corruptRouter {0} (π κ {0})

/-- The part of the split experiment after the prover has been started: carry the messages, then
ask whether the verifier accepted `x`. It does not mention the witness. -/
@[expose] def zkSplitTail [DecidableEq X] (sched : ZKSchedule X W NQ NR) (κ : ℕ) (x : X) :
    ProbOracleComp (zkSessionSpec X W NQ NR ⊕ₒ zkSessionSpec X W NQ NR) Bool := do
  let _ ← sched κ x
  let out ← ProbOracleComp.query (spec := zkSessionSpec X W NQ NR ⊕ₒ zkSessionSpec X W NQ NR)
    (.inr (.inl (1, .query)))
  return decide (out = some (.verified x))

/-- The split experiment: start the prover on `(x, w)`, carry the messages, then ask whether the
verifier accepted `x`. -/
@[expose] def zkSplitProgram [DecidableEq X] (sched : ZKSchedule X W NQ NR) (κ : ℕ) (x : X)
    (w : W) : ProbOracleComp (zkSessionSpec X W NQ NR ⊕ₒ zkSessionSpec X W NQ NR) Bool := do
  let _ ← ProbOracleComp.query (spec := zkSessionSpec X W NQ NR ⊕ₒ zkSessionSpec X W NQ NR)
    (.inl (.inl (0, .prove x w)))
  zkSplitTail sched κ x

/-- **Split completeness.** The honest prover and the honest verifier of `pi` run in two independent
sessions, connected only by the messages that `sched` carries. This is the acceptance experiment of
a protocol without setup; a protocol whose parties share a reference string or a hybrid
functionality is in general not complete in this sense. -/
@[expose] noncomputable def zkSplitGame [DecidableEq X]
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (sched : ZKSchedule X W NQ NR) (κ : ℕ)
    (x : X) (w : W) : Game :=
  (zkProverSession π κ).splitRun (zkVerifierSession π κ) (zkSplitProgram sched κ x w)

/-- Probability that the verifier accepts `x` in the split experiment. -/
@[expose] noncomputable def zkSplitAcceptProb [DecidableEq X]
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (sched : ZKSchedule X W NQ NR) (κ : ℕ)
    (x : X) (w : W) : ℝ≥0 :=
  Game.succProbability (zkSplitGame π sched κ x w)

/-! ### The two distinguishers -/

/-- Environment for a corrupted verifier: start the honest prover on `(x, w)` and run the honest
verifier of `pi` internally. -/
@[expose] def corruptVerifierEnv [DecidableEq X]
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (sched : ZKSchedule X W NQ NR)
    (x : X) (w : W) : ZKEnvironment X W NQ NR := fun κ _ =>
  ((zkVerifierSession π κ).absorbRight (zkSessionSpec X W NQ NR)).link (zkSplitProgram sched κ x w)

/-- The simulated prover: the corrupted-verifier simulator `S1` on top of `fzk` for the relation
that always holds, so that it can be started without a valid witness. -/
@[expose] def simulatedProver (S₁ : ZKSim X W NQ NR) (κ : ℕ) :
    Machine OracleSpec.empty (zkSessionSpec X W NQ NR) :=
  execMachine (fzk fun (_ : W) (_ : X) => True).toProtocol S₁ κ {1}

/-- Environment for a corrupted prover: run the simulated prover for `x` internally and carry its
messages to the honest verifier. It depends on the statement `x` and on a fixed placeholder `w0`,
not on a witness for `x`. -/
@[expose] def corruptProverEnv [DecidableEq X] (S₁ : ZKSim X W NQ NR)
    (sched : ZKSchedule X W NQ NR) (w₀ : W) (x : X) : ZKEnvironment X W NQ NR := fun κ _ =>
  ((simulatedProver S₁ κ).absorbLeft (zkSessionSpec X W NQ NR)).link (zkSplitProgram sched κ x w₀)

/-- The witness held by `fzk R` in a state of the ideal execution with simulator `S`. -/
@[expose] def submittedWitness {AdvQ AdvR : Type} (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S : FzkAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (s : (execMachine (fzk R).toProtocol S κ C).State) : Option W :=
  (s.2 : ZKWitnessState X W).proved.map Prod.snd

/-- **The extractor.** Given only the statement `x`, run the corrupted-prover simulator `S0` against
`fzk R` and the environment `corruptProverEnv S1 sched w0 x`, and return the witness that `S0`
submitted, if any. -/
@[expose] def extractWitness [DecidableEq X] (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S₁ S₀ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR) (w₀ : W) (κ : ℕ) (x : X) :
    ProbComp (Option W) := do
  let s ← (execMachine (fzk R).toProtocol S₀ κ {0}).init
  let r ← Machine.closeProgram ((execMachine (fzk R).toProtocol S₀ κ {0}).runFrom
    (corruptProverEnv S₁ sched w₀ x κ []) s)
  return submittedWitness R S₀ κ {0} r.2

/-- The witness-finding experiment: does `find` return a witness for `x`? -/
@[expose] noncomputable def findsWitness (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (find : ProbComp (Option W)) (x : X) : Game :=
  find.eval.map fun o => o.any fun w => decide (R w x)

/-! ### Execution laws -/

/-- Facing the honest prover, the corrupted-verifier environment plays the split experiment. -/
theorem eval_exec_corruptVerifierEnv [DecidableEq X]
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (sched : ZKSchedule X W NQ NR)
    (x : X) (w : W) (κ : ℕ) (z : List Bool) :
    (exec π (dummyAdversary 2 _ _) {1} (corruptVerifierEnv π sched x w) κ z).eval =
      zkSplitGame π sched κ x w := by
  rw [exec_dummyAdversary]
  exact Machine.eval_run_link_absorbRight _ _ _

/-- Facing the honest verifier, the corrupted-prover environment plays the split experiment with the
simulated prover in place of the honest one. -/
theorem eval_exec_corruptProverEnv [DecidableEq X]
    (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR) (S₁ : ZKSim X W NQ NR)
    (sched : ZKSchedule X W NQ NR) (w₀ : W) (x : X) (κ : ℕ) (z : List Bool) :
    (exec π (dummyAdversary 2 _ _) {0} (corruptProverEnv S₁ sched w₀ x) κ z).eval =
      (simulatedProver S₁ κ).splitRun (zkVerifierSession π κ) (zkSplitProgram sched κ x w₀) := by
  rw [exec_dummyAdversary]
  exact Machine.eval_run_link_absorbLeft _ _ _

/-- `S1` on top of `fzk` after an honest prover has proved `x`. -/
private def provedSim (S₁ : ZKSim X W NQ NR) (κ : ℕ) (x : X) :
    Machine OracleSpec.empty (zkSessionSpec X W NQ NR) :=
  (liftAdversary (S₁ κ {1})).comp (corruptRouter {1} (fzkProved W x))

private def provedSimState (S₁ : ZKSim X W NQ NR) (κ : ℕ) (x : X) (sA : (S₁ κ {1}).State) :
    (provedSim S₁ κ x).State := (sA, false)

/-- State of a simulator `S` with state `sA` on top of `fzk R` in state `sF`. -/
private def idealState {AdvQ AdvR : Type} (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S : FzkAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) (sA : (S κ C).State)
    (sF : ZKWitnessState X W) : (execMachine (fzk R).toProtocol S κ C).State := (sA, sF)

private theorem init_execMachine_fzk {AdvQ AdvR : Type} (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (S : FzkAdversary X W AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fzk R).toProtocol S κ C).init =
      (idealState R S κ C · { corrupt0 := decide ((0 : Fin 2) ∈ C) }) <$> (S κ C).init := by
  simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, fzk,
    IdealFunctionality.toProtocol, idealState, pure_bind, bind_pure_comp]

/-- The state of `fzk R` and `S1` represented by a state of `provedSim`. -/
private def provedRep (R : W → X → Prop) [∀ w x, Decidable (R w x)] (S₁ : ZKSim X W NQ NR)
    (κ : ℕ) (x : X) (w : W) (s : (provedSim S₁ κ x).State) :
    (execMachine (fzk R).toProtocol S₁ κ {1}).State := Prod.map _root_.id (fzkProvedState x w) s

private theorem handle_provedSim (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S₁ : ZKSim X W NQ NR) (κ : ℕ) (x : X) (w : W)
    (q : (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) NQ) (s : (provedSim S₁ κ x).State) :
    ((execMachine (fzk R).toProtocol S₁ κ {1}).handle q).run (provedRep R S₁ κ x w s) =
      Prod.map _root_.id (provedRep R S₁ κ x w) <$> ((provedSim S₁ κ x).handle q).run s :=
  Machine.comp_handle_map_state (liftAdversary (S₁ κ {1}))
    (corruptRouter {1} ((fzk R).toProtocol κ {1})) (corruptRouter {1} (fzkProved W x))
    (fzkProvedState x w)
    (handle_corruptRouter_map_state {1} ((fzk R).toProtocol κ {1}) (fzkProved W x)
      (fzkProvedState x w) (handle_fzk_proved R κ {1} x w)) q s

private theorem splitEval_provedRep (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (S₁ : ZKSim X W NQ NR)
    {E : Type} {F : E → Type} (V : Machine OracleSpec.empty F) {α : Type} (κ : ℕ) (x : X) (w : W)
    (prog : ProbOracleComp (zkSessionSpec X W NQ NR ⊕ₒ F) α)
    (s : (provedSim S₁ κ x).State) (sV : V.State) :
    ((execMachine (fzk R).toProtocol S₁ κ {1}).splitEval V prog
        (provedRep R S₁ κ x w s, sV)).map Prod.fst =
      ((provedSim S₁ κ x).splitEval V prog (s, sV)).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_state ((provedSim S₁ κ x).splitStep V)
    ((execMachine (fzk R).toProtocol S₁ κ {1}).splitStep V)
    (fun t => (provedRep R S₁ κ x w t.1, t.2))
    (fun q s => by
      rcases q with q | q
      · simp only [Machine.splitStep]
        rw [handle_provedSim R S₁ κ x w q s.1, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
        rfl
      · simp only [Machine.splitStep, PMF.map_comp]
        rfl) prog (s, sV)
  unfold Machine.splitEval
  rw [← h, PMF.map_comp]
  rfl

/-- Starting the honest prover of `fzk R` on a valid pair. -/
private theorem handle_fzk_prove (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S₁ : ZKSim X W NQ NR) (κ : ℕ) {x : X} {w : W} (h : R w x) (sA : (S₁ κ {1}).State) :
    ((execMachine (fzk R).toProtocol S₁ κ {1}).handle (.inl (0, .prove x w))).run
        (idealState R S₁ κ {1} sA {}) =
      pure (none, provedRep R S₁ κ x w (provedSimState S₁ κ x sA)) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]
  have hrec : ZKWitnessState.record R x w {} = { proved := some (x, w) } := ite_eq_left ⟨rfl, h⟩
  exact congrArg (fun s : ZKWitnessState X W => (pure (none, (sA, s)) :
    ProbOracleComp OracleSpec.empty (Option (ZKOutput X) × (S₁ κ {1}).State × _))) hrec

/-- **Witness independence of the simulated prover.** For a valid pair `(x, w)`, the corrupted
verifier's simulator run against `fzk R` on `(x, w)` behaves like the simulated prover, which is
started on the placeholder `w0`. -/
private theorem splitRun_fzk_eq_simulatedProver [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (S₁ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR)
    (V : ℕ → Machine OracleSpec.empty (zkSessionSpec X W NQ NR)) (w₀ : W) {x : X} {w : W}
    (hxw : R w x) (κ : ℕ) :
    (execMachine (fzk R).toProtocol S₁ κ {1}).splitRun (V κ) (zkSplitProgram sched κ x w) =
      (simulatedProver S₁ κ).splitRun (V κ) (zkSplitProgram sched κ x w₀) := by
  have hrun (R' : W → X → Prop) [∀ w x, Decidable (R' w x)] {w' : W} (h' : R' w' x) :
      (execMachine (fzk R').toProtocol S₁ κ {1}).splitRun (V κ) (zkSplitProgram sched κ x w') =
        (S₁ κ {1}).init.eval.bind fun sA => (V κ).init.eval.bind fun sV =>
          ((provedSim S₁ κ x).splitEval (V κ) (zkSplitTail sched κ x)
            (provedSimState S₁ κ x sA, sV)).map
            Prod.fst := by
    rw [Machine.splitRun, init_execMachine_fzk]
    erw [ProbComp.eval_map, PMF.bind_map]
    refine congrArg _ (funext fun sA => congrArg _ (funext fun sV => ?_))
    rw [← splitEval_provedRep R' S₁ (V κ) κ x w', Machine.splitEval, zkSplitProgram,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [Machine.splitStep]
    have h0 : decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false := by decide
    rw [h0, handle_fzk_prove R' S₁ κ h' sA, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]
    rfl
  exact (hrun R hxw).trans (hrun (fun _ _ => True) trivial).symm

/-- Asking the verifier for its output in the ideal world with a corrupted prover. -/
private theorem handle_ideal_query (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S₀ : ZKSim X W NQ NR) (κ : ℕ) (s : (execMachine (fzk R).toProtocol S₀ κ {0}).State) :
    ((execMachine (fzk R).toProtocol S₀ κ {0}).handle (.inl (1, .query))).run s =
      pure (if (s.2 : ZKWitnessState X W).delivered then
        (s.2 : ZKWitnessState X W).proved.map fun p => .verified p.1 else none, s) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  obtain ⟨sA, ⟨c, p, d⟩⟩ := s
  cases d <;> rfl

/-- Whenever the caller that runs `P` internally accepts in the ideal world with a corrupted prover,
the functionality holds a witness for `x`. -/
private theorem exists_witness_of_accept [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (P : Machine OracleSpec.empty (zkSessionSpec X W NQ NR))
    (S₀ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR) (κ : ℕ) (x : X) (w₀ : W)
    {s : (execMachine (fzk R).toProtocol S₀ κ {0}).State}
    (hs : s ∈ (execMachine (fzk R).toProtocol S₀ κ {0}).init.eval.support)
    {r : Bool × (execMachine (fzk R).toProtocol S₀ κ {0}).State}
    (hr : r ∈ (Machine.closeEval ((execMachine (fzk R).toProtocol S₀ κ {0}).runFrom
      ((P.absorbLeft (zkSessionSpec X W NQ NR)).link (zkSplitProgram sched κ x w₀)) s)).support)
    (hacc : r.1 = true) : ∃ p ∈ (r.2.2 : ZKWitnessState X W).proved, R p.2 x := by
  rw [Machine.link, Machine.closeEval_runFrom_sample_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨sP, -, hr⟩ := hr
  rw [Machine.runFrom_map, Machine.closeEval_map, Machine.closeEval_runFrom_absorbLeft,
    PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  simp only [Machine.splitEval, zkSplitProgram, zkSplitTail, ← bind_assoc] at hy
  rw [bind_assoc, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨u, hu, hy⟩ := hy
  have hinit : ∀ p ∈ (s.2 : ZKWitnessState X W).proved, R p.2 p.1 := by
    rw [init_execMachine_fzk, ProbComp.eval_map, PMF.mem_support_map_iff] at hs
    obtain ⟨sA, -, rfl⟩ := hs
    exact fun p hp => absurd hp (Option.not_mem_none p)
  have hu' := (PMF.mem_support_map_iff (Equiv.prodAssoc _ _ _).symm _ _).mpr ⟨u, hu, rfl⟩
  rw [← Machine.splitEval, ← Machine.closeEval_runFrom_absorbLeft P] at hu'
  have hvalid : ∀ p ∈ (u.2.2.2 : ZKWitnessState X W).proved, R p.2 p.1 :=
    execMachine_invariant_of_mem_support_runFrom (fzk R).toProtocol S₀ κ {0}
      (fun a b => (∀ p ∈ (a : ZKWitnessState X W).proved, R p.2 p.1) →
        ∀ p ∈ (b : ZKWitnessState X W).proved, R p.2 p.1)
      (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
      (fun q t r hr h => fzk_witness_invariant R κ {0} q t h hr) _ s hu' hinit
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hy
  simp only [Machine.splitStep] at hy
  erw [handle_ideal_query R S₀ κ u.2.2] at hy
  rw [Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff] at hy
  subst hy
  have hout := of_decide_eq_true hacc
  dsimp only at hout
  split_ifs at hout with hd
  obtain ⟨p, hp, hpx⟩ := Option.map_eq_some_iff.mp hout
  exact ⟨p, hp, ZKOutput.verified.inj hpx ▸ hvalid p hp⟩

/-- In the ideal world with a corrupted prover, the verifier accepts `x` only if `S0` has submitted
a witness for `x`. Hence the acceptance probability is at most the success probability of the
extractor. -/
theorem succProbability_ideal_corruptProverEnv_le [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (S₁ S₀ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR) (w₀ : W)
    (x : X) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec (fzk R).toProtocol S₀ {0} (corruptProverEnv S₁ sched w₀ x) κ z).eval ≤
      Game.succProbability (findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x) := by
  classical
  let M₀ := execMachine (fzk R).toProtocol S₀ κ {0}
  let Z := corruptProverEnv S₁ sched w₀ x κ []
  have hleft : (exec (fzk R).toProtocol S₀ {0} (corruptProverEnv S₁ sched w₀ x) κ z).eval =
      M₀.init.eval.bind fun s =>
        (Machine.closeEval (M₀.runFrom Z s)).map fun r => decide (r.1 = true) := by
    simp only [Bool.decide_eq_true]
    exact Machine.eval_run_eq_bind_closeEval M₀ Z
  have hright : findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x =
      M₀.init.eval.bind fun s => (Machine.closeEval (M₀.runFrom Z s)).map fun r =>
        decide (∃ p ∈ (r.2.2 : ZKWitnessState X W).proved, R p.2 x) := by
    have hany (o : Option (X × W)) : ((o.map Prod.snd).any fun w => decide (R w x)) =
        decide (∃ p ∈ o, R p.2 x) := by
      rcases o with _ | p <;> simp
    simp only [findsWitness, extractWitness, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_pure,
      PMF.pure_map]
    refine congrArg _ (funext fun s => ?_)
    exact congrArg _ (funext fun r => congrArg PMF.pure (hany _))
  rw [hleft, hright]
  convert Game.succProbability_bind_le_of_imp M₀.init.eval
    (fun s => Machine.closeEval (M₀.runFrom Z s))
    (fun _ r => r.1 = true) (fun _ r => ∃ p ∈ (r.2.2 : ZKWitnessState X W).proved, R p.2 x) ?_
  intro s hs r hr hacc
  exact exists_witness_of_accept R (simulatedProver S₁ κ) S₀ sched κ x w₀ hs hr hacc

/-! ### The trade-off -/

/-- **The bridge between the two corruption cases.** On a valid pair, the ideal execution of the
corrupted-verifier environment is the real execution of the corrupted-prover environment, although
only the former is given the witness. -/
theorem eval_exec_fzk_corruptVerifierEnv [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR)
    (S₁ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR) (w₀ : W) {x : X} {w : W}
    (hxw : R w x) (κ : ℕ) (z₁ z₀ : List Bool) :
    (exec (fzk R).toProtocol S₁ {1} (corruptVerifierEnv π sched x w) κ z₁).eval =
      (exec π (dummyAdversary 2 _ _) {0} (corruptProverEnv S₁ sched w₀ x) κ z₀).eval := by
  rw [eval_exec_corruptProverEnv,
    ← splitRun_fzk_eq_simulatedProver R S₁ sched (zkVerifierSession π) w₀ hxw κ]
  exact Machine.eval_run_link_absorbRight _ _ _

/-- **Witness extraction from plain-model UC zero knowledge.** For every two-party protocol `pi`,
every message schedule, every valid pair `(x, w)`, every corrupted-verifier simulator `S1` and every
corrupted-prover simulator `S0`, the split acceptance probability is at most the probability that
the extractor finds a witness from `x` alone, plus the two distinguishing advantages. -/
theorem zkSplitAcceptProb_le_extract_add_advantage [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] (π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR)
    (S₁ S₀ : ZKSim X W NQ NR) (sched : ZKSchedule X W NQ NR) (w₀ : W) {x : X} {w : W}
    (hxw : R w x) (κ : ℕ) (z₁ z₀ : List Bool) :
    zkSplitAcceptProb π sched κ x w ≤
      Game.succProbability (findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x) +
        advantage π (fzk R).toProtocol (dummyAdversary 2 _ _) S₁ {1}
          (corruptVerifierEnv π sched x w) κ z₁ +
        advantage π (fzk R).toProtocol (dummyAdversary 2 _ _) S₀ {0}
          (corruptProverEnv S₁ sched w₀ x) κ z₀ := by
  rw [zkSplitAcceptProb, ← eval_exec_corruptVerifierEnv π sched x w κ z₁, add_right_comm]
  refine (Game.succProbability_le_add_of_advantage_le
    (g₁ := (exec (fzk R).toProtocol S₁ {1} (corruptVerifierEnv π sched x w) κ z₁).eval)
    le_rfl).trans (add_le_add ?_ le_rfl)
  rw [eval_exec_fzk_corruptVerifierEnv R π S₁ sched w₀ hxw κ z₁ z₀]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans
    (add_le_add (succProbability_ideal_corruptProverEnv_le R S₁ S₀ sched w₀ x κ z₀) le_rfl)

/-! ### Call budgets -/

/-- The split experiment makes two calls more than the schedule. -/
private theorem isQueryBounded_zkSplitProgram [DecidableEq X] {sched : ZKSchedule X W NQ NR}
    {κ q : ℕ} {x : X} (h : OracleComp.IsQueryBounded (sched κ x) q) (w : W) :
    OracleComp.IsQueryBounded (zkSplitProgram sched κ x w) (q + 2) := by
  have hq : q + 2 = 1 + (q + (1 + 0)) := by omega
  rw [hq]
  exact (OracleComp.IsCostBounded.query _).bind fun _ => h.bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Call budget of the corrupted-verifier environment when the honest verifier of `pi` makes at most
`tV` calls per activation. -/
private theorem isQueryBounded_corruptVerifierEnv [DecidableEq X]
    {π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR} {sched : ZKSchedule X W NQ NR} {κ q tV : ℕ}
    {x : X} (hV : (π κ {0}).IsBounded tV) (h : OracleComp.IsQueryBounded (sched κ x) q) (w : W)
    (z : List Bool) :
    OracleComp.IsQueryBounded (corruptVerifierEnv π sched x w κ z)
      (tV + (q + 2) * max tV 1) :=
  Machine.isQueryBounded_link_absorbRight (isBounded_routeCorrupt {0} hV)
    (isQueryBounded_zkSplitProgram h w)

/-- Call budget of the corrupted-prover environment when the corrupted-verifier simulator makes at
most `t1` calls per activation. -/
private theorem isQueryBounded_corruptProverEnv [DecidableEq X] {S₁ : ZKSim X W NQ NR}
    {sched : ZKSchedule X W NQ NR} {κ q t₁ : ℕ} {x : X} (hS : (S₁ κ {1}).IsBounded t₁)
    (h : OracleComp.IsQueryBounded (sched κ x) q) (w₀ : W) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptProverEnv S₁ sched w₀ x κ z)
      (t₁ + (q + 2) * max t₁ 1) := by
  have hP : (simulatedProver S₁ κ).IsBounded t₁ := by
    simpa [simulatedProver] using
      isBounded_execMachine (fzk_isBounded (fun (_ : W) (_ : X) => True) κ {1}) hS
  exact Machine.isQueryBounded_link_absorbLeft hP (isQueryBounded_zkSplitProgram h w₀)

/-- The extractor draws at most `t0 + (t1 + (q + 2) * max t1 1) * max t0 1` samples. This counts
samples, not running time. -/
theorem isQueryBounded_extractWitness [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] {S₁ S₀ : ZKSim X W NQ NR} {sched : ZKSchedule X W NQ NR}
    {κ q t₁ t₀ : ℕ} {x : X} (hS₁ : (S₁ κ {1}).IsBounded t₁) (hS₀ : (S₀ κ {0}).IsBounded t₀)
    (h : OracleComp.IsQueryBounded (sched κ x) q) (w₀ : W) :
    (extractWitness R S₁ S₀ sched w₀ κ x).IsQueryBounded
      (t₀ + (t₁ + (q + 2) * max t₁ 1) * max t₀ 1) := by
  have hM : (execMachine (fzk R).toProtocol S₀ κ {0}).IsBounded t₀ := by
    simpa using isBounded_execMachine (fzk_isBounded R κ {0}) hS₀
  refine hM.1.bind fun s => ?_
  have hrun := Machine.isQueryBounded_closeProgram (isQueryBounded_runFrom_max hM.2
    (isQueryBounded_corruptProverEnv hS₁ h w₀ []) s)
  rw [bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hrun

/-! ### Concrete security form -/

/-- **Concrete form of the trade-off.** If `pi` and `S1` are query-bounded indistinguishable from
`fzk R` with error `eps1` when the verifier is corrupted, and `pi` and `S0` with error `eps0` when
the prover is corrupted, then for every valid pair the split acceptance probability is at most the
success probability of the extractor plus `eps1` and `eps0` at the call budgets of the two
environments. -/
theorem zkSplitAcceptProb_le_of_indistinguishableWithin [DecidableEq X] (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] {π : Protocol 2 (ZKInput X W) (ZKOutput X) NQ NR}
    {S₁ S₀ : ZKSim X W NQ NR} {sched : ZKSchedule X W NQ NR} (w₀ : W) {x : X} {w : W}
    (hxw : R w x) {κ q tV t₁ : ℕ} (z : List Bool) (hV : (π κ {0}).IsBounded tV)
    (hS : (S₁ κ {1}).IsBounded t₁) (h : OracleComp.IsQueryBounded (sched κ x) q)
    {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h₁ : Game.IndistinguishableWithin
      (fun (Z : ZKEnvironment X W NQ NR) κ' => (exec π (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fzk R).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' m Z => OracleComp.IsQueryBounded (Z κ' z) m) ε₁)
    (h₀ : Game.IndistinguishableWithin
      (fun (Z : ZKEnvironment X W NQ NR) κ' => (exec π (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fzk R).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' m Z => OracleComp.IsQueryBounded (Z κ' z) m) ε₀) :
    zkSplitAcceptProb π sched κ x w ≤
      Game.succProbability (findsWitness R (extractWitness R S₁ S₀ sched w₀ κ x) x) +
        ε₁ κ (tV + (q + 2) * max tV 1) + ε₀ κ (t₁ + (q + 2) * max t₁ 1) :=
  (zkSplitAcceptProb_le_extract_add_advantage R π S₁ S₀ sched w₀ hxw κ z z).trans
    (add_le_add (add_le_add le_rfl
      (h₁ κ _ _ (isQueryBounded_corruptVerifierEnv hV h w z)))
      (h₀ κ _ _ (isQueryBounded_corruptProverEnv hS h w₀ z)))

end Split

end Cslib.Crypto.Protocols.UC
