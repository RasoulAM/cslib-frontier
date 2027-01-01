/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption.Defs
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Unauthenticated-Network Impossibility for Ideal Symmetric AE (`fae`)

This module proves original concrete quantitative trade-offs and statistical call-bounded UC
impossibility theorems at `C = empty` (both sender `0` and receiver `1` honest) for any plain-model
unauthenticated-network protocol `PlainAEProtocol` (`Defs.lean`) targeting `fae validMsg` or
`faeFixedLen` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthenticatedEncryption.lean`).

## Impersonation / forgery attack

In the real execution against `dummyAdversary` at `C = empty`, `forgeAEEnv P preSched postSched msg`
never activates honest party `0`. Instead it simulates sender `0` locally using `P.init0`,
`P.send0`, `P.recv0`, and `P.onInput0`, interacting solely with honest receiver `1` via the
unauthenticated network queries `step1To0` and `deliverTo1` along `preSched` and `postSched`, and
then polls receiver `1`. Because `P.init0` and `P.init1` are independent and the initial network
state is empty, the real execution distribution of `forgeAEEnv` coincides identically with
`P.acceptGame` (`eval_exec_real_forgeAEEnv`, matching `eval_exec_real_honestAEEnv`).

In the ideal execution against `fae validMsg` at `C = empty`, because party `0` is never given a
`send` input, `pending0 = none`, `table = []`, and `ready1` is either `none` or `some (.tableRef
c)` after every adversary activation (for every simulator `S`, even computationally unbounded).
Polling party `1` can therefore never return `some (.received (some m))`, so `forgeAEEnv` outputs
`false` with probability `1` (`eval_exec_fae_forgeAEEnv_eq_pure_false`).

## Contrast with pre-shared-key realization

When pre-shared symmetric key setup is available (`aeProtocol` with `getKey` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSymmetricAE.lean`), `emulatesOn_aeProtocol`
realizes `faeFixedLen` computationally under `SymmetricCipher.RealIdealAE` (and
`emulatesOn_prfEncryptThenMAC` from a PRF). Without setup over an unauthenticated network, even a
multi-round handshake-then-encrypt protocol cannot prevent active impersonation against receiver
`1`.

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeAEEnv`), and `TypedPush` counts only external queries
  (`isExtQueryBounded_forgeAEEnv`).
- If `P` is PPT, the same impersonation adversary is also PPT, so the attack carries over
  conceptually to computational UC; only the statistical call-bounded theorem is formalized here.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainAEProtocol.toProtocol` never overwrites an honest party's local I/O output.
- Closed non-vacuous `private example` witnesses instantiate `plainForwardAEProtocol` (`acceptProb
  = 1`, against `faeFixedLen`), `halfAEProtocol` (`acceptProb = 1/2`, proving `0 < 1/2 < 1`), a
  two-phase random-mask handshake protocol (`acceptProb = 1`, exercising both `preSched` and
  `postSched`), and a rejecting protocol (`acceptProb = 0`, matching `fae`'s exact `0` baseline).

## Main results

* `Cslib.Crypto.Protocols.UC.AE.eval_exec_real_honestAEEnv`,
  `eval_exec_real_forgeAEEnv`: exact real-world distribution equalities with `acceptGame`.
* `Cslib.Crypto.Protocols.UC.AE.eval_exec_fae_forgeAEEnv_eq_pure_false`: exact ideal
  `PMF.pure false` law against `fae validMsg` for every simulator `S` (even unbounded).
* `Cslib.Crypto.Protocols.UC.AE.advantage_forgeAEEnv_eq_acceptProb`,
  `not_emulatesDummyWithin_fae`, `not_realizesWithin_fae`, `not_realizes_fae`: exact quantitative
  advantage identity and concrete/asymptotic statistical UC impossibility against `fae validMsg`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and unauthenticated-network setup limitations.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020]: Section 5.2.1,
  Definition 5.4 (background context for authenticated encryption).
-/

namespace Cslib.Crypto.Protocols.UC.AE

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Exact real-world execution laws -/

private def plainAESt {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ)
    (s0 : S0) (s1 : S1) :
    (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).State :=
  (s0, s1)

private theorem runFrom_plain_inl {S0 S1 Msg α : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ)
    (i : Fin 2) (x : AEInput)
    (k : Option AEOutput → ProbOracleComp
      (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainAESt P κ s0 s1)) =
      if i = 0 then
        (P.onInput0 κ x s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainAESt P κ p.2 s1))
      else
        (P.onInput1 κ x s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainAESt P κ s0 p.2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  have hstep : Machine.closeEval
      (((P.toProtocol κ ∅).handle (Sum.inl (i, x))).run (plainAESt P κ s0 s1)) =
    if i = 0 then (P.onInput0 κ x s0).eval.bind fun p => PMF.pure (p.1, plainAESt P κ p.2 s1)
    else (P.onInput1 κ x s1).eval.bind fun p => PMF.pure (p.1, plainAESt P κ s0 p.2) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, PlainAEProtocol.toProtocol, plainAESt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    · simp only [hi, ↓reduceIte, PlainAEProtocol.toProtocol, plainAESt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput0 κ x s0).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainAESt P κ p.2 s1) _))
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput1 κ x s1).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainAESt P κ s0 p.2) _))

private theorem runFrom_plain_inr {S0 S1 Msg α : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ)
    (nq : PlainAENetQ Msg)
    (k : RoutedNetR AEOutput (Option Msg) → ProbOracleComp
      (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainAESt P κ s0 s1)) =
      match nq with
      | .step0To1 =>
        (P.send0 κ s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainAESt P κ p.2 s1))
      | .deliverTo1 m =>
        (P.recv1 κ m s1).eval.bind fun s1' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainAESt P κ s0 s1'))
      | .step1To0 =>
        (P.send1 κ s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainAESt P κ s0 p.2))
      | .deliverTo0 m =>
        (P.recv0 κ m s0).eval.bind fun s0' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainAESt P κ s0' s1)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr nq))).run (plainAESt P κ s0 s1)) =
    match nq with
    | .step0To1 =>
      (P.send0 κ s0).eval.bind fun p => PMF.pure (Sum.inr p.1, plainAESt P κ p.2 s1)
    | .deliverTo1 m =>
      (P.recv1 κ m s1).eval.bind fun s1' => PMF.pure (Sum.inr none, plainAESt P κ s0 s1')
    | .step1To0 =>
      (P.send1 κ s1).eval.bind fun p => PMF.pure (Sum.inr p.1, plainAESt P κ s0 p.2)
    | .deliverTo0 m =>
      (P.recv0 κ m s0).eval.bind fun s0' => PMF.pure (Sum.inr none, plainAESt P κ s0' s1) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) (P.toProtocol κ ∅) nq
      (s0, s1)).trans ?_
    cases nq <;>
      simp only [PlainAEProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

private theorem runFrom_runHonestSched {S0 S1 Msg α : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AERelayDir)
    (k : Unit → ProbOracleComp
      (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched Msg sched >>= k) (plainAESt P κ s0 s1)) =
      (runDirectSched P κ sched s0 s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k ()) (plainAESt P κ p.1 p.2)) := by
  induction sched generalizing s0 s1 with
  | nil =>
    simp only [runHonestSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toSender =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

private theorem runFrom_runForgeSched {S0 S1 Msg α : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ)
    (sched : List AERelayDir)
    (k : S0 → ProbOracleComp
      (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) α)
    (s0Unused s0Local : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runForgeSched P κ sched s0Local >>= k) (plainAESt P κ s0Unused s1)) =
      (runDirectSched P κ sched s0Local s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.1) (plainAESt P κ s0Unused p.2)) := by
  induction sched generalizing s0Local s1 with
  | nil =>
    simp only [runForgeSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      simp only [runForgeSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toSender =>
      simp only [runForgeSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0Local s1'
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

/-- Exact real-world execution law of `honestAEEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`. -/
public theorem eval_exec_real_honestAEEnv {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (honestAEEnv Msg preSched postSched msg) κ z).eval =
      P.acceptGame κ (preSched κ) (postSched κ) (msg κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainAESt P κ s0 s1)) from rfl]
  simp only [PlainAEProtocol.acceptGame, honestAEEnv,
    ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  refine (PMF.pure_bind (plainAESt P κ s0 s1) _).trans ?_
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom _
    (plainAESt P κ s0 s1))).map Prod.fst = _
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of the active impersonation environment `forgeAEEnv` against
`P.toProtocol` and `dummyAdversary` at `C = empty`: identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeAEEnv {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (forgeAEEnv P preSched postSched msg) κ z).eval =
      P.acceptGame κ (preSched κ) (postSched κ) (msg κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainAESt P κ s0 s1)) from rfl]
  simp only [PlainAEProtocol.acceptGame, forgeAEEnv,
    ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure]
  have hinner (s0Unused : S0) (s1 : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let s0 ← ProbOracleComp.sample (P.init0 κ)
          let s0 ← runForgeSched P κ (preSched κ) s0
          let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.send (msg κ)) s0)
          let _ ← runForgeSched P κ (postSched κ) s0
          let out ← queryParty 1 .poll
          pure (decide (out = some (.received (some (msg κ))))))
        (plainAESt P κ s0Unused s1))).map Prod.fst =
      (P.init0 κ).eval.bind fun s0 =>
        (runDirectSched P κ (preSched κ) s0 s1).eval.bind fun p =>
          (P.onInput0 κ (.send (msg κ)) p.1).eval.bind fun q =>
            (runDirectSched P κ (postSched κ) q.2 p.2).eval.bind fun r =>
              (P.onInput1 κ .poll r.2).eval.bind fun out =>
                PMF.pure (decide (out.1 = some (.received (some (msg κ))))) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun s0 => ?_)
    rw [runFrom_runForgeSched, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
    rw [runFrom_runForgeSched, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
    rw [runFrom_plain_inl]
    simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  have hbody (s0Unused : S0) :
      (P.init1 κ).eval.bind (fun s1 =>
        (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
          (do
            let s0 ← ProbOracleComp.sample (P.init0 κ)
            let s0 ← runForgeSched P κ (preSched κ) s0
            let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.send (msg κ)) s0)
            let _ ← runForgeSched P κ (postSched κ) s0
            let out ← queryParty 1 .poll
            pure (decide (out = some (.received (some (msg κ))))))
          (plainAESt P κ s0Unused s1))).map Prod.fst) =
      (P.init0 κ).eval.bind fun s0 => (P.init1 κ).eval.bind fun s1 =>
        (runDirectSched P κ (preSched κ) s0 s1).eval.bind fun p =>
          (P.onInput0 κ (.send (msg κ)) p.1).eval.bind fun q =>
            (runDirectSched P κ (postSched κ) q.2 p.2).eval.bind fun r =>
              (P.onInput1 κ .poll r.2).eval.bind fun out =>
                PMF.pure (decide (out.1 = some (.received (some (msg κ))))) := by
    simp_rw [hinner s0Unused]
    exact PMF.bind_comm _ _ _
  refine (congrArg (PMF.bind _) (funext fun s0Unused => ?_)).trans (PMF.bind_const _ _)
  rw [← hbody s0Unused]
  refine congrArg (PMF.bind _) (funext fun s1 => ?_)
  exact PMF.pure_bind (plainAESt P κ s0Unused s1) _

/-! ### Ideal-world zero forgery against `fae` -/

private structure AEForgeInv (s : AEState) : Prop where
  notCorrupt : s.anyCorrupt = false
  noPending : s.pending0 = none
  emptyTable : s.table = []
  readyNoneOrRef : s.ready1 = none ∨ ∃ c, s.ready1 = some (.tableRef c)

private theorem AEForgeInv.onBackdoor (validMsg : ℕ → List Bool → Bool) {s : AEState}
    (hs : AEForgeInv s) (q : AEBackQ) :
    AEForgeInv (AEState.backdoor validMsg q s).2 := by
  cases q with
  | readPendingSend => exact hs
  | deliverSend c =>
    dsimp only [AEState.backdoor]
    rw [hs.noPending]
    exact hs
  | deliverRecv c m? =>
    refine ⟨hs.notCorrupt, hs.noPending, hs.emptyTable, Or.inr ⟨c, ?_⟩⟩
    simp only [AEState.backdoor, hs.notCorrupt, Bool.false_eq_true, ↓reduceIte]

private theorem AEForgeInv.onInput1 (validMsg : ℕ → List Bool → Bool) {s : AEState}
    (hs : AEForgeInv s) (x : AEInput) :
    AEForgeInv (AEState.input validMsg 1 x s).2 ∧
      ∀ m : List Bool, (AEState.input validMsg 1 x s).1 ≠ some (.received (some m)) := by
  cases x with
  | send _ => exact ⟨hs, fun _ => by simp [AEState.input]⟩
  | poll =>
    rcases hs.readyNoneOrRef with hr | ⟨c, hr⟩
    · exact ⟨by simpa [AEState.input, hr] using hs, fun _ => by simp [AEState.input, hr]⟩
    · refine ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, fun _ => ?_⟩
      all_goals simp [AEState.input, hr, hs.notCorrupt, hs.noPending, hs.emptyTable,
        AEReady1.resolve]

private def faeSt {AdvQ AdvR : Type} (validMsg : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (κ : ℕ) (sA : (S κ ∅).State) (sP : AEState) :
    (execMachine (fae validMsg).toProtocol S κ ∅).State := (sA, sP)

private theorem fae_adv_step_inv {AdvQ AdvR : Type} (validMsg : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (sA : (S κ ∅).State) (sP : AEState)
    {r : AdvR} {sA' : (S κ ∅).State} {sP' : AEState}
    (hr : (r, faeSt validMsg S κ sA' sP') ∈ (Machine.closeEval
      (((execMachine (fae validMsg).toProtocol S κ ∅).handle (.inr aq)).run
        (faeSt validMsg S κ sA sP))).support)
    (hs : AEForgeInv sP) : AEForgeInv sP' := by
  rw [execMachine_handle_inr, Machine.closeEval_map] at hr
  supp_cases hr with ⟨⟨⟨_, _⟩, sP''⟩, hz, heq⟩
  cases heq
  rw [closeEval_runFrom_liftNet] at hz
  refine ProbOracleComp.runWith_invariant
    (oracle := fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) ((fae validMsg).toProtocol κ ∅)).handle
        (.inr q)).run t))
    (invariant := AEForgeInv) (fun q t ht _ t' hy => ?_) (((S κ ∅).handle aq).run sA) sP hs
    _ sP'' hz
  rcases q with ⟨i, _⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty i),
      StateT.run_pure, Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht
  · rw [corruptRouter_handle_inr_inr] at hy
    change _ ∈ (Machine.closeEval
      (pure (Sum.inr (AEState.backdoor validMsg bq t).1,
        (AEState.backdoor validMsg bq t).2))).support at hy
    rw [Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht.onBackdoor validMsg bq

private theorem fae_party1_step {AdvQ AdvR α : Type} (validMsg : ℕ → List Bool → Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (κ : ℕ) (x : AEInput)
    (k : Option AEOutput → ProbOracleComp (execSpec 2 AEInput AEOutput AdvQ AdvR) α)
    (sA : (S κ ∅).State) (sP : AEState) :
    Machine.closeEval ((execMachine (fae validMsg).toProtocol S κ ∅).runFrom
        (queryParty 1 x >>= k) (faeSt validMsg S κ sA sP)) =
      Machine.closeEval ((execMachine (fae validMsg).toProtocol S κ ∅).runFrom
        (k (AEState.input validMsg 1 x sP).1)
        (faeSt validMsg S κ sA (AEState.input validMsg 1 x sP).2)) := by
  refine Machine.closeEval_runFrom_query_pure _ (Sum.inl (1, x)) (faeSt validMsg S κ sA sP) _ _ k ?_
  rw [execMachine_handle_inl_of_notMem (fae validMsg).toProtocol S κ ∅ (Finset.notMem_empty 1),
    Machine.closeEval_map]
  refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
  dsimp only [fae, IdealFunctionality.toProtocol, StateT.run, faeSt]
  rw [ProbComp.eval_pure, PMF.pure_map]

private theorem fae_runForgeSched_inv {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
    (κ : ℕ) (sched : List AERelayDir)
    (s0 : S0) (sA : (S κ ∅).State) (sP : AEState) (hs : AEForgeInv sP)
    {s0' : S0} {sA' : (S κ ∅).State} {sP' : AEState}
    (hmem : (s0', faeSt validMsg S κ sA' sP') ∈
      (Machine.closeEval ((execMachine (fae validMsg).toProtocol S κ ∅).runFrom
        (runForgeSched P κ sched s0) (faeSt validMsg S κ sA sP))).support) :
    AEForgeInv sP' := by
  induction sched generalizing s0 sA sP with
  | nil =>
    rw [runForgeSched, Machine.runFrom_pure, Machine.closeEval_pure] at hmem
    exact (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2).2 ▸ hs
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      rw [runForgeSched, Machine.closeEval_runFrom_sample_bind] at hmem
      supp_cases hmem with ⟨⟨m?, s0Next⟩, _, hmem⟩
      cases m? with
      | none => exact ih s0Next sA sP hs hmem
      | some m =>
        dsimp only at hmem
        rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hmem
        supp_cases hmem with ⟨⟨_, st1⟩, hstep, hmem⟩
        exact ih s0Next st1.1 st1.2 (fae_adv_step_inv validMsg S κ _ sA sP hstep hs) hmem
    | toSender =>
      rw [runForgeSched, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeEval_bind] at hmem
      supp_cases hmem with ⟨⟨r, st1⟩, hstep, hmem⟩
      have hInv1 := fae_adv_step_inv validMsg S κ _ sA sP hstep hs
      rcases r with _ | (_ | m)
      · exact ih s0 st1.1 st1.2 hInv1 hmem
      · exact ih s0 st1.1 st1.2 hInv1 hmem
      · rw [Machine.closeEval_runFrom_sample_bind] at hmem
        supp_cases hmem with ⟨s0Next, _, hmem⟩
        exact ih s0Next st1.1 st1.2 hInv1 hmem

/-- Exact ideal-world distribution: against `fae validMsg` at `C = empty`, every simulator `S`
(even computationally unbounded) makes `forgeAEEnv` output `false` with probability `1`. -/
public theorem eval_exec_fae_forgeAEEnv_eq_pure_false {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    (exec (fae validMsg).toProtocol S ∅ (forgeAEEnv P preSched postSched msg) κ z).eval =
      PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
      ProbComp.eval_map] at hb
    supp_cases hb with ⟨st₀, hst₀, out, hout, rfl⟩
    let sA₀ : (S κ ∅).State := st₀.1
    let sP₀ : AEState := st₀.2
    have hP₀ : sP₀ = { secParam := κ, anyCorrupt := false } := by
      have hm : sP₀ ∈ (PMF.pure ({ secParam := κ, anyCorrupt := false } : AEState)).support :=
        (mem_support_execMachine_init hst₀).2
      exact (PMF.mem_support_pure_iff _ _).mp hm
    have hInv₀ : AEForgeInv sP₀ :=
      ⟨by simp [hP₀], by simp [hP₀], by simp [hP₀], Or.inl (by simp [hP₀])⟩
    change out ∈ (Machine.closeEval ((execMachine (fae validMsg).toProtocol S κ ∅).runFrom
      (forgeAEEnv P preSched postSched msg κ z) (faeSt validMsg S κ sA₀ sP₀))).support at hout
    dsimp only [forgeAEEnv] at hout
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨s0, _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨s0₁, st₁⟩, hpre, hout⟩
    have hInv₁ := fae_runForgeSched_inv validMsg P S κ (preSched κ) s0 sA₀ sP₀ hInv₀ hpre
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨⟨_, s0₂⟩, _, hout⟩
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hout
    supp_cases hout with ⟨⟨_, st₂⟩, hpost, hout⟩
    have hInv₂ := fae_runForgeSched_inv validMsg P S κ (postSched κ) s0₂ st₁.1 st₁.2 hInv₁ hpost
    dsimp only at hout
    let sA₂ : (S κ ∅).State := st₂.1
    let sP₂ : AEState := st₂.2
    change out ∈ (Machine.closeEval ((execMachine (fae validMsg).toProtocol S κ ∅).runFrom
      (queryParty 1 .poll >>= fun o =>
        pure (decide (o = some (.received (some (msg κ))))))
      (faeSt validMsg S κ sA₂ sP₂))).support at hout
    rw [fae_party1_step] at hout
    simp only [Machine.runFrom_pure, Machine.closeEval_pure] at hout
    have hEq := congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
    have hne := (hInv₂.onInput1 validMsg .poll).2 (msg κ)
    simpa [hEq, hne]

/-! ### Quantitative advantage identity and UC impossibility -/

/-- Exact distinguishing advantage of `forgeAEEnv` at `C = empty` equals `P.acceptProb` for every
simulator `S` (even computationally unbounded). -/
public theorem advantage_forgeAEEnv_eq_acceptProb {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fae validMsg).toProtocol (dummyAdversary 2 _ _) S ∅
        (forgeAEEnv P preSched postSched msg) κ z =
      P.acceptProb κ (preSched κ) (postSched κ) (msg κ) := by
  rw [advantage, eval_exec_real_forgeAEEnv, eval_exec_fae_forgeAEEnv_eq_pure_false,
    Game.advantage_pure_false, PlainAEProtocol.acceptProb]

/-- Concrete statistical impossibility against the dummy adversary for `P.toProtocol` realizing
`fae validMsg`. -/
public theorem not_emulatesDummyWithin_fae {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : List AERelayDir) (msg : List Bool)
    (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {t0 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0)
    (hIn0 : ∀ s, (P.onInput0 κ (.send msg) s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hq : t0 + (preSched.length + postSched.length + 1) * (tStep + 1) ≤ q.eval κ)
    (hgap : err q κ < P.acceptProb κ preSched postSched msg) :
    ¬ EmulatesDummyWithin P.toProtocol (fae validMsg).toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  let Z : Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then
        forgeAEEnv P (fun _ => preSched) (fun _ => postSched) (fun _ => msg) κ' z
      else pure false
  have hZ : Z.PolyBounded q := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [Z, ↓reduceIte] using
        (isQueryBounded_forgeAEEnv P (fun _ => preSched) (fun _ => postSched)
          (fun _ => msg) κ' z' h0 hIn0 hS0 hR0).mono hq
    · simp only [Z, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle := hadv ∅ Z q hZ κ []
  dsimp only [Z] at hle
  simp only [advantage, exec, ↓reduceIte] at hle
  change advantage P.toProtocol (fae validMsg).toProtocol (dummyAdversary 2 _ _) S ∅
      (forgeAEEnv P (fun _ => preSched) (fun _ => postSched) (fun _ => msg)) κ [] ≤ err q κ at hle
  rw [advantage_forgeAEEnv_eq_acceptProb] at hle
  exact not_lt_of_ge hle hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `P.toProtocol` realizing
`fae validMsg`. -/
public theorem not_realizesWithin_fae {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : List AERelayDir) (msg : List Bool)
    (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {t0 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0)
    (hIn0 : ∀ s, (P.onInput0 κ (.send msg) s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hq : t0 + (preSched.length + postSched.length + 1) * (tStep + 1) ≤ q.eval κ)
    (hgap : err 1 q κ < P.acceptProb κ preSched postSched msg) :
    ¬ RealizesWithin P.toProtocol (fae validMsg) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fae validMsg P preSched postSched msg pD q (err 1) κ
      h0 hIn0 hS0 hR0 hq hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `P.toProtocol` realizing
`fae validMsg`: no plain-model unauthenticated-network protocol with polynomial-call sender and
polynomial-length relay schedule whose delivery probability is eventually bounded below by a
positive constant `c` statistically UC-realizes `fae validMsg`. -/
public theorem not_realizes_fae {S0 S1 Msg : Type}
    (validMsg : ℕ → List Bool → Bool) (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ s, (P.onInput0 κ (.send (msg κ)) s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Realizes P.toProtocol (fae validMsg) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (p0 + pB * (pStep + 1))
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, h2⟩ := (hacc.and hsmall).exists
  have hle := hadv ∅ (forgeAEEnv P preSched postSched msg) (fun κ' z' =>
    (isQueryBounded_forgeAEEnv P preSched postSched msg κ' z'
      (h0 κ') (hIn0 κ') (hS0 κ') (hR0 κ')).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ')) _) κ []
  rw [advantage_forgeAEEnv_eq_acceptProb] at hle
  exact not_lt_of_ge (h1.trans hle) h2

/-! ### Concrete witness protocols and closed non-vacuous examples -/

/-- Simple forwarding plain-model AE protocol (`acceptProb = 1` along `([], [.toRecv])`). -/
private def plainForwardAEProtocol :
    PlainAEProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, some m)
    | .poll => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .poll => pure (s.map fun m => .received (some m), none)
    | .send _ => pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

/-- Half-accepting plain-model AE protocol (`acceptProb = 1/2` along `([], [.toRecv])`): sender
`0` forwards `m` with probability `1/2` and drops it otherwise. -/
private noncomputable def halfAEProtocol :
    PlainAEProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, some m)
    | .poll => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .poll => pure (s.map fun m => .received (some m), none)
    | .send _ => pure (none, s)
  send0 _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

/-- Exact delivery probability `1` for `plainForwardAEProtocol`. -/
private theorem plainForwardAEProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    plainForwardAEProtocol.acceptProb κ [] [.toRecv] m = 1 := by
  rw [PlainAEProtocol.acceptProb, PlainAEProtocol.acceptGame]
  have h : (ProbComp.eval do
      let s0 ← plainForwardAEProtocol.init0 κ
      let s1 ← plainForwardAEProtocol.init1 κ
      let (s0, s1) ← runDirectSched plainForwardAEProtocol κ [] s0 s1
      let (_, s0) ← plainForwardAEProtocol.onInput0 κ (.send m) s0
      let (_, s1) ← runDirectSched plainForwardAEProtocol κ [.toRecv] s0 s1
      let (out, _) ← plainForwardAEProtocol.onInput1 κ .poll s1
      pure (decide (out = some (.received (some m))))) = PMF.pure true := by
    simp [plainForwardAEProtocol, runDirectSched]
  rw [h]
  exact Game.succProbability_pure_true

/-- Exact delivery probability `1/2` for `halfAEProtocol`. -/
private theorem halfAEProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    halfAEProtocol.acceptProb κ [] [.toRecv] m = (1 / 2 : ℝ≥0) := by
  rw [PlainAEProtocol.acceptProb, PlainAEProtocol.acceptGame]
  have h : (ProbComp.eval do
      let s0 ← halfAEProtocol.init0 κ
      let s1 ← halfAEProtocol.init1 κ
      let (s0, s1) ← runDirectSched halfAEProtocol κ [] s0 s1
      let (_, s0) ← halfAEProtocol.onInput0 κ (.send m) s0
      let (_, s1) ← runDirectSched halfAEProtocol κ [.toRecv] s0 s1
      let (out, _) ← halfAEProtocol.onInput1 κ .poll s1
      pure (decide (out = some (.received (some m))))) =
      (ProbComp.uniform Bool).eval := by
    simp only [halfAEProtocol, runDirectSched, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp
  rw [h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private def rejectAEProtocol :
    PlainAEProtocol (Option (List Bool)) Unit (List Bool) where
  init0 _ := pure none
  init1 _ := pure ()
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, some m)
    | .poll => pure (none, s)
  onInput1 _ _ s := pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ _ s := pure s

private noncomputable def handshakeAEProtocol :
    PlainAEProtocol (Option Bool × Option (List Bool))
      (Option Bool × Option (List Bool)) (Bool × Bool × List Bool) where
  init0 _ := pure (none, none)
  init1 _ := pure (none, none)
  onInput0 _ x s :=
    match x with
    | .send m => pure (none, (s.1, some m))
    | .poll => pure (none, s)
  onInput1 _ x s :=
    match x with
    | .poll => pure (s.2.map fun m => .received (some m), (s.1, none))
    | .send _ => pure (none, s)
  send0 _ s :=
    match s.1, s.2 with
    | none, _ => do
      let k ← ProbComp.uniform Bool
      pure (some (false, k, []), (some k, s.2))
    | some k, some m => pure (some (true, false, m.map (xor k)), (some k, none))
    | some _, none => pure (none, s)
  recv0 _ _ s := pure s
  send1 _ s :=
    match s.1 with
    | some k => pure (some (false, k, []), s)
    | none => pure (none, s)
  recv1 _ msg s :=
    match msg.1 with
    | false => pure (some msg.2.1, s.2)
    | true => pure (s.1, some (msg.2.2.map (xor (s.1.getD false))))

-- Closed asymptotic impossibility witness against `faeFixedLen` on valid `kappa`-bit messages.
private example :
    ¬ Realizes plainForwardAEProtocol.toProtocol faeFixedLen :=
  not_realizes_fae _ plainForwardAEProtocol (fun _ => []) (fun _ => [.toRecv])
    (fun κ => List.replicate κ false) (0 : Polynomial ℕ) (0 : Polynomial ℕ) (2 : Polynomial ℕ)
    (fun _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ s => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ => by simp) (c := 1) one_pos
    (Filter.Eventually.of_forall fun κ => by rw [plainForwardAEProtocol_acceptProb])

-- Closed fractional witness (`0 < 1/2 < 1`, refuting `EmulatesDummyWithin` at error `1/4`).
private example :
    0 < halfAEProtocol.acceptProb 0 [] [.toRecv] [] ∧
      halfAEProtocol.acceptProb 0 [] [.toRecv] [] < 1 ∧
      ¬ EmulatesDummyWithin halfAEProtocol.toProtocol faeFixedLen.toProtocol 0
          (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by rw [halfAEProtocol_acceptProb]; norm_num,
   by rw [halfAEProtocol_acceptProb]; norm_num,
   not_emulatesDummyWithin_fae _ halfAEProtocol [] [.toRecv] []
     0 (4 : Polynomial ℕ) (fun _ _ => (1 / 4 : ℝ≥0)) 0
     (by exact OracleComp.IsCostBounded.pure _ 0)
     (fun s => OracleComp.IsCostBounded.pure _ 1)
     (fun _ => (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
       OracleComp.IsCostBounded.pure _ 0)
     (fun _ _ => OracleComp.IsCostBounded.pure _ 1)
     (by simp)
     (by rw [halfAEProtocol_acceptProb]; norm_num)⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fae`'s exact `0` baseline).
private example :
    rejectAEProtocol.acceptProb 0 [] [.toRecv] [] = 0 := by
  rw [PlainAEProtocol.acceptProb, PlainAEProtocol.acceptGame]
  have h : (ProbComp.eval do
      let s0 ← rejectAEProtocol.init0 0
      let s1 ← rejectAEProtocol.init1 0
      let (s0, s1) ← runDirectSched rejectAEProtocol 0 [] s0 s1
      let (_, s0) ← rejectAEProtocol.onInput0 0 (.send []) s0
      let (_, s1) ← runDirectSched rejectAEProtocol 0 [.toRecv] s0 s1
      let (out, _) ← rejectAEProtocol.onInput1 0 .poll s1
      pure (decide (out = some (.received (some []))))) = PMF.pure false := by
    simp [rejectAEProtocol, runDirectSched]
  rw [h]
  exact Game.succProbability_pure_false

-- Closed multi-phase handshake witness (`preSched = [.toRecv, .toSender]`,
-- `postSched = [.toRecv]`), using a fresh random mask `k` echoed during `preSched`.
private example :
    ¬ Realizes handshakeAEProtocol.toProtocol faeFixedLen :=
  not_realizes_fae _ handshakeAEProtocol (fun _ => [.toRecv, .toSender]) (fun _ => [.toRecv])
    (fun κ => List.replicate κ false) (0 : Polynomial ℕ) (1 : Polynomial ℕ) (4 : Polynomial ℕ)
    (fun _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ s => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ s => by
      simp only [Polynomial.eval_one]
      rcases s with ⟨_ | k, _ | m⟩
      · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ _ _ => by
      rw [Polynomial.eval_one]
      exact OracleComp.IsCostBounded.pure _ 1)
    (fun _ => by simp) (c := 1) one_pos
    (Filter.Eventually.of_forall fun κ => by
      rw [PlainAEProtocol.acceptProb, PlainAEProtocol.acceptGame]
      have h : (ProbComp.eval do
          let s0 ← handshakeAEProtocol.init0 κ
          let s1 ← handshakeAEProtocol.init1 κ
          let (s0, s1) ← runDirectSched handshakeAEProtocol κ [.toRecv, .toSender] s0 s1
          let (_, s0) ← handshakeAEProtocol.onInput0 κ (.send (List.replicate κ false)) s0
          let (_, s1) ← runDirectSched handshakeAEProtocol κ [.toRecv] s0 s1
          let (out, _) ← handshakeAEProtocol.onInput1 κ .poll s1
          pure (decide (out = some (.received (some (List.replicate κ false)))))) =
          PMF.pure true := by
        simp only [handshakeAEProtocol, runDirectSched, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
        cases k <;> simp
      rw [h, Game.succProbability_pure_true])

end Cslib.Crypto.Protocols.UC.AE
