/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledge
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Interactive plain-model zero-knowledge protocols

`PlainZKProtocol` is the class of two-party message-passing protocols without setup: two parties
with their own states and next-message functions, any number of messages, and no shared randomness,
reference string or subroutine. Its UC protocol uses authenticated channels and leaves the schedule
to the adversary.

For this class the split experiment `zkSplitGame` is the honest run, so the extraction bound applies
to the ordinary completeness probability.

The canonical-witness protocol shows that the bound is sharp and that a computational assumption is
needed for an impossibility. It sends a witness that depends on the statement only. It realizes
`fzk R` perfectly for every `R` in the call-bounded sense of `Realizes`, where local computation is
free, and the extractor then succeeds with probability one.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainZKProtocol`,
  `Cslib.Crypto.Protocols.UC.PlainZKProtocol.toProtocol`: the protocol class and its UC protocol.
* `Cslib.Crypto.Protocols.UC.PlainZKProtocol.acceptProb`: completeness of the honest run.
* `Cslib.Crypto.Protocols.UC.canonicalWitnessProtocol`,
  `Cslib.Crypto.Protocols.UC.canonicalWitnessSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainZKProtocol.zkSplitGame_toProtocol`: split experiment and honest
  run agree.
* `Cslib.Crypto.Protocols.UC.PlainZKProtocol.acceptProb_le_extract_add_advantage`: completeness is
  at most the extraction probability plus the two advantages.
* `Cslib.Crypto.Protocols.UC.canonicalWitnessProtocol_realizes`: every relation is realized in the
  call-bounded model.
* `Cslib.Crypto.Protocols.UC.succProbability_extractWitness_canonicalWitnessSim`: the extraction
  bound is attained.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: authenticated message transmission
  and ideal functionalities. The protocol class and the positive result are library constructions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal

variable {X W Msg : Type}

/-! ### Two-party message-passing protocols -/

/-- An interactive two-party zero-knowledge protocol without setup. The two parties are given by
their own state spaces and next-message functions, with no shared state, reference string or
subroutine. The number of messages is not fixed in advance. -/
structure PlainZKProtocol (X W Msg : Type) : Type 1 where
  /-- Prover states after the prover has started. -/
  PState : Type
  /-- Verifier states. -/
  VState : Type
  /-- The prover's reaction to its input `(x, w)`: refuse it (`none`), or start in some state with
  an optional first message. -/
  start : ℕ → X → W → ProbComp (Option (Option Msg × PState))
  /-- The prover's reaction to a message of the verifier. -/
  respond : ℕ → Msg → PState → ProbComp (Option Msg × PState)
  /-- The verifier's initial state. -/
  verifierInit : ℕ → ProbComp VState
  /-- The verifier's reaction to a message of the prover. -/
  challenge : ℕ → Msg → VState → ProbComp (Option Msg × VState)
  /-- The statement the verifier has accepted, if any. -/
  accepted : VState → Option X

/-- Network queries of a message-passing protocol: read the pending message to either party, or
deliver a message to either party. -/
inductive PlainZKNetQ (Msg : Type) : Type
  | readToVerifier
  | readToProver
  | deliverToVerifier (m : Msg)
  | deliverToProver (m : Msg)
  deriving DecidableEq, Repr

/-- A finite message alphabet gives finitely many network queries. -/
instance [Finite Msg] : Finite (PlainZKNetQ Msg) :=
  .of_surjective (fun q : Bool ⊕ Bool × Msg => match q with
    | .inl false => .readToVerifier
    | .inl true => .readToProver
    | .inr (false, m) => .deliverToVerifier m
    | .inr (true, m) => .deliverToProver m) (by
      rintro (_ | _ | m | m)
      exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩, ⟨.inr (false, m), rfl⟩, ⟨.inr (true, m), rfl⟩])

namespace PlainZKProtocol

/-- Global state of a run: both local states and the pending message in each direction. -/
structure State (P : PlainZKProtocol X W Msg) : Type where
  /-- The prover's state, once started. -/
  prover : Option P.PState := none
  /-- The verifier's state. -/
  verifier : P.VState
  /-- Pending message from the prover to the verifier. -/
  toVerifier : Option Msg := none
  /-- Pending message from the verifier to the prover. -/
  toProver : Option Msg := none

/-- Update the global state with the prover's reaction to its input. -/
@[expose] def State.started {P : PlainZKProtocol X W Msg} (s : P.State) :
    Option (Option Msg × P.PState) → P.State
  | none => s
  | some (m, p) => { s with prover := some p, toVerifier := m }

/-- Compile `P` into a UC protocol with prover `0` and verifier `1`. The code of a corrupted party
is not run. The adversary schedules delivery. A message to an honest party is accepted only if it is
the pending message of an honest sender (authenticated channel) or if the sender is corrupted. -/
@[expose] def toProtocol [DecidableEq Msg] (P : PlainZKProtocol X W Msg) :
    Protocol 2 (ZKInput X W) (ZKOutput X) (PlainZKNetQ Msg) (Option Msg) := fun κ C => {
  State := P.State
  init := (fun v => { verifier := v }) <$> P.verifierInit κ
  handle q s :=
    match q with
    | .inl (i, .prove x w) =>
      if i = 0 ∧ (0 : Fin 2) ∉ C ∧ s.prover.isNone then
        (fun o => (none, s.started o)) <$> ProbOracleComp.sample (P.start κ x w)
      else pure (none, s)
    | .inl (i, .query) =>
      pure (if i = 1 ∧ (1 : Fin 2) ∉ C then (P.accepted s.verifier).map .verified else none, s)
    | .inr .readToVerifier => pure (s.toVerifier, s)
    | .inr .readToProver => pure (s.toProver, s)
    | .inr (.deliverToVerifier m) =>
      if (1 : Fin 2) ∉ C ∧ ((0 : Fin 2) ∈ C ∨ s.toVerifier = some m) then
        (fun r => (none, { s with verifier := r.2, toVerifier := none, toProver := r.1 })) <$>
          ProbOracleComp.sample (P.challenge κ m s.verifier)
      else pure (none, s)
    | .inr (.deliverToProver m) =>
      match s.prover with
      | none => pure (none, s)
      | some p =>
        if (0 : Fin 2) ∉ C ∧ ((1 : Fin 2) ∈ C ∨ s.toProver = some m) then
          (fun r => (none, { s with prover := some r.2, toVerifier := r.1, toProver := none })) <$>
            ProbOracleComp.sample (P.respond κ m p)
        else pure (none, s) }

/-! ### Honest interaction -/

/-- Exchange at most `T` prover messages, starting with the pending prover message `m`, and return
the verifier's final state. -/
@[expose] def interact (P : PlainZKProtocol X W Msg) (κ : ℕ) :
    ℕ → Option Msg → P.PState → P.VState → ProbComp P.VState
  | 0, _, _, v => pure v
  | _ + 1, none, _, v => pure v
  | T + 1, some m, p, v => do
    let r ← P.challenge κ m v
    match r.1 with
    | none => return r.2
    | some c =>
      let t ← P.respond κ c p
      interact P κ T t.1 t.2 r.2

/-- The honest run: the prover on `(x, w)` and the verifier exchange at most `T` prover messages.
The result is the verifier's final state. -/
@[expose] def honestRun (P : PlainZKProtocol X W Msg) (T κ : ℕ) (x : X) (w : W) :
    ProbComp P.VState := do
  let o ← P.start κ x w
  let v ← P.verifierInit κ
  match o with
  | none => pure v
  | some (m, p) => P.interact κ T m p v

/-- The honest experiment succeeds when the verifier has accepted `x` after the honest run. -/
@[expose] noncomputable def acceptGame [DecidableEq X] (P : PlainZKProtocol X W Msg) (T κ : ℕ)
    (x : X) (w : W) : Game :=
  (P.honestRun T κ x w).eval.map fun v => decide (P.accepted v = some x)

/-- Probability that the verifier accepts `x` in the honest experiment. -/
@[expose] noncomputable def acceptProb [DecidableEq X] (P : PlainZKProtocol X W Msg) (T κ : ℕ)
    (x : X) (w : W) : ℝ≥0 :=
  Game.succProbability (P.acceptGame T κ x w)

/-- The schedule that carries at most `T` prover messages and the answers to them. -/
@[expose] def relay (X W Msg : Type) :
    ℕ → ProbOracleComp (zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
      zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg)) PUnit
  | 0 => pure ⟨⟩
  | T + 1 => do
    let m ← ProbOracleComp.query (spec := zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
      zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg)) (.inl (.inr (.inr .readToVerifier)))
    match m with
    | .inr (some m) =>
      let _ ← ProbOracleComp.query (spec := zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
        zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg))
        (.inr (.inr (.inr (.deliverToVerifier m))))
      let c ← ProbOracleComp.query (spec := zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
        zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg)) (.inr (.inr (.inr .readToProver)))
      match c with
      | .inr (some c) =>
        let _ ← ProbOracleComp.query (spec := zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
          zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg))
          (.inl (.inr (.inr (.deliverToProver c))))
        relay X W Msg T
      | _ => pure ⟨⟩
    | _ => pure ⟨⟩

/-- `relay` costs at most four units per prover message for every cost function that charges at most
one unit per call. This covers counting all calls and counting external calls only. -/
theorem isCostBounded_relay {c : _ → ℕ} (hc : ∀ q, c q ≤ 1) (T : ℕ) :
    OracleComp.IsCostBounded c (relay X W Msg T) (4 * T) := by
  have hq (q : _) : OracleComp.IsCostBounded c (ProbOracleComp.query (spec :=
      zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg) ⊕ₒ
        zkSessionSpec X W (PlainZKNetQ Msg) (Option Msg)) q) 1 :=
    (OracleComp.IsCostBounded.query (Sum.inr q)).mono (hc _)
  induction T with
  | zero => exact OracleComp.IsCostBounded.pure _ _
  | succ T ih =>
    have hT : 4 * (T + 1) = 1 + (1 + (1 + (1 + 4 * T))) := by omega
    rw [hT, relay]
    refine (hq _).bind fun m => ?_
    rcases m with _ | _ | m
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    refine (hq _).bind fun _ => (hq _).bind fun c => ?_
    rcases c with _ | _ | c
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    exact (hq _).bind fun _ => ih

section Split

variable [DecidableEq Msg] (P : PlainZKProtocol X W Msg) (κ : ℕ)

private theorem prover_start (x : X) (w : W) (v : P.VState) :
    Machine.closeEval (((zkProverSession P.toProtocol κ).handle (.inl (0, .prove x w))).run
        ({ verifier := v } : P.State)) =
      (P.start κ x w).eval.map fun o => (none, ({ verifier := v } : P.State).started o) := by
  refine (Machine.closeEval_map _ (ProbOracleComp.sample (P.start κ x w))).trans ?_
  rw [Machine.closeEval_sample]
  rfl

private theorem prover_read (s : P.State) :
    Machine.closeEval (((zkProverSession P.toProtocol κ).handle
        (.inr (.inr .readToVerifier))).run s) = PMF.pure (.inr s.toVerifier, s) := rfl

private theorem prover_deliver (c : Msg) (p : P.PState) (s : P.State) (hp : s.prover = some p) :
    Machine.closeEval (((zkProverSession P.toProtocol κ).handle
        (.inr (.inr (.deliverToProver c)))).run s) =
      (P.respond κ c p).eval.map fun r => (.inr none,
        { s with prover := some r.2, toVerifier := r.1, toProver := none }) := by
  obtain ⟨q, v, tv, tp⟩ := s
  obtain rfl : q = some p := hp
  refine (closeEval_corruptRouter_inr_inr {1} (P.toProtocol κ {1}) _ _).trans ?_
  refine (congrArg _ (Machine.closeEval_map _
    (ProbOracleComp.sample (P.respond κ c p)))).trans ?_
  rw [Machine.closeEval_sample]
  exact PMF.map_comp _ _ _

private theorem verifier_read (s : P.State) :
    Machine.closeEval (((zkVerifierSession P.toProtocol κ).handle
        (.inr (.inr .readToProver))).run s) = PMF.pure (.inr s.toProver, s) := rfl

private theorem verifier_deliver (m : Msg) (s : P.State) :
    Machine.closeEval (((zkVerifierSession P.toProtocol κ).handle
        (.inr (.inr (.deliverToVerifier m)))).run s) =
      (P.challenge κ m s.verifier).eval.map fun r => (.inr none,
        { s with verifier := r.2, toVerifier := none, toProver := r.1 }) := by
  refine (closeEval_corruptRouter_inr_inr {0} (P.toProtocol κ {0}) _ _).trans ?_
  refine (congrArg _ (Machine.closeEval_map _
    (ProbOracleComp.sample (P.challenge κ m s.verifier)))).trans ?_
  rw [Machine.closeEval_sample]
  exact PMF.map_comp _ _ _

private theorem verifier_output (s : P.State) :
    Machine.closeEval (((zkVerifierSession P.toProtocol κ).handle (.inl (1, .query))).run s) =
      PMF.pure ((P.accepted s.verifier).map .verified, s) := rfl

/-- From a prover state with pending message `m`, the verifier's final state after `relay` in two
independent sessions has the law of `interact`. -/
private theorem splitEval_relay (T : ℕ) (m : Option Msg) (p : P.PState) (sL sR : P.State)
    (hp : sL.prover = some p) (hm : sL.toVerifier = m) :
    (Machine.splitEval (zkProverSession P.toProtocol κ) (zkVerifierSession P.toProtocol κ)
        (relay X W Msg T) (sL, sR)).map (fun (_, _, s) => (s : P.State).verifier) =
      (P.interact κ T m p sR.verifier).eval := by
  induction T generalizing m p sL sR with
  | zero => simp [relay, interact, Machine.splitEval, PMF.pure_map]
  | succ T ih =>
    rw [relay]
    erw [Machine.splitEval_query_inl_bind, prover_read, PMF.pure_bind, hm]
    rcases m with _ | m
    · simp [interact, Machine.splitEval, PMF.pure_map]
    dsimp only
    erw [Machine.splitEval_query_inr_bind, verifier_deliver, PMF.bind_map, PMF.map_bind]
    rw [interact, ProbComp.eval_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [Function.comp_apply]
    erw [Machine.splitEval_query_inr_bind, verifier_read, PMF.pure_bind]
    rcases r with ⟨_ | c, v⟩
    · simp [Machine.splitEval, PMF.pure_map]
    dsimp only
    erw [Machine.splitEval_query_inl_bind, prover_deliver P κ c p sL hp, PMF.bind_map,
      PMF.map_bind, ProbComp.eval_bind]
    exact congrArg _ (funext fun t => ih _ _ _ _ rfl rfl)

/-- If the prover has refused its input, no message is carried. -/
private theorem splitEval_relay_idle (T : ℕ) (sL sR : P.State) (hm : sL.toVerifier = none) :
    (Machine.splitEval (zkProverSession P.toProtocol κ) (zkVerifierSession P.toProtocol κ)
        (relay X W Msg T) (sL, sR)).map (fun (_, _, s) => (s : P.State).verifier) =
      PMF.pure sR.verifier := by
  rcases T with _ | T
  · simp [relay, Machine.splitEval, PMF.pure_map]
  · rw [relay]
    erw [Machine.splitEval_query_inl_bind, prover_read, PMF.pure_bind, hm]
    simp [Machine.splitEval, PMF.pure_map]

/-- The verdict depends only on the verifier's final state. -/
private theorem splitEval_zkSplitTail [DecidableEq X] (T : ℕ) (x : X) (sL sR : P.State) :
    (Machine.splitEval (zkProverSession P.toProtocol κ) (zkVerifierSession P.toProtocol κ)
        (zkSplitTail (fun _ _ => relay X W Msg T) κ x) (sL, sR)).map Prod.fst =
      ((Machine.splitEval (zkProverSession P.toProtocol κ) (zkVerifierSession P.toProtocol κ)
        (relay X W Msg T) (sL, sR)).map (fun (_, _, s) => (s : P.State).verifier)).map
          fun v => decide (P.accepted v = some x) := by
  rw [zkSplitTail, Machine.splitEval_bind, PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨_, tL, tR⟩ := y
  erw [Machine.splitEval_query_inr_bind, verifier_output, PMF.pure_bind]
  simp only [Machine.splitEval, ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply]
  refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
  generalize P.accepted _ = o
  rcases o with _ | x' <;> simp

end Split

/-- For a message-passing protocol, the split experiment is the honest experiment. -/
theorem zkSplitGame_toProtocol [DecidableEq X] [DecidableEq Msg] (P : PlainZKProtocol X W Msg)
    (T κ : ℕ) (x : X) (w : W) :
    zkSplitGame P.toProtocol (fun _ _ => relay X W Msg T) κ x w = P.acceptGame T κ x w := by
  have hinit (C : Finset (Fin 2)) : (corruptRouter C (P.toProtocol κ C)).init.eval =
      (P.verifierInit κ).eval.map fun v => ({ verifier := v } : P.State) :=
    ProbComp.eval_map _ _
  have hstep (vL vR : P.VState) :
      (Machine.splitEval (zkProverSession P.toProtocol κ) (zkVerifierSession P.toProtocol κ)
        (zkSplitProgram (fun _ _ => relay X W Msg T) κ x w)
        (({ verifier := vL } : P.State), ({ verifier := vR } : P.State))).map Prod.fst =
      (P.start κ x w).eval.bind fun o => (ProbComp.eval (match o with
        | none => pure vR
        | some (m, p) => P.interact κ T m p vR)).map fun v => decide (P.accepted v = some x) := by
    rw [zkSplitProgram]
    erw [Machine.splitEval_query_inl_bind, prover_start, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | ⟨m, p⟩
    · refine (splitEval_zkSplitTail P κ T x _ _).trans ?_
      rw [splitEval_relay_idle P κ T _ _ rfl]
      rfl
    · refine (splitEval_zkSplitTail P κ T x _ _).trans ?_
      rw [splitEval_relay P κ T m p _ _ rfl rfl]
  rw [zkSplitGame, Machine.splitRun, acceptGame, honestRun]
  erw [hinit {1}]
  have hbind {S : Type} (μ : PMF P.VState) (f : P.VState → S) (F : S → S → PMF Bool) :
      ((μ.map f).bind fun a => (μ.map f).bind (F a)) =
        μ.bind fun a => μ.bind fun b => F (f a) (f b) := by
    simp only [PMF.bind_map, Function.comp_def]
  refine (hbind _ _ _).trans ((congrArg (PMF.bind _) (funext fun vL =>
    congrArg (PMF.bind _) (funext fun vR => hstep vL vR))).trans ?_)
  rw [PMF.bind_const, PMF.bind_comm]
  simp only [ProbComp.eval_bind, PMF.map_bind]

/-- **Witness extraction from a plain message-passing protocol.** If the honest verifier accepts the
honest prover on the valid pair `(x, w)`, then a witness for `x` can be found from `x` alone, up to
the distinguishing advantages of the two simulators. The protocol `P`, its number of rounds and the
simulators are arbitrary. -/
theorem acceptProb_le_extract_add_advantage [DecidableEq X] [DecidableEq Msg]
    (P : PlainZKProtocol X W Msg) (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (S₁ S₀ : ZKSim X W (PlainZKNetQ Msg) (Option Msg)) (w₀ : W) {x : X} {w : W} (hxw : R w x)
    (T κ : ℕ) (z₁ z₀ : List Bool) :
    P.acceptProb T κ x w ≤
      Game.succProbability (findsWitness R
        (extractWitness R S₁ S₀ (fun _ _ => relay X W Msg T) w₀ κ x) x) +
        advantage P.toProtocol (fzk R).toProtocol (dummyAdversary 2 _ _) S₁ {1}
          (corruptVerifierEnv P.toProtocol (fun _ _ => relay X W Msg T) x w) κ z₁ +
        advantage P.toProtocol (fzk R).toProtocol (dummyAdversary 2 _ _) S₀ {0}
          (corruptProverEnv S₁ (fun _ _ => relay X W Msg T) w₀ x) κ z₀ := by
  rw [acceptProb, ← zkSplitGame_toProtocol]
  exact zkSplitAcceptProb_le_extract_add_advantage R P.toProtocol S₁ S₀ _ w₀ hxw κ z₁ z₀

end PlainZKProtocol

/-! ### Every relation is realized when computation is unbounded -/

section Canonical

/-- The protocol that sends a witness in the clear, but a canonical one: on a valid input `(x, w)`
the prover sends `x` with a witness chosen as a function of `x` alone. The verifier accepts the
first valid pair. Choosing the witness is not an efficient computation in general. -/
@[expose] noncomputable def canonicalWitnessProtocol (R : W → X → Prop)
    [∀ w x, Decidable (R w x)] :
    PlainZKProtocol X W (X × W) where
  PState := Unit
  VState := Option X
  start _ x w := pure (if h : R w x then
    some (some (x, (⟨w, h⟩ : ∃ w, R w x).choose), ()) else none)
  respond _ _ _ := pure (none, ())
  verifierInit _ := pure none
  challenge _ m v := pure (none, if v.isNone ∧ R m.2 m.1 then some m.1 else v)
  accepted v := v

open Classical in
/-- The canonical witness for `x`, as a message, if `x` has a witness. -/
@[expose] noncomputable def canonicalMessage (R : W → X → Prop) (x : X) : Option (X × W) :=
  if h : ∃ w, R w x then some (x, h.choose) else none

/-- Dummy-adversary simulator for `canonicalWitnessProtocol R`. For an honest prover it recomputes
the canonical witness from the statement leaked by `fzk R`. For a corrupted prover it submits the
pair that the adversary sends. Its state records whether the honest prover's message is used up. -/
@[expose] noncomputable def canonicalWitnessSim [DecidableEq X] [DecidableEq W]
    (R : W → X → Prop) :
    ZKSim X W (PlainZKNetQ (X × W)) (Option (X × W)) := fun _ C => {
  State := Bool
  init := pure false
  handle q used :=
    match q with
    | .inl _ => pure (.inl none, used)
    | .inr .readToVerifier =>
      if (0 : Fin 2) ∈ C ∨ used = true then pure (.inr none, used)
      else do
        let r ← queryNet (.inr .query)
        return (.inr (match r with | .inr (some x) => canonicalMessage R x | _ => none), used)
    | .inr .readToProver => pure (.inr none, used)
    | .inr (.deliverToVerifier m) =>
      if (1 : Fin 2) ∈ C then pure (.inr none, used)
      else if (0 : Fin 2) ∈ C then do
        let _ ← queryNet (.inr (.corruptProve m.1 m.2))
        let _ ← queryNet (.inr .deliver)
        return (.inr none, used)
      else if used then pure (.inr none, used)
      else do
        let r ← queryNet (.inr .query)
        match r with
        | .inr (some x) =>
          if canonicalMessage R x = some m then
            let _ ← queryNet (.inr .deliver)
            return (.inr none, true)
          else return (.inr none, used)
        | _ => return (.inr none, used)
    | .inr (.deliverToProver _) =>
      if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C ∧ ¬ used then do
        let r ← queryNet (.inr .query)
        return (.inr none, match r with | .inr (some _) => true | _ => false)
      else pure (.inr none, used) }

/-- Corresponding states of `canonicalWitnessProtocol R` and of `canonicalWitnessSim R` on top of
`fzk R`. -/
private inductive CanonicalRel (R : W → X → Prop) [∀ w x, Decidable (R w x)] (C : Finset (Fin 2)) :
    (canonicalWitnessProtocol R).State → Bool → ZKWitnessState X W → Prop
  | idle : CanonicalRel R C { verifier := none } false { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  | proved (x : X) (w : W) (used : Bool) (h0 : (0 : Fin 2) ∉ C) (h : R w x) :
      CanonicalRel R C
        { prover := some (),
          verifier := if used ∧ (1 : Fin 2) ∉ C then some x else none
          toVerifier := if used then none else canonicalMessage R x }
        used { proved := some (x, w), delivered := used && decide ((1 : Fin 2) ∉ C) }
  | accepted (x : X) (w : W) (h0 : (0 : Fin 2) ∈ C) (h : R w x) :
      CanonicalRel R C { verifier := some x } false
        { corrupt0 := true, proved := some (x, w), delivered := true }

section Step

variable [DecidableEq X] [DecidableEq W] (R : W → X → Prop) [∀ w x, Decidable (R w x)]

omit [DecidableEq X] [DecidableEq W] [∀ w x, Decidable (R w x)] in
private theorem canonicalMessage_eq {x : X} {w : W} (h : R w x) :
    canonicalMessage R x = some (x, (⟨w, h⟩ : ∃ w, R w x).choose) :=
  dite_eq_left ⟨w, h⟩

/-- Close a case in which both activations reduce by evaluation. -/
local macro "canonical_case" hk:ident : tactic => `(tactic|
  first
  | exact absurd ‹(0 : Fin 2) ∈ _› (by decide)
  | exact absurd ‹(0 : Fin 2) ∉ _› (by decide)
  | exact $hk _ _ _ _ .idle
  | exact $hk _ _ _ _ (.proved _ _ _ ‹_› ‹_›)
  | exact $hk _ _ _ _ (.proved _ _ true ‹_› ‹_›)
  | exact $hk _ _ _ _ (.accepted _ _ ‹_› ‹_›))

omit [DecidableEq X] [DecidableEq W] in
private theorem canonical_prove {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) {β : Type} (x : X)
    (w : W) (k₁ : Option (ZKOutput X) × (canonicalWitnessProtocol R).State → β)
    (k₂ : Option (ZKOutput X) × (Bool × ZKWitnessState X W) → β)
    (hk : ∀ r s' u' f', CanonicalRel R C s' u' f' → k₁ (r, s') = k₂ (r, (u', f'))) :
    k₁ (none, ({ verifier := none } : (canonicalWitnessProtocol R).State).started
        (if h : R w x then some (some (x, (⟨w, h⟩ : ∃ w, R w x).choose), ()) else none)) =
      k₂ (none, (false, ZKWitnessState.record R x w { corrupt0 := decide ((0 : Fin 2) ∈ C) })) := by
  by_cases h : R w x
  · have hrel := hk none _ _ _ (.proved x w false h0 h)
    rw [canonicalMessage_eq R h] at hrel
    simpa [ZKWitnessState.record, PlainZKProtocol.State.started, h, h0] using hrel
  · simpa [ZKWitnessState.record, PlainZKProtocol.State.started, h] using hk none _ _ _ .idle

omit [DecidableEq X] [DecidableEq W] in
private theorem canonical_deliver_corrupt {β : Type} (m : X × W)
    (k₁ : RoutedNetR (ZKOutput X) (Option (X × W)) × (canonicalWitnessProtocol R).State → β)
    (k₂ : RoutedNetR (ZKOutput X) (Option (X × W)) × (Bool × ZKWitnessState X W) → β)
    (hk : ∀ r s' u' f', CanonicalRel R {0} s' u' f' → k₁ (r, s') = k₂ (r, (u', f'))) :
    let f := ZKWitnessState.record R m.1 m.2 { corrupt0 := true }
    k₁ (.inr none,
        { verifier := if (none : Option X).isNone ∧ R m.2 m.1 then some m.1 else none }) =
      k₂ (.inr none, (false, { f with delivered := f.delivered || f.proved.isSome })) := by
  by_cases h : R m.2 m.1
  · simpa [ZKWitnessState.record, h] using hk (.inr none) _ _ _ (.accepted m.1 m.2 (by decide) h)
  · simpa [ZKWitnessState.record, h] using hk (.inr none) _ _ _ .idle

private theorem canonical_deliver_honest (κ : ℕ) {β : Type} (m : X × W) {x : X} {w : W}
    (h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2))) (h : R w x)
    (k₁ : RoutedNetR (ZKOutput X) (Option (X × W)) × (canonicalWitnessProtocol R).State →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : RoutedNetR (ZKOutput X) (Option (X × W)) × (Bool × ZKWitnessState X W) →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s' u' f', CanonicalRel R ∅ s' u' f' → k₁ (r, s') = k₂ (r, (u', f'))) :
    (((corruptRouter ∅ ((canonicalWitnessProtocol R).toProtocol κ ∅)).handle
        (.inr (.inr (.deliverToVerifier m)))).run
          { prover := some (), verifier := none, toVerifier := canonicalMessage R x } >>= k₁) =
      (((execMachine (fzk R).toProtocol (canonicalWitnessSim R) κ ∅).handle
        (.inr (.inr (.deliverToVerifier m)))).run (false, { proved := some (x, w) }) >>= k₂) := by
  have hreal : ((corruptRouter ∅ ((canonicalWitnessProtocol R).toProtocol κ ∅)).handle
        (.inr (.inr (.deliverToVerifier m)))).run
          { prover := some (), verifier := none, toVerifier := canonicalMessage R x } =
      (fun r => (.inr r.1, r.2)) <$> (if (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) ∧
          ((0 : Fin 2) ∈ (∅ : Finset (Fin 2)) ∨ canonicalMessage R x = some m) then
        pure (none, { prover := some (),
                      verifier := if (none : Option X).isNone ∧ R m.2 m.1 then some m.1 else none })
      else pure (none, { prover := some (), verifier := none,
                         toVerifier := canonicalMessage R x })) := by
    rw [corruptRouter_handle_inr_inr]
    refine (StateT.run_map (m := ProbOracleComp OracleSpec.empty) _ _ _).trans
      (congrArg (_ <$> ·) ?_)
    exact if_congr Iff.rfl rfl rfl
  have hideal : ((execMachine (fzk R).toProtocol (canonicalWitnessSim R) κ ∅).handle
        (.inr (.inr (.deliverToVerifier m)))).run (false, { proved := some (x, w) }) =
      (fun r => (r.1.1, (r.1.2, r.2))) <$>
        (corruptRouter ∅ ((fzk R).toProtocol κ ∅)).runFrom
          (liftNet (if canonicalMessage R x = some m then do
            let _ ← queryNet (.inr .deliver)
            return ((.inr none : RoutedNetR (ZKOutput X) (Option (X × W))), true)
          else return (.inr none, false))) ({ proved := some (x, w) } : ZKWitnessState X W) := rfl
  rw [hreal, hideal]
  by_cases e : canonicalMessage R x = some m
  · have hm : m = (x, (⟨w, h⟩ : ∃ w, R w x).choose) :=
      Option.some.inj (e.symm.trans (canonicalMessage_eq R h))
    have hR : R m.2 m.1 := hm ▸ (⟨w, h⟩ : ∃ w, R w x).choose_spec
    have hv : (if (none : Option X).isNone ∧ R m.2 m.1 then some m.1 else none) = some x :=
      (ite_eq_left ⟨rfl, hR⟩).trans (congrArg (fun p => some p.1) hm)
    rw [ite_eq_left (⟨by decide, .inr e⟩ : _ ∧ _), ite_eq_left e]
    exact (congrArg (fun v : Option X => k₁ (.inr none,
      ({ prover := some (), verifier := v } : (canonicalWitnessProtocol R).State))) hv).trans
      (hk _ _ _ _ (.proved x w true h0 h))
  · rw [ite_eq_right (fun hc => hc.2.elim (by decide) e), ite_eq_right e]
    exact hk _ _ _ _ (.proved x w false h0 h)

private theorem canonical_step (κ : ℕ) (C : Finset (Fin 2)) {β : Type}
    (q : (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (PlainZKNetQ (X × W)))
    {s : (canonicalWitnessProtocol R).State} {u : Bool} {f : ZKWitnessState X W}
    (hs : CanonicalRel R C s u f)
    (k₁ : zkSessionSpec X W (PlainZKNetQ (X × W)) (Option (X × W)) q ×
      (canonicalWitnessProtocol R).State → ProbOracleComp OracleSpec.empty β)
    (k₂ : zkSessionSpec X W (PlainZKNetQ (X × W)) (Option (X × W)) q ×
      (Bool × ZKWitnessState X W) → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s' u' f', CanonicalRel R C s' u' f' → k₁ (r, s') = k₂ (r, (u', f'))) :
    (((corruptRouter C ((canonicalWitnessProtocol R).toProtocol κ C)).handle q).run s >>= k₁) =
      (((execMachine (fzk R).toProtocol (canonicalWitnessSim R) κ C).handle q).run (u, f)
        >>= k₂) := by
  rcases q with ⟨i, ⟨x, w⟩ | _⟩ | ⟨i, ⟨x, w⟩ | _⟩ | _ | _ | m | m <;>
    rcases finset_fin2_cases C with rfl | rfl | rfl | rfl <;> cases hs <;>
    (try fin_cases i) <;> (try cases u) <;> try canonical_case hk
  · exact canonical_prove R (by decide) x w k₁ k₂ hk
  · exact canonical_prove R (by decide) x w k₁ k₂ hk
  · exact canonical_deliver_honest R κ m ‹_› ‹_› k₁ k₂ hk
  · exact canonical_deliver_corrupt R m k₁ k₂ hk

omit [∀ w x, Decidable (R w x)] in
/-- Two activations of the simulator's backdoor suffice. -/
private theorem canonicalWitnessSim_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (canonicalWitnessSim (W := W) R κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q used => ?_⟩
  have hq {α : Type} (b : RoutedNetQ 2 (ZKInput X W) (ZKWitnessBackdoor X W)) {n : ℕ}
      {k : RoutedNetR (ZKOutput X) (Option X) → ProbOracleComp (netSpec _ _) α}
      (h : ∀ r, OracleComp.IsQueryBounded (k r) n) :
      OracleComp.IsQueryBounded (queryNet b >>= k) (1 + n) :=
    (OracleComp.IsCostBounded.query _).bind h
  rcases q with _ | _ | _ | m | m <;> dsimp only [canonicalWitnessSim, StateT.run]
  · exact OracleComp.IsCostBounded.pure _ _
  · split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · exact (hq (n := 1) _ fun _ => OracleComp.IsCostBounded.pure _ _)
  · exact OracleComp.IsCostBounded.pure _ _
  · split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · exact hq (n := 1) _ fun _ => hq (n := 0) _ fun _ => OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · refine hq (n := 1) _ fun r => ?_
      rcases r with _ | _ | x
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · dsimp only
        split_ifs
        · exact hq (n := 0) _ fun _ => OracleComp.IsCostBounded.pure _ _
        · exact OracleComp.IsCostBounded.pure _ _
  · split_ifs
    · exact hq (n := 1) _ fun _ => OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _

/-- **Perfect simulation.** For every relation `R`, every corruption set and every environment, the
protocol that sends a canonical witness and its simulator on top of `fzk R` define the same
computation. -/
theorem exec_canonicalWitnessProtocol_eq (C : Finset (Fin 2))
    (Z : ZKEnvironment X W (PlainZKNetQ (X × W)) (Option (X × W))) (κ : ℕ) (z : List Bool) :
    exec (canonicalWitnessProtocol R).toProtocol (dummyAdversary 2 _ _) C Z κ z =
      exec (fzk R).toProtocol (canonicalWitnessSim R) C Z κ z := by
  have h := Machine.runFrom_intertwine
    (corruptRouter C ((canonicalWitnessProtocol R).toProtocol κ C))
    (execMachine (fzk R).toProtocol (canonicalWitnessSim R) κ C) (fun _ => True)
    (fun s₁ s₂ => CanonicalRel R C s₁ s₂.1 s₂.2) (Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _) { verifier := none }
    (false, { corrupt0 := decide ((0 : Fin 2) ∈ C) }) .idle (fun x => pure x.1) (fun x => pure x.1)
    (fun _ _ _ _ => rfl) fun q s₁ s₂ k₁ k₂ _ hs hk =>
      canonical_step R κ C q hs k₁ k₂ fun r s' u' f' hs' => hk r s' (u', f') hs'
  rw [exec_dummyAdversary, exec, Machine.run, Machine.run]
  refine congrArg Machine.closeProgram ?_
  simp only [bind_pure_comp] at h
  exact h

/-- **Every relation is realized in the call-bounded model.** The protocol that sends a canonical
witness UC-realizes `fzk R` in the sense of `Realizes`, for every relation `R`. This notion bounds
calls and leaves local computation unbounded, so no hardness of `R` can rule out a plain-model
realization of `fzk R` here. -/
theorem canonicalWitnessProtocol_realizes :
    Realizes (canonicalWitnessProtocol R).toProtocol (fzk R) := by
  refine (emulates_iff_emulatesDummy _ _).mpr ⟨canonicalWitnessSim R, 2, fun κ C => ?_, fun _ =>
    ⟨0, negligible_zero, fun C Z _ κ z => ?_⟩⟩
  · simpa using canonicalWitnessSim_isBounded R κ C
  · rw [advantage, exec_canonicalWitnessProtocol_eq R C Z κ z, Game.advantage_self]
    rfl

/-! ### Sharpness of the extraction bound -/

omit [DecidableEq W] in
/-- One message suffices for the canonical-witness protocol to convince the verifier of every valid
pair. -/
theorem acceptGame_canonicalWitnessProtocol (T κ : ℕ) {x : X} {w : W} (h : R w x) :
    (canonicalWitnessProtocol R).acceptGame (T + 1) κ x w = PMF.pure true := by
  have hR : R (⟨w, h⟩ : ∃ w, R w x).choose x := (⟨w, h⟩ : ∃ w, R w x).choose_spec
  have hrun : (canonicalWitnessProtocol R).honestRun (T + 1) κ x w = pure (some x) := by
    have hstart : (canonicalWitnessProtocol R).start κ x w =
        pure (some (some (x, (⟨w, h⟩ : ∃ w, R w x).choose), ())) := congrArg pure (dite_eq_left h)
    rw [PlainZKProtocol.honestRun, hstart]
    exact congrArg (pure : Option X → ProbComp (Option X)) (ite_eq_left
      (show (none : Option X).isNone = true ∧ R (⟨w, h⟩ : ∃ w, R w x).choose x from ⟨rfl, hR⟩))
  rw [PlainZKProtocol.acceptGame, hrun]
  exact (congrArg (PMF.map _) (ProbComp.eval_pure (some x))).trans
    ((PMF.pure_map _ _).trans (congrArg PMF.pure (decide_eq_true rfl)))

/-- **The extraction bound is attained.** For the canonical-witness protocol and its simulator both
advantages vanish and the honest prover is always accepted, so the extractor finds a witness from
the statement alone with probability one. Hence plain-model UC zero knowledge is possible whenever
the simulator may find witnesses, and a hardness assumption is needed to rule it out. -/
theorem succProbability_extractWitness_canonicalWitnessSim (w₀ : W) (κ : ℕ) {x : X} {w : W}
    (h : R w x) :
    Game.succProbability (findsWitness R (extractWitness R (canonicalWitnessSim R)
      (canonicalWitnessSim R) (fun _ _ => PlainZKProtocol.relay X W (X × W) 1) w₀ κ x) x) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _) ?_
  have hle := (canonicalWitnessProtocol R).acceptProb_le_extract_add_advantage R
    (canonicalWitnessSim R) (canonicalWitnessSim R) w₀ h 1 κ [] []
  have hadv (C : Finset (Fin 2)) (Z : ZKEnvironment X W (PlainZKNetQ (X × W)) (Option (X × W))) :
      advantage (canonicalWitnessProtocol R).toProtocol (fzk R).toProtocol (dummyAdversary 2 _ _)
        (canonicalWitnessSim R) C Z κ [] = 0 := by
    rw [advantage, exec_canonicalWitnessProtocol_eq R C Z κ [], Game.advantage_self]
  rwa [hadv, hadv, add_zero, add_zero, PlainZKProtocol.acceptProb,
    acceptGame_canonicalWitnessProtocol R 0 κ h, Game.succProbability_pure_true] at hle

end Step

end Canonical

/-! ### Examples -/

section Examples

/-- A simulator that never contacts `fzk`. -/
private def silentSim (X W Msg : Type) : ZKSim X W (PlainZKNetQ Msg) (Option Msg) := fun _ _ => {
  State := Unit
  init := pure ()
  handle q _ := pure (match q with | .inl _ => .inl none | .inr _ => .inr none, ()) }

private theorem extractWitness_silentSim (R : Bool → Unit → Prop) [∀ w x, Decidable (R w x)]
    (S₁ : ZKSim Unit Bool (PlainZKNetQ (Unit × Bool)) (Option (Unit × Bool)))
    (sched : ZKSchedule Unit Bool (PlainZKNetQ (Unit × Bool)) (Option (Unit × Bool))) (κ : ℕ) :
    Game.succProbability (findsWitness R
      (extractWitness R S₁ (silentSim Unit Bool (Unit × Bool)) sched true κ ()) ()) = 0 := by
  let M := execMachine (fzk R).toProtocol (silentSim Unit Bool (Unit × Bool)) κ {0}
  let proved (s : M.State) : Option (Unit × Bool) := (s.2 : ZKWitnessState Unit Bool).proved
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [findsWitness, extractWitness, ProbComp.eval_bind] with
    ⟨o, ⟨s, hs, r, hr, rfl⟩, rfl⟩
  have hs' : proved s = none := by
    have hinit : M.init = pure (((), { corrupt0 := true }) : Unit × ZKWitnessState Unit Bool) := rfl
    rw [show s = (((), { corrupt0 := true }) : Unit × ZKWitnessState Unit Bool) from
      (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure (α := M.State) _ ▸ hinit ▸ hs)]
  have h := Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
    (fun a b => proved a = none → proved b = none) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) _
    (.of_forall (fun q => by cases q <;> trivial) _) s hr (fun q t y _ hy ht => by
      have hpure : ∃ r t', (M.handle q).run t = pure (r, t') ∧ proved t' = proved t := by
        rcases q with ⟨i, ⟨x, w⟩ | _⟩ | q | q
        · fin_cases i <;> exact ⟨_, _, rfl, rfl⟩
        · fin_cases i <;> exact ⟨_, _, rfl, rfl⟩
        · exact ⟨_, _, rfl, rfl⟩
        · exact ⟨_, _, rfl, rfl⟩
      obtain ⟨r', t', hrun, ht'⟩ := hpure
      rw [hrun] at hy
      rw [Machine.mem_support_closeEval_pure.mp hy]
      exact ht'.trans ht) hs'
  exact congrArg (fun o : Option (Unit × Bool) => (o.map Prod.snd).any fun w => decide (R w ())) h

/-- Information-theoretic hard case. A simulator that never submits a witness gives the extractor
nothing, so for the complete canonical-witness protocol its two distinguishing advantages sum to at
least one. -/
private example (κ : ℕ) :
    let R : Bool → Unit → Prop := fun w _ => w = true
    let sched : ZKSchedule Unit Bool _ _ :=
      fun _ _ => PlainZKProtocol.relay Unit Bool (Unit × Bool) 1
    1 ≤ advantage (canonicalWitnessProtocol R).toProtocol (fzk R).toProtocol (dummyAdversary 2 _ _)
          (silentSim Unit Bool (Unit × Bool)) {1}
          (corruptVerifierEnv (canonicalWitnessProtocol R).toProtocol sched () true) κ [] +
        advantage (canonicalWitnessProtocol R).toProtocol (fzk R).toProtocol (dummyAdversary 2 _ _)
          (silentSim Unit Bool (Unit × Bool)) {0}
          (corruptProverEnv (silentSim Unit Bool (Unit × Bool)) sched true ()) κ [] := by
  intro R sched
  have hle := (canonicalWitnessProtocol R).acceptProb_le_extract_add_advantage R
    (silentSim Unit Bool (Unit × Bool)) (silentSim Unit Bool (Unit × Bool)) true
    (x := ()) (w := true) rfl 1 κ [] []
  rwa [extractWitness_silentSim, zero_add, PlainZKProtocol.acceptProb,
    acceptGame_canonicalWitnessProtocol R 0 κ rfl, Game.succProbability_pure_true] at hle

/-- The extraction bound is attained on a closed instance: the statement determines the witness. -/
private example (κ : ℕ) (b : Bool) :
    Game.succProbability (findsWitness (fun w x : Bool => w = x)
      (extractWitness (fun w x : Bool => w = x) (canonicalWitnessSim fun w x : Bool => w = x)
        (canonicalWitnessSim fun w x : Bool => w = x)
        (fun _ _ => PlainZKProtocol.relay Bool Bool (Bool × Bool) 1) false κ b) b) = 1 :=
  succProbability_extractWitness_canonicalWitnessSim _ false κ (w := b) rfl

end Examples

end Cslib.Crypto.Protocols.UC
