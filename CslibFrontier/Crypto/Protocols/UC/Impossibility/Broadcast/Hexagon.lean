/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.PMFSwap

/-!
# Plain-Model 3-Party Synchronous Broadcast and 6-Node Hexagon Coupling

This module defines the `R`-round plain-model 3-party synchronous broadcast protocol class
`PlainBroadcastProtocol` (pairwise private authenticated point-to-point synchronous channels,
independent per-party private coins, no PKI, CRS, or shared setup), its UC protocol embedding
`PlainBroadcastProtocol.toProtocol`, the Fischer-Lynch-Merritt 6-node hexagon ring execution
`hexExec`, the three cut environments `bcastAgr0Env` (`C = {0}`), `bcastVal1Env` (`C = {1}`), and
`bcastVal2Env` (`C = {2}`), their exact total-call and external-query budgets, and the exact
real-world coupling proving that the three real UC executions equal the three marginals of the
single probability space `hexExec pi k`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainBroadcastProtocol`: `R`-round plain-model 3-party synchronous
  broadcast protocol with arbitrary finite round count `rounds k`, independent local randomness,
  and pairwise private authenticated channels.
* `Cslib.Crypto.Protocols.UC.PlainBcastNetQ`, `Cslib.Crypto.Protocols.UC.PlainBcastNetR`,
  `Cslib.Crypto.Protocols.UC.PlainBcastState`,
  `Cslib.Crypto.Protocols.UC.PlainBroadcastProtocol.toProtocol`: UC protocol embedding.
* `Cslib.Crypto.Protocols.UC.hexExec`,
  `Cslib.Crypto.Protocols.UC.PlainBroadcastProtocol.hexTermOne`,
  `Cslib.Crypto.Protocols.UC.PlainBroadcastProtocol.hexTermTwo`,
  `Cslib.Crypto.Protocols.UC.PlainBroadcastProtocol.Terminating`: 6-node hexagon ring execution
  and termination probabilities.
* `Cslib.Crypto.Protocols.UC.bcastAgr0Env`, `Cslib.Crypto.Protocols.UC.bcastVal1Env`,
  `Cslib.Crypto.Protocols.UC.bcastVal2Env`: the three Fischer-Lynch-Merritt cut environments.
* `Cslib.Crypto.Protocols.UC.bcastCallBudget`, `Cslib.Crypto.Protocols.UC.bcastExtBudget`,
  `Cslib.Crypto.Protocols.UC.bcastPolyBudget`: exact total-call and external-query budgets.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_bcastEnvs`: exact pointwise total-call budgets
  `4 * qInit + pi.rounds k * (4 * qUpd + 3) + 2` for all three environments.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_bcastEnvs`: exact external-query budgets
  `3 * pi.rounds k + 2` (private samples free) for all three environments.
* `Cslib.Crypto.Protocols.UC.closeEval_runCutRounds_eq_hexRoundsFrom`: exact `rem`-round coupling
  between any hexagon cut `k : Fin 3` (`C = {k + 2}`) and `hexRoundsFrom`.
* `Cslib.Crypto.Protocols.UC.eval_exec_real_bcastEnvs`: exact real-world coupling of
  `bcastAgr0Env`, `bcastVal1Env`, and `bcastVal2Env` to `hexExec pi k`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Plain-model 3-party synchronous broadcast protocols -/

/-- An `R`-round plain-model 3-party synchronous broadcast protocol over pairwise private
authenticated point-to-point channels (no PKI, CRS, or shared setup). Party `0` is the sender
receiving `some b`, and parties `1, 2` are receivers receiving `none`. In each round
`r < rounds k`, party `i` sends deterministic messages to `i + 1` (`sendNext`) and `i + 2`
(`sendPrev`), then updates its local state with independent private coins (`update`) given the
incoming messages `fromPrev` (from `i + 2`) and `fromNext` (from `i + 1`). After `rounds k`
rounds, party `i` outputs `decideOut k i st` (`none` for no output, `some v` for
`BroadcastOutput.delivered v`). -/
structure PlainBroadcastProtocol (State Msg : Type) : Type where
  /-- Number of synchronous rounds at security parameter `k`. -/
  rounds : ℕ → ℕ
  /-- Independent local randomized initialization of party `i`. -/
  init : ℕ → Fin 3 → Option Bool → ProbComp State
  /-- Round-`r` outgoing message from party `i` to clockwise neighbor `i + 1`. -/
  sendNext : ℕ → Fin 3 → ℕ → State → Msg
  /-- Round-`r` outgoing message from party `i` to counterclockwise neighbor `i + 2`. -/
  sendPrev : ℕ → Fin 3 → ℕ → State → Msg
  /-- Round-`r` randomized state update of party `i` on `(fromPrev, fromNext)`. -/
  update : ℕ → Fin 3 → ℕ → State → Msg → Msg → ProbComp State
  /-- Local broadcast decision after `rounds k` rounds. -/
  decideOut : ℕ → Fin 3 → State → Option (Option Bool)

/-- Network queries of a plain-model 3-party synchronous broadcast protocol:
* `readMsg src dst`: read the current-round outgoing message from honest `src` to corrupt `dst`
  (honest-to-honest messages stay private inside the synchronous channel);
* `stepRound inj`: advance all honest parties synchronously by one round, using honest-to-honest
  channel messages between honest pairs and `inj j i` from corrupt `j` to honest `i`. -/
inductive PlainBcastNetQ (Msg : Type) : Type
  | readMsg (src dst : Fin 3)
  | stepRound (inj : Fin 3 → Fin 3 → Msg)

/-- Network replies of a plain-model 3-party synchronous broadcast protocol. -/
inductive PlainBcastNetR (Msg : Type) : Type
  | msg (m : Option Msg)
  | ack
  deriving DecidableEq

/-- Global state of `PlainBroadcastProtocol.toProtocol`: current synchronous round and each
party's optional local state (`none` for corrupted parties and for sender `0` before input). -/
structure PlainBcastState (State : Type) : Type where
  /-- Current synchronous round index. -/
  round : ℕ := 0
  /-- Local state of each party `i : Fin 3`. -/
  localState : Fin 3 → Option State

/-- Simulator type matching `fbc 3 0 Bool` against `PlainBroadcastProtocol.toProtocol`. -/
abbrev PlainBroadcastSim (Msg : Type) : Type 1 :=
  ExecAdversary 3 (BroadcastInput Bool) (BroadcastOutput Bool)
    (BroadcastBackQ 3 Bool) (BroadcastBackR 3 Bool)
    (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
    (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))

namespace PlainBroadcastProtocol

variable {State Msg : Type}

/-- Outgoing message in round `r` from `src` to distinct party `dst`. -/
@[expose] def sendTo (π : PlainBroadcastProtocol State Msg) (κ r : ℕ) (src dst : Fin 3)
    (st : State) : Option Msg :=
  if dst = src + 1 then some (π.sendNext κ src r st)
  else if dst = src + 2 then some (π.sendPrev κ src r st)
  else none

/-- Independent initialization of honest non-sender parties `1` and `2`. -/
@[expose] def initState (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3)) :
    ProbComp (PlainBcastState State) := do
  let s1 ← if (1 : Fin 3) ∈ C then pure none else some <$> π.init κ 1 none
  let s2 ← if (2 : Fin 3) ∈ C then pure none else some <$> π.init κ 2 none
  return { round := 0, localState := fun | 0 => none | 1 => s1 | 2 => s2 }

/-- Party-port handler of `pi.toProtocol k C`. -/
@[expose] def onInput (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3))
    (i : Fin 3) (x : BroadcastInput Bool) (s : PlainBcastState State) :
    ProbComp (Option (BroadcastOutput Bool) × PlainBcastState State) :=
  if i ∈ C then pure (none, s)
  else match x with
    | .broadcast m =>
      if i = 0 ∧ s.round = 0 ∧ (s.localState 0).isNone then do
        let st0 ← π.init κ 0 (some m)
        return (none, { s with localState := Function.update s.localState 0 (some st0) })
      else pure (none, s)
    | .poll =>
      if π.rounds κ ≤ s.round then
        pure ((s.localState i).bind fun st => (π.decideOut κ i st).map .delivered, s)
      else pure (none, s)

/-- Incoming message to party `i` from `i + 2` during round `s.round`. -/
@[expose] def recvPrev (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3))
    (inj : Fin 3 → Fin 3 → Msg) (s : PlainBcastState State) (i : Fin 3) : Msg :=
  if i + 2 ∈ C then inj (i + 2) i
  else match s.localState (i + 2) with
    | some st => π.sendNext κ (i + 2) s.round st
    | none => inj (i + 2) i

/-- Incoming message to party `i` from `i + 1` during round `s.round`. -/
@[expose] def recvNext (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3))
    (inj : Fin 3 → Fin 3 → Msg) (s : PlainBcastState State) (i : Fin 3) : Msg :=
  if i + 1 ∈ C then inj (i + 1) i
  else match s.localState (i + 1) with
    | some st => π.sendPrev κ (i + 1) s.round st
    | none => inj (i + 1) i

/-- Single-party synchronous round update of party `i`. -/
@[expose] def stepParty (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3))
    (inj : Fin 3 → Fin 3 → Msg) (s : PlainBcastState State) (i : Fin 3) :
    ProbComp (Option State) :=
  if i ∈ C then pure none
  else match s.localState i with
    | some st => some <$> π.update κ i s.round st (π.recvPrev κ C inj s i) (π.recvNext κ C inj s i)
    | none => pure none

/-- Network-port handler of `pi.toProtocol k C`. -/
@[expose] def onNet (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (C : Finset (Fin 3))
    (q : PlainBcastNetQ Msg) (s : PlainBcastState State) :
    ProbComp (PlainBcastNetR Msg × PlainBcastState State) :=
  match q with
  | .readMsg src dst =>
    if s.round < π.rounds κ ∧ src ∉ C ∧ dst ∈ C then
      pure (.msg ((s.localState src).bind (π.sendTo κ s.round src dst)), s)
    else pure (.msg none, s)
  | .stepRound inj =>
    if s.round < π.rounds κ ∧ ∀ i : Fin 3, i ∉ C → (s.localState i).isSome then do
      let s0 ← π.stepParty κ C inj s 0
      let s1 ← π.stepParty κ C inj s 1
      let s2 ← π.stepParty κ C inj s 2
      return (.ack, { round := s.round + 1, localState := fun | 0 => s0 | 1 => s1 | 2 => s2 })
    else pure (.ack, s)

/-- UC protocol embedding of `pi : PlainBroadcastProtocol State Msg`. -/
@[expose] def toProtocol (π : PlainBroadcastProtocol State Msg) :
    Protocol 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (PlainBcastNetQ Msg) (PlainBcastNetR Msg) :=
  fun κ C => {
    State := PlainBcastState State
    init := π.initState κ C
    handle
      | .inl (i, x) => fun s => ProbOracleComp.sample (π.onInput κ C i x s)
      | .inr q => fun s => ProbOracleComp.sample (π.onNet κ C q s) }

/-- A protocol is *terminating* if every party always outputs a decision (either `some b` or
agreed fallback `none`) after `rounds k` rounds. -/
@[expose] def Terminating (π : PlainBroadcastProtocol State Msg) : Prop :=
  ∀ κ i st, (π.decideOut κ i st).isSome = true

end PlainBroadcastProtocol

/-! ### 6-node Fischer-Lynch-Merritt hexagon execution -/

/-- Party role `v % 3` of hexagon node `v : Fin 6`. -/
@[expose] def hexRole : Fin 6 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2

/-- Embed party index `k : Fin 3` into the first half `{0, 1, 2}` of the 6-node hexagon. -/
@[expose] def embed6 : Fin 3 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Initial input assigned to each hexagon node: `A0` (node `0`) gets `some false`, `A1` (node
`3`) gets `some true`, and receiver copies `1, 2, 4, 5` get `none`. -/
@[expose] def hexInput : Fin 6 → Option Bool
  | ⟨0, _⟩ => some false
  | ⟨3, _⟩ => some true
  | _ => none

/-- Independent product draw over the 6 hexagon nodes. -/
@[expose] def sampleHex {State : Type} (p : Fin 6 → ProbComp State) : ProbComp (Fin 6 → State) := do
  let x0 ← p 0
  let x1 ← p 1
  let x2 ← p 2
  let x3 ← p 3
  let x4 ← p 4
  let x5 ← p 5
  return fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5

/-- Single-node round-`r` transition in the 6-node hexagon ring. -/
@[expose] def hexNodeUpdate {State Msg : Type} (π : PlainBroadcastProtocol State Msg)
    (κ r : ℕ) (h : Fin 6 → State) (v : Fin 6) : ProbComp State :=
  π.update κ (hexRole v) r (h v)
    (π.sendNext κ (hexRole (v + 5)) r (h (v + 5)))
    (π.sendPrev κ (hexRole (v + 1)) r (h (v + 1)))

/-- Initial state distribution of the 6-node hexagon ring. -/
@[expose] def hexInit {State Msg : Type} (π : PlainBroadcastProtocol State Msg) (κ : ℕ) :
    ProbComp (Fin 6 → State) :=
  sampleHex fun v => π.init κ (hexRole v) (hexInput v)

/-- Synchronous round-`r` update of all 6 hexagon nodes. -/
@[expose] def hexRound {State Msg : Type} (π : PlainBroadcastProtocol State Msg)
    (κ r : ℕ) (h : Fin 6 → State) : ProbComp (Fin 6 → State) :=
  sampleHex (hexNodeUpdate π κ r h)

/-- Execute `rem` consecutive synchronous rounds of the 6-node hexagon starting at round `r`. -/
@[expose] def hexRoundsFrom {State Msg : Type} (π : PlainBroadcastProtocol State Msg) (κ : ℕ) :
    ℕ → ℕ → (Fin 6 → State) → ProbComp (Fin 6 → State)
  | _, 0, h => pure h
  | r, m + 1, h => hexRound π κ r h >>= hexRoundsFrom π κ (r + 1) m

/-- Complete `pi.rounds k`-round execution of the 6-node hexagon ring. -/
@[expose] def hexExec {State Msg : Type} (π : PlainBroadcastProtocol State Msg) (κ : ℕ) :
    ProbComp (Fin 6 → State) :=
  hexInit π κ >>= hexRoundsFrom π κ 0 (π.rounds κ)

/-- Termination probability of node `1` (`B0`, party `1`) in the 6-node hexagon execution. -/
@[expose] noncomputable def PlainBroadcastProtocol.hexTermOne {State Msg : Type}
    (π : PlainBroadcastProtocol State Msg) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability ((hexExec π κ).eval.map fun h => (π.decideOut κ 1 (h 1)).isSome)

/-- Termination probability of node `2` (`C0`, party `2`) in the 6-node hexagon execution. -/
@[expose] noncomputable def PlainBroadcastProtocol.hexTermTwo {State Msg : Type}
    (π : PlainBroadcastProtocol State Msg) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability ((hexExec π κ).eval.map fun h => (π.decideOut κ 2 (h 2)).isSome)

/-! ### Hexagon-cut attack environments and query/call budgets -/

section Environments

variable {State Msg : Type}

/-- Injected message matrix from corrupt party `k + 2` delivering `mLeft` to honest party `k` and
`mRight` to honest party `k + 1`. -/
@[expose] def mkCutInj (k : Fin 3) (mLeft mRight : Msg) : Fin 3 → Fin 3 → Msg :=
  fun _ dst => if dst = k then mLeft else mRight

/-- Simulate `rem` synchronous rounds of the 4-node chain `(k+2, k+3, k+4, k+5)` against the two
honest parties `k` and `k + 1` in `C = {k + 2}`, starting at round `r`. -/
@[expose] def runCutRounds (π : PlainBroadcastProtocol State Msg) (k : Fin 3) (κ : ℕ) :
    ℕ → ℕ → State → State → State → State →
    ProbOracleComp (execSpec 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
      (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))) Bool
  | _, 0, _, _, _, _ => pure true
  | r, m + 1, s2, s3, s4, s5 => do
    let rL ← queryAdv (.inr (.readMsg k (k + 2)))
    let rR ← queryAdv (.inr (.readMsg (k + 1) (k + 2)))
    match rL, rR with
    | .inr (.msg (some mL)), .inr (.msg (some mR)) =>
      let mToLeft := π.sendNext κ (k + 2) r s5
      let mToRight := π.sendPrev κ (k + 2) r s2
      let _ ← queryAdv (.inr (.stepRound (mkCutInj k mToLeft mToRight)))
      let s2' ← ProbOracleComp.sample (π.update κ (hexRole (embed6 k + 2)) r s2 mR
        (π.sendPrev κ (hexRole (embed6 k + 3)) r s3))
      let s3' ← ProbOracleComp.sample (π.update κ (hexRole (embed6 k + 3)) r s3
        (π.sendNext κ (hexRole (embed6 k + 2)) r s2)
        (π.sendPrev κ (hexRole (embed6 k + 4)) r s4))
      let s4' ← ProbOracleComp.sample (π.update κ (hexRole (embed6 k + 4)) r s4
        (π.sendNext κ (hexRole (embed6 k + 3)) r s3)
        (π.sendPrev κ (hexRole (embed6 k + 5)) r s5))
      let s5' ← ProbOracleComp.sample (π.update κ (hexRole (embed6 k + 5)) r s5
        (π.sendNext κ (hexRole (embed6 k + 4)) r s4) mL)
      runCutRounds π k κ (r + 1) m s2' s3' s4' s5'
    | _, _ => pure false

/-- Initialize the 4 simulated hexagon nodes `(k+2, k+3, k+4, k+5)` and run all `pi.rounds k`
synchronous rounds against the honest pair `{k, k + 1}` (`C = {k + 2}`). -/
@[expose] def runCutChain (π : PlainBroadcastProtocol State Msg) (k : Fin 3) (κ : ℕ) :
    ProbOracleComp (execSpec 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
      (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))) Bool := do
  let s2 ← ProbOracleComp.sample (π.init κ (hexRole (embed6 k + 2)) (hexInput (embed6 k + 2)))
  let s3 ← ProbOracleComp.sample (π.init κ (hexRole (embed6 k + 3)) (hexInput (embed6 k + 3)))
  let s4 ← ProbOracleComp.sample (π.init κ (hexRole (embed6 k + 4)) (hexInput (embed6 k + 4)))
  let s5 ← ProbOracleComp.sample (π.init κ (hexRole (embed6 k + 5)) (hexInput (embed6 k + 5)))
  runCutRounds π k κ 0 (π.rounds κ) s2 s3 s4 s5

/-- **Agreement cut environment (`C = {0}`, cut `k = 1`):** simulates corrupt sender `0` using the
4-node chain `3 - 4 - 5 - 0` against honest parties `1` (`B0`) and `2` (`C0`), and outputs `true`
iff both honest parties terminate with conflicting outputs (`out1 != out2`). -/
@[expose] def bcastAgr0Env (π : PlainBroadcastProtocol State Msg) :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
      (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg)) := fun κ _ => do
  let ok ← runCutChain π 1 κ
  if ok then
    let out1 ← queryParty 1 .poll
    let out2 ← queryParty 2 .poll
    return decide (out1.isSome ∧ out2.isSome ∧ out1 ≠ out2)
  else pure false

/-- **Validity cut environment for `C = {1}` (cut `k = 2`):** instructs honest sender `0` (`A1`) to
broadcast `true`, simulates corrupt party `1` using the 4-node chain `4 - 5 - 0 - 1`, and outputs
`true` iff honest party `2` (`C0`) terminates with an output other than
`.delivered (some true)`. -/
@[expose] def bcastVal1Env (π : PlainBroadcastProtocol State Msg) :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
      (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg)) := fun κ _ => do
  let _ ← queryParty 0 (.broadcast true)
  let ok ← runCutChain π 2 κ
  if ok then
    let out2 ← queryParty 2 .poll
    return decide (out2.isSome ∧ out2 ≠ some (.delivered (some true)))
  else pure false

/-- **Validity cut environment for `C = {2}` (cut `k = 0`):** instructs honest sender `0` (`A0`) to
broadcast `false`, simulates corrupt party `2` using the 4-node chain `2 - 3 - 4 - 5`, and outputs
`true` iff honest party `1` (`B0`) terminates with an output other than
`.delivered (some false)`. -/
@[expose] def bcastVal2Env (π : PlainBroadcastProtocol State Msg) :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool)
      (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
      (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg)) := fun κ _ => do
  let _ ← queryParty 0 (.broadcast false)
  let ok ← runCutChain π 0 κ
  if ok then
    let out1 ← queryParty 1 .poll
    return decide (out1.isSome ∧ out1 ≠ some (.delivered (some false)))
  else pure false

/-- Total call budget (external queries plus private samples) of each hexagon-cut environment. -/
@[expose] def bcastCallBudget (R qInit qUpd : ℕ) : ℕ :=
  4 * qInit + R * (4 * qUpd + 3) + 2

/-- External oracle-query budget (excluding private samples) of each hexagon-cut environment. -/
@[expose] def bcastExtBudget (R : ℕ) : ℕ :=
  3 * R + 2

/-- Polynomial total-call budget matching `bcastCallBudget` for polynomial round and sampling
bounds. -/
@[expose] noncomputable def bcastPolyBudget (pR pInit pUpd : Polynomial ℕ) : Polynomial ℕ :=
  4 * pInit + pR * (4 * pUpd + 3) + 2

private abbrev BcastExecSpec (Msg : Type) :=
  execSpec 3 (BroadcastInput Bool) (BroadcastOutput Bool)
    (RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))
    (RoutedNetR (BroadcastOutput Bool) (PlainBcastNetR Msg))

private theorem isCostBounded_runCutRounds {π : PlainBroadcastProtocol State Msg}
    {cost : (ℕ ⊕ (Fin 3 × BroadcastInput Bool ⊕
      RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))) → ℕ}
    {κ qUpd : ℕ} (hExt : ∀ q, cost (.inr q) = 1)
    (hU : ∀ i r st m1 m2, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := BcastExecSpec Msg) (π.update κ i r st m1 m2)) qUpd)
    (k : Fin 3) (r rem : ℕ) (s2 s3 s4 s5 : State) :
    OracleComp.IsCostBounded cost (runCutRounds π k κ r rem s2 s3 s4 s5)
      (rem * (4 * qUpd + 3)) := by
  have hq : ∀ q, OracleComp.IsCostBounded cost
      (ProbOracleComp.query (spec := BcastExecSpec Msg) q) 1 :=
    fun q => hExt q ▸ OracleComp.IsCostBounded.query (cost := cost) (.inr q)
  induction rem generalizing r s2 s3 s4 s5 with
  | zero =>
    rw [runCutRounds, Nat.zero_mul]
    exact .pure true 0
  | succ m ih =>
    have hbud : (m + 1) * (4 * qUpd + 3) =
        1 + (1 + (1 + (qUpd + (qUpd + (qUpd + (qUpd + m * (4 * qUpd + 3))))))) := by ring
    rw [runCutRounds, hbud]
    refine (hq _).bind fun rL => (hq _).bind fun rR => ?_
    rcases rL with _ | ⟨(_ | mL) | _⟩ <;> try exact .pure false _
    rcases rR with _ | ⟨(_ | mR) | _⟩ <;> try exact .pure false _
    exact (hq _).bind fun _ => (hU ..).bind fun s2' => (hU ..).bind fun s3' =>
      (hU ..).bind fun s4' => (hU ..).bind fun s5' => ih (r + 1) s2' s3' s4' s5'

private theorem isCostBounded_runCutChain {π : PlainBroadcastProtocol State Msg}
    {cost : (ℕ ⊕ (Fin 3 × BroadcastInput Bool ⊕
      RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))) → ℕ}
    {κ qInit qUpd : ℕ} (hExt : ∀ q, cost (.inr q) = 1)
    (hI : ∀ i x, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := BcastExecSpec Msg) (π.init κ i x)) qInit)
    (hU : ∀ i r st m1 m2, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := BcastExecSpec Msg) (π.update κ i r st m1 m2)) qUpd)
    (k : Fin 3) :
    OracleComp.IsCostBounded cost (runCutChain π k κ)
      (4 * qInit + π.rounds κ * (4 * qUpd + 3)) := by
  have hbud : 4 * qInit + π.rounds κ * (4 * qUpd + 3) =
      qInit + (qInit + (qInit + (qInit + π.rounds κ * (4 * qUpd + 3)))) := by ring
  rw [runCutChain, hbud]
  exact (hI ..).bind fun s2 => (hI ..).bind fun s3 => (hI ..).bind fun s4 =>
    (hI ..).bind fun s5 => isCostBounded_runCutRounds hExt hU k 0 (π.rounds κ) s2 s3 s4 s5

private theorem isCostBounded_bcastEnvs {π : PlainBroadcastProtocol State Msg}
    {cost : (ℕ ⊕ (Fin 3 × BroadcastInput Bool ⊕
      RoutedNetQ 3 (BroadcastInput Bool) (PlainBcastNetQ Msg))) → ℕ}
    {κ qInit qUpd : ℕ} (hExt : ∀ q, cost (.inr q) = 1)
    (hI : ∀ i x, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := BcastExecSpec Msg) (π.init κ i x)) qInit)
    (hU : ∀ i r st m1 m2, OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := BcastExecSpec Msg) (π.update κ i r st m1 m2)) qUpd)
    (z : List Bool) :
    OracleComp.IsCostBounded cost (bcastAgr0Env π κ z)
        (bcastCallBudget (π.rounds κ) qInit qUpd) ∧
      OracleComp.IsCostBounded cost (bcastVal1Env π κ z)
        (bcastCallBudget (π.rounds κ) qInit qUpd) ∧
      OracleComp.IsCostBounded cost (bcastVal2Env π κ z)
        (bcastCallBudget (π.rounds κ) qInit qUpd) := by
  have hq : ∀ q, OracleComp.IsCostBounded cost
      (ProbOracleComp.query (spec := BcastExecSpec Msg) q) 1 :=
    fun q => hExt q ▸ OracleComp.IsCostBounded.query (cost := cost) (.inr q)
  have hc := isCostBounded_runCutChain hExt hI hU
  have hbud : bcastCallBudget (π.rounds κ) qInit qUpd =
      1 + ((4 * qInit + π.rounds κ * (4 * qUpd + 3)) + 1) := by rw [bcastCallBudget]; omega
  refine ⟨(hc 1).bind fun ok => ?_, ?_, ?_⟩
  · cases ok
    · exact .pure false 2
    · exact (hq _).bind fun _ => (hq _).bind_pure
  · dsimp only [bcastVal1Env]
    rw [hbud]
    exact (hq _).bind fun _ => (hc 2).bind fun ok =>
      match ok with | false => .pure false 1 | true => (hq _).bind_pure
  · dsimp only [bcastVal2Env]
    rw [hbud]
    exact (hq _).bind fun _ => (hc 0).bind fun ok =>
      match ok with | false => .pure false 1 | true => (hq _).bind_pure

/-- **Pointwise total-call budgets** of all three hexagon-cut environments
(`OracleComp.IsQueryBounded`, charging `1` per external query and `1` per private sample): every
environment makes at most `bcastCallBudget (pi.rounds k) qInit qUpd` calls. -/
theorem isQueryBounded_bcastEnvs {π : PlainBroadcastProtocol State Msg} {κ qInit qUpd : ℕ}
    (hI : ∀ i x, (π.init κ i x).IsQueryBounded qInit)
    (hU : ∀ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded qUpd) (z : List Bool) :
    OracleComp.IsQueryBounded (bcastAgr0Env π κ z) (bcastCallBudget (π.rounds κ) qInit qUpd) ∧
      OracleComp.IsQueryBounded (bcastVal1Env π κ z) (bcastCallBudget (π.rounds κ) qInit qUpd) ∧
      OracleComp.IsQueryBounded (bcastVal2Env π κ z) (bcastCallBudget (π.rounds κ) qInit qUpd) :=
  isCostBounded_bcastEnvs (fun _ => rfl) (fun _ _ => Machine.isQueryBounded_sample (hI ..))
    (fun _ _ _ _ _ => Machine.isQueryBounded_sample (hU ..)) z

/-- **External-query budgets** of all three hexagon-cut environments
(`ProbOracleComp.IsQueryBounded`, private samples free): every environment makes at most
`bcastExtBudget (pi.rounds k) = 3 * pi.rounds k + 2` external queries regardless of the sampling
complexity of `pi`. -/
theorem isExtQueryBounded_bcastEnvs (π : PlainBroadcastProtocol State Msg) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded (bcastAgr0Env π κ z) (bcastExtBudget (π.rounds κ)) ∧
      ProbOracleComp.IsQueryBounded (bcastVal1Env π κ z) (bcastExtBudget (π.rounds κ)) ∧
      ProbOracleComp.IsQueryBounded (bcastVal2Env π κ z) (bcastExtBudget (π.rounds κ)) := by
  have heq : bcastCallBudget (π.rounds κ) 0 0 = bcastExtBudget (π.rounds κ) := by
    simp only [bcastCallBudget, bcastExtBudget]
    omega
  rw [← heq]
  exact isCostBounded_bcastEnvs (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => rfl)
    (fun _ _ => ProbOracleComp.isCostBounded_sample _ _)
    (fun _ _ _ _ _ => ProbOracleComp.isCostBounded_sample _ _) z

/-! ### Exact real-world coupling to the 6-node hexagon ring -/

/-- Protocol state at round `r` for cut `k : Fin 3` (`C = {k + 2}`), where honest parties `k` and
`k + 1` hold `a0` and `a1` and corrupt party `k + 2` holds `none`, typed directly as a state of
`pi.toProtocol k {k + 2}`. -/
@[expose] def cutRouterState (π : PlainBroadcastProtocol State Msg) (k : Fin 3) (κ r : ℕ)
    (a0 a1 : State) : (π.toProtocol κ ({k + 2} : Finset (Fin 3))).State :=
  { round := r
    localState := fun i => if i = k then some a0 else if i = k + 1 then some a1 else none }

private def assembleCut (k : Fin 3) (a0 a1 a2 a3 a4 a5 : State) : Fin 6 → State :=
  fun v =>
    if v = embed6 k then a0
    else if v = embed6 k + 1 then a1
    else if v = embed6 k + 2 then a2
    else if v = embed6 k + 3 then a3
    else if v = embed6 k + 4 then a4
    else a5

private theorem bind_rotate_last {α : Type} (p0 p1 p2 p3 p4 p5 : PMF State)
    (f : State → State → State → State → State → State → α) :
    (p0.bind fun a0 => p1.bind fun a1 => p2.bind fun a2 =>
      p3.bind fun a3 => p4.bind fun a4 => p5.map fun a5 => f a0 a1 a2 a3 a4 a5) =
    (p5.bind fun a5 => p0.bind fun a0 => p1.bind fun a1 =>
      p2.bind fun a2 => p3.bind fun a3 => p4.map fun a4 => f a0 a1 a2 a3 a4 a5) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  conv_lhs => enter [2, a0, 2, a1, 2, a2, 2, a3]; rw [PMF.bind_comm]
  conv_lhs => enter [2, a0, 2, a1, 2, a2]; rw [PMF.bind_comm]
  conv_lhs => enter [2, a0, 2, a1]; rw [PMF.bind_comm]
  conv_lhs => enter [2, a0]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]

private theorem eval_sampleHexRot_eq_sampleHex (k : Fin 3) (p : Fin 6 → ProbComp State) :
    ((p (embed6 k)).eval.bind fun a0 =>
      (p (embed6 k + 1)).eval.bind fun a1 =>
      (p (embed6 k + 2)).eval.bind fun a2 =>
      (p (embed6 k + 3)).eval.bind fun a3 =>
      (p (embed6 k + 4)).eval.bind fun a4 =>
      (p (embed6 k + 5)).eval.map fun a5 =>
        assembleCut k a0 a1 a2 a3 a4 a5) = (sampleHex p).eval := by
  have hbase : (sampleHex p).eval =
      ((p 0).eval.bind fun x0 => (p 1).eval.bind fun x1 => (p 2).eval.bind fun x2 =>
        (p 3).eval.bind fun x3 => (p 4).eval.bind fun x4 => (p 5).eval.map fun x5 =>
          fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5) := by
    simp only [sampleHex, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [hbase]
  fin_cases k
  · refine congrArg _ (funext fun a0 => congrArg _ (funext fun a1 => congrArg _ (funext fun a2 =>
      congrArg _ (funext fun a3 => congrArg _ (funext fun a4 => congrArg (PMF.map · _)
        (funext fun a5 => funext fun v => by fin_cases v <;> rfl))))))
  · rw [bind_rotate_last]
    refine congrArg _ (funext fun a5 => congrArg _ (funext fun a0 => congrArg _ (funext fun a1 =>
      congrArg _ (funext fun a2 => congrArg _ (funext fun a3 => congrArg (PMF.map · _)
        (funext fun a4 => funext fun v => by fin_cases v <;> rfl))))))
  · rw [bind_rotate_last, bind_rotate_last]
    refine congrArg _ (funext fun a4 => congrArg _ (funext fun a5 => congrArg _ (funext fun a0 =>
      congrArg _ (funext fun a1 => congrArg _ (funext fun a2 => congrArg (PMF.map · _)
        (funext fun a3 => funext fun v => by fin_cases v <;> rfl))))))

private theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  omega

private theorem closeEval_readMsg_cut (π : PlainBroadcastProtocol State Msg) (k : Fin 3)
    {κ r : ℕ} (hr : r < π.rounds κ) (a0 a1 : State) :
    Machine.closeEval (((corruptRouter {k + 2} (π.toProtocol κ {k + 2})).handle
      (.inr (.inr (.readMsg k (k + 2))))).run (cutRouterState π k κ r a0 a1)) =
      PMF.pure (.inr (.msg (some (π.sendPrev κ k r a0))), cutRouterState π k κ r a0 a1) ∧
    Machine.closeEval (((corruptRouter {k + 2} (π.toProtocol κ {k + 2})).handle
      (.inr (.inr (.readMsg (k + 1) (k + 2))))).run (cutRouterState π k κ r a0 a1)) =
      PMF.pure (.inr (.msg (some (π.sendNext κ (k + 1) r a1))), cutRouterState π k κ r a0 a1) := by
  constructor <;> (
    rw [closeEval_corruptRouter_inr_inr]
    rcases fin3_cases k with rfl | rfl | rfl <;>
      uc_norm [PlainBroadcastProtocol.toProtocol, PlainBroadcastProtocol.onNet,
        PlainBroadcastProtocol.sendTo, StateT.run, cutRouterState, hr, Finset.mem_singleton,
        Fin.reduceAdd, Fin.reduceEq, not_false_eq_true, and_self, Option.bind_some, ↓reduceIte])

private theorem assembleCut_apply (k : Fin 3) (a0 a1 a2 a3 a4 a5 : State) :
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k) = a0 ∧
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k + 1) = a1 ∧
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k + 2) = a2 ∧
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k + 3) = a3 ∧
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k + 4) = a4 ∧
    assembleCut k a0 a1 a2 a3 a4 a5 (embed6 k + 5) = a5 := by
  fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem closeEval_stepRound_cut (π : PlainBroadcastProtocol State Msg) (k : Fin 3)
    {κ r : ℕ} (hr : r < π.rounds κ) (h : Fin 6 → State) :
    Machine.closeEval (((corruptRouter {k + 2} (π.toProtocol κ {k + 2})).handle
      (.inr (.inr (.stepRound (mkCutInj k
        (π.sendNext κ (k + 2) r (h (embed6 k + 5)))
        (π.sendPrev κ (k + 2) r (h (embed6 k + 2)))))))).run
      (cutRouterState π k κ r (h (embed6 k)) (h (embed6 k + 1)))) =
      (hexNodeUpdate π κ r h (embed6 k)).eval.bind fun s0 =>
        (hexNodeUpdate π κ r h (embed6 k + 1)).eval.map fun s1 =>
          (.inr .ack, cutRouterState π k κ (r + 1) s0 s1) := by
  rw [closeEval_corruptRouter_inr_inr]
  have hall : ∀ i : Fin 3, i ∉ ({k + 2} : Finset (Fin 3)) →
      ((cutRouterState π k κ r (h (embed6 k)) (h (embed6 k + 1))).localState i).isSome = true := by
    intro i hi
    rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases i with rfl | rfl | rfl <;>
      simp_all [cutRouterState]
  change PMF.map _ (Machine.closeEval (ProbOracleComp.sample
    (π.onNet κ {k + 2} _ (cutRouterState π k κ r (h (embed6 k)) (h (embed6 k + 1)))))) = _
  dsimp only [PlainBroadcastProtocol.onNet]
  rw [ite_eq_left ⟨hr, hall⟩]
  rcases fin3_cases k with rfl | rfl | rfl <;>
    uc_norm [PlainBroadcastProtocol.stepParty, PlainBroadcastProtocol.recvPrev,
      PlainBroadcastProtocol.recvNext, mkCutInj, hexNodeUpdate, hexRole, embed6,
      cutRouterState, Finset.mem_singleton, Fin.reduceAdd, Fin.reduceEq, ↓reduceIte]
  all_goals
    pmf_swap
    refine congrArg PMF.pure (congrArg (Prod.mk _) ?_)
    congr 1; funext i; fin_cases i <;> rfl

/-- **Exact `rem`-round hexagon-cut coupling:** running `runCutRounds pi k kap r rem` against
`corruptRouter {k + 2} (pi.toProtocol kap {k + 2})` from `cutRouterState pi k kap r` produces the
exact joint distribution of `hexRoundsFrom pi kap r rem h` projected onto the honest pair
`{k, k + 1}`. -/
theorem closeEval_runCutRounds_eq_hexRoundsFrom (π : PlainBroadcastProtocol State Msg) (k : Fin 3)
    (κ r rem : ℕ) (hrem : r + rem ≤ π.rounds κ) (h : Fin 6 → State) :
    Machine.closeEval ((corruptRouter {k + 2} (π.toProtocol κ {k + 2})).runFrom
      (runCutRounds π k κ r rem (h (embed6 k + 2)) (h (embed6 k + 3))
        (h (embed6 k + 4)) (h (embed6 k + 5)))
      (cutRouterState π k κ r (h (embed6 k)) (h (embed6 k + 1)))) =
      (hexRoundsFrom π κ r rem h).eval.map fun h' =>
        (true, cutRouterState π k κ (r + rem) (h' (embed6 k)) (h' (embed6 k + 1))) := by
  induction rem generalizing r h with
  | zero => uc_norm [runCutRounds, hexRoundsFrom]
  | succ m ih =>
    have hr : r < π.rounds κ := by omega
    have hsim :
        (π.update κ (hexRole (embed6 k + 2)) r (h (embed6 k + 2))
          (π.sendNext κ (k + 1) r (h (embed6 k + 1)))
          (π.sendPrev κ (hexRole (embed6 k + 3)) r (h (embed6 k + 3))) =
          hexNodeUpdate π κ r h (embed6 k + 2)) ∧
        (π.update κ (hexRole (embed6 k + 3)) r (h (embed6 k + 3))
          (π.sendNext κ (hexRole (embed6 k + 2)) r (h (embed6 k + 2)))
          (π.sendPrev κ (hexRole (embed6 k + 4)) r (h (embed6 k + 4))) =
          hexNodeUpdate π κ r h (embed6 k + 3)) ∧
        (π.update κ (hexRole (embed6 k + 4)) r (h (embed6 k + 4))
          (π.sendNext κ (hexRole (embed6 k + 3)) r (h (embed6 k + 3)))
          (π.sendPrev κ (hexRole (embed6 k + 5)) r (h (embed6 k + 5))) =
          hexNodeUpdate π κ r h (embed6 k + 4)) ∧
        (π.update κ (hexRole (embed6 k + 5)) r (h (embed6 k + 5))
          (π.sendNext κ (hexRole (embed6 k + 4)) r (h (embed6 k + 4)))
          (π.sendPrev κ k r (h (embed6 k))) =
          hexNodeUpdate π κ r h (embed6 k + 5)) := by fin_cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hrm := closeEval_readMsg_cut π k hr (h (embed6 k)) (h (embed6 k + 1))
    uc_norm [runCutRounds, hrm.1, hrm.2, closeEval_stepRound_cut π k hr,
      hsim.1, hsim.2.1, hsim.2.2.1, hsim.2.2.2]
    simp only [hexRoundsFrom, hexRound, ProbComp.eval_bind, PMF.map_bind,
      ← eval_sampleHexRot_eq_sampleHex k (hexNodeUpdate π κ r h), pmf_norm]
    refine congrArg _ (funext fun a0 => congrArg _ (funext fun a1 => congrArg _ (funext fun a2 =>
      congrArg _ (funext fun a3 => congrArg _ (funext fun a4 =>
        congrArg _ (funext fun a5 => ?_))))))
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := assembleCut_apply k a0 a1 a2 a3 a4 a5
    have hrec := ih (r + 1) (by omega) (assembleCut k a0 a1 a2 a3 a4 a5)
    rwa [h0, h1, h2, h3, h4, h5, show r + 1 + m = r + (m + 1) by omega] at hrec

private theorem closeEval_poll_honest (π : PlainBroadcastProtocol State Msg) (κ : ℕ)
    (C : Finset (Fin 3)) (s : (π.toProtocol κ C).State) (hs : π.rounds κ ≤ s.round)
    (i : Fin 3) (hi : i ∉ C) :
    Machine.closeEval (((corruptRouter C (π.toProtocol κ C)).handle (.inl (i, .poll))).run s) =
      PMF.pure ((s.localState i).bind (fun st => (π.decideOut κ i st).map .delivered), s) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  uc_norm [PlainBroadcastProtocol.toProtocol, PlainBroadcastProtocol.onInput, StateT.run, hi, hs,
    ↓reduceIte]

private theorem eval_runCutChain_cut (π : PlainBroadcastProtocol State Msg) (k : Fin 3) (κ : ℕ)
    (a0 a1 : State) :
    Machine.closeEval ((corruptRouter {k + 2} (π.toProtocol κ {k + 2})).runFrom
      (runCutChain π k κ) (cutRouterState π k κ 0 a0 a1)) =
      (π.init κ (hexRole (embed6 k + 2)) (hexInput (embed6 k + 2))).eval.bind fun a2 =>
      (π.init κ (hexRole (embed6 k + 3)) (hexInput (embed6 k + 3))).eval.bind fun a3 =>
      (π.init κ (hexRole (embed6 k + 4)) (hexInput (embed6 k + 4))).eval.bind fun a4 =>
      (π.init κ (hexRole (embed6 k + 5)) (hexInput (embed6 k + 5))).eval.bind fun a5 =>
        (hexRoundsFrom π κ 0 (π.rounds κ) (assembleCut k a0 a1 a2 a3 a4 a5)).eval.map fun h' =>
          (true, cutRouterState π k κ (π.rounds κ) (h' (embed6 k)) (h' (embed6 k + 1))) := by
  uc_norm [runCutChain]
  refine congrArg _ (funext fun a2 => congrArg _ (funext fun a3 => congrArg _ (funext fun a4 =>
    congrArg _ (funext fun a5 => ?_))))
  have h0 := closeEval_runCutRounds_eq_hexRoundsFrom π k κ 0 (π.rounds κ) (by omega)
    (assembleCut k a0 a1 a2 a3 a4 a5)
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := assembleCut_apply k a0 a1 a2 a3 a4 a5
  rwa [ha0, ha1, ha2, ha3, ha4, ha5, Nat.zero_add] at h0

private theorem eval_init_cut_bcast (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (b : Bool) :
    (((corruptRouter ({cond b 1 2} : Finset (Fin 3))
        (π.toProtocol κ {cond b 1 2})).init.eval.bind fun s0 =>
      Machine.closeEval (((corruptRouter {cond b 1 2}
        (π.toProtocol κ {cond b 1 2})).handle (.inl (0, .broadcast b))).run s0)).bind
      fun x => Machine.closeEval ((corruptRouter {cond b 1 2}
        (π.toProtocol κ {cond b 1 2})).runFrom
        (runCutChain π (cond b 2 0) κ) x.2)) =
      (hexExec π κ).eval.map fun h' =>
        (true, cutRouterState π (cond b 2 0) κ (π.rounds κ)
          (h' (embed6 (cond b 2 0))) (h' (embed6 (cond b 2 0) + 1))) := by
  have hbcast (a : State) :
      Machine.closeEval (((corruptRouter ({cond b 1 2} : Finset (Fin 3))
        (π.toProtocol κ {cond b 1 2})).handle (.inl (0, .broadcast b))).run
        ({ round := 0, localState := fun i => if i = cond b 2 1 then some a else none } :
          (π.toProtocol κ {cond b 1 2}).State)) =
        (π.init κ 0 (some b)).eval.map fun a0 =>
          (none, cutRouterState π (cond b 2 0) κ 0 (cond b a a0) (cond b a0 a)) := by
    cases b <;> rw [corruptRouter_handle_inl_of_notMem _ _ (by decide)] <;>
      uc_norm [PlainBroadcastProtocol.toProtocol, PlainBroadcastProtocol.onInput, StateT.run,
        cond, Finset.mem_singleton, Fin.reduceEq, Option.isNone_none, and_self, ↓reduceIte]
    all_goals
      rw [← PMF.bind_pure_comp]
      exact congrArg _ (funext fun a0 => congrArg PMF.pure (congrArg (Prod.mk none)
        (by congr 1; funext i; fin_cases i <;> rfl)))
  have hinit :
      (corruptRouter ({cond b 1 2} : Finset (Fin 3)) (π.toProtocol κ {cond b 1 2})).init.eval =
        (π.init κ (cond b 2 1) none).eval.map fun a =>
          ({ round := 0, localState := fun i => if i = cond b 2 1 then some a else none } :
            (π.toProtocol κ {cond b 1 2}).State) := by
    cases b <;> uc_norm [corruptRouter, PlainBroadcastProtocol.toProtocol,
      PlainBroadcastProtocol.initState, cond, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    all_goals
      rw [← PMF.bind_pure_comp]
      exact congrArg _ (funext fun a => congrArg PMF.pure
        (by congr 1; funext i; fin_cases i <;> rfl))
  rw [hinit]
  simp only [hexExec, hexInit, ProbComp.eval_bind, PMF.map_bind,
    ← eval_sampleHexRot_eq_sampleHex (cond b 2 0)
      (fun v => π.init κ (hexRole v) (hexInput v)), pmf_norm]
  cases b
  · uc_norm [Function.comp_def, cond, embed6, hexRole, hexInput, Fin.reduceAdd]
    pmf_swap with a1
    have hb := hbcast a1
    dsimp only [cond] at hb
    rw [hb]
    uc_norm
    exact congrArg _ (funext fun a0 => eval_runCutChain_cut π 0 κ a0 a1)
  · uc_norm [Function.comp_def, cond]
    refine congrArg _ (funext fun a0 => ?_)
    have hb := hbcast a0
    dsimp only [cond] at hb
    rw [hb]
    uc_norm
    exact congrArg _ (funext fun a1 => eval_runCutChain_cut π 2 κ a0 a1)

private theorem eval_init_cut1 (π : PlainBroadcastProtocol State Msg) (κ : ℕ) :
    ((corruptRouter ({0} : Finset (Fin 3)) (π.toProtocol κ {0})).init.eval.bind fun s0 =>
      Machine.closeEval ((corruptRouter {0} (π.toProtocol κ {0})).runFrom
        (runCutChain π 1 κ) s0)) =
      (hexExec π κ).eval.map fun h' =>
        (true, cutRouterState π 1 κ (π.rounds κ) (h' 1) (h' 2)) := by
  rw [show (corruptRouter ({0} : Finset (Fin 3)) (π.toProtocol κ {0})).init.eval =
      (π.init κ 1 none).eval.bind fun a0 =>
        (π.init κ 2 none).eval.map fun a1 => cutRouterState π 1 κ 0 a0 a1 by
    uc_norm [corruptRouter, PlainBroadcastProtocol.toProtocol, PlainBroadcastProtocol.initState,
      Finset.mem_singleton, Fin.reduceEq, ↓reduceIte]
    exact congrArg _ (funext fun a0 => congrArg (PMF.map · _)
      (funext fun a1 => by congr 1; funext i; fin_cases i <;> rfl))]
  simp only [hexExec, hexInit, ProbComp.eval_bind, PMF.map_bind,
    ← eval_sampleHexRot_eq_sampleHex 1 (fun v => π.init κ (hexRole v) (hexInput v)), pmf_norm]
  uc_norm [Function.comp_def]
  exact congrArg _ (funext fun a0 => congrArg _ (funext fun a1 => eval_runCutChain_cut π 1 κ a0 a1))

/-- **Exact real-world hexagon coupling:** against `pi.toProtocol` and `dummyAdversary`, the three
environments `bcastAgr0Env pi` (`C = {0}`), `bcastVal1Env pi` (`C = {1}`), and `bcastVal2Env pi`
(`C = {2}`) evaluate to the exact three marginals of the single 6-node hexagon distribution
`hexExec pi k`. -/
theorem eval_exec_real_bcastEnvs (π : PlainBroadcastProtocol State Msg) (κ : ℕ) (z : List Bool) :
    (exec π.toProtocol (dummyAdversary 3 _ _) {0} (bcastAgr0Env π) κ z).eval =
        ((hexExec π κ).eval.map fun h =>
          decide ((π.decideOut κ 1 (h 1)).isSome ∧ (π.decideOut κ 2 (h 2)).isSome ∧
            π.decideOut κ 1 (h 1) ≠ π.decideOut κ 2 (h 2))) ∧
      (exec π.toProtocol (dummyAdversary 3 _ _) {1} (bcastVal1Env π) κ z).eval =
        ((hexExec π κ).eval.map fun h =>
          decide ((π.decideOut κ 2 (h 2)).isSome ∧ π.decideOut κ 2 (h 2) ≠ some (some true))) ∧
      (exec π.toProtocol (dummyAdversary 3 _ _) {2} (bcastVal2Env π) κ z).eval =
        ((hexExec π κ).eval.map fun h =>
          decide ((π.decideOut κ 1 (h 1)).isSome ∧ π.decideOut κ 1 (h 1) ≠ some (some false))) := by
  have hdis (o1 o2 : Option (Option Bool)) :
      (o1.map BroadcastOutput.delivered = o2.map BroadcastOutput.delivered) ↔ o1 = o2 :=
    (Option.map_injective fun _ _ h => BroadcastOutput.delivered.inj h).eq_iff
  have hval (o : Option (Option Bool)) (b : Bool) :
      (o.map BroadcastOutput.delivered = some (.delivered (some b))) ↔ o = some (some b) := by
    rw [← Option.map_some, hdis]
  refine ⟨?_, ?_, ?_⟩
  · uc_norm [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, bcastAgr0Env]
    rw [← PMF.bind_bind, eval_init_cut1 π κ]
    uc_norm [↓reduceIte]
    refine congrArg _ (funext fun x => ?_)
    rw [closeEval_poll_honest π κ {0} _ le_rfl 1 (by decide)]
    uc_norm
    rw [closeEval_poll_honest π κ {0} _ le_rfl 2 (by decide)]
    uc_norm [cutRouterState, Fin.reduceAdd, Fin.reduceEq, ↓reduceIte, Option.bind_some,
      Function.comp_def, ne_eq, Option.isSome_map, hdis]
  · uc_norm [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, bcastVal1Env]
    have hi := eval_init_cut_bcast π κ true
    dsimp only [cond] at hi
    rw [← PMF.bind_bind, ← PMF.bind_bind, hi]
    uc_norm [↓reduceIte]
    refine congrArg _ (funext fun x => ?_)
    rw [closeEval_poll_honest π κ {1} _ le_rfl 2 (by decide)]
    uc_norm [cutRouterState, Fin.reduceAdd, Fin.reduceEq, ↓reduceIte, Option.bind_some,
      Function.comp_def, ne_eq, Option.isSome_map, hval]
  · uc_norm [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, bcastVal2Env]
    have hi := eval_init_cut_bcast π κ false
    dsimp only [cond] at hi
    rw [← PMF.bind_bind, ← PMF.bind_bind, hi]
    uc_norm [↓reduceIte]
    refine congrArg _ (funext fun x => ?_)
    rw [closeEval_poll_honest π κ {2} _ le_rfl 1 (by decide)]
    uc_norm [cutRouterState, Fin.reduceAdd, Fin.reduceEq, ↓reduceIte, Option.bind_some,
      Function.comp_def, ne_eq, Option.isSome_map, hval]

end Environments

end Cslib.Crypto.Protocols.UC

end
