/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BoundedTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-State Counterpart and Strict-PPT Certificate for `n`-Party Dolev–Strong Broadcast

Certifies the `n`-party uncapped Dolev–Strong authenticated broadcast protocol
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Protocol.lean`, adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663) as uniform strict PPT over arbitrary-length
`List Bool` message payloads in the `fSyncSigWord`-hybrid word-port UC model (`#1212`).

## Why a word-state counterpart `dsWordProtocol` is required

`dsProtocol n sender t (List Bool)` composes `dsHybrid n sender t (List Bool)` with
`fsyncSig n sender (t + 1) (List Bool)`, whose state `SyncSigState n (List Bool)` is uncountable
(`isEmpty_wordCodec_syncSigState`). Consequently `DSHybridState n (List Bool) × SyncSigState n
(List Bool)` admits no `WordCodec` (`isEmpty_wordCodec_dsProtocolState`), and `dsProtocol` admits
no `Protocol.IsPPT` certificate over any pair of word ports (`not_dsProtocol_isPPT`).

By contrast, `DSHybridState n (List Bool)` is directly word-encodable, so `dsWordProtocol` reuses
`dsHybrid n sender t (List Bool)` verbatim and replaces `fsyncSig` with `fSyncSigWord n sender
(t + 1)`. Absorbing the adversary and hybrid protocol transfers exact program-level UC execution
equivalence directly from `exec_fSyncSigWord_eq` (`exec_dsWordProtocol_eq`), yielding honest
completeness (`eval_exec_dsWordProtocol_honest_complete`) without re-proving `DSInv`.

## Potential-padded state codec and reuse of `fSyncSigWord_exists_stepPolyBounded`

On a constant-size `DSNetQ.stepParty i` activation, an honest party reads its stored inbox from
`fSyncSigWord`, extracts every message into `extracted i`, and relays every newly extracted chain
with `i` appended. Under an unpadded state encoding, this multiplies the encoded state size by a
constant factor on a constant-size request, violating `PPTCertificate`'s additive growth law and
preventing direct use of `StepPolyBounded.isPPT_comp`.

To amortize that expansion while avoiding duplication of
`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig/PPT.lean`'s private state codec
and transition proofs, `encDSWordState` pairs an explicit `dec_structure` encoding of
`DSHybridState n (List Bool)` with the `SyncSigWordState n` codec extracted from
`fSyncSigWord_exists_stepPolyBounded` (at parameter `⟨0, 0, ∅⟩`, since `fSyncSigWord`'s transitions
do not depend on `κ` or `C`), and appends an unframed unary padding tail so that the total encoded
length equals `dsStepFactor n t ^ stepsLeft * (2 * rawLen + 1)`, where
`stepsLeft = ∑ i : Fin n, ((t + 2) - stH.nextRound i) ≤ n * (t + 2)`. Every non-trivial
`stepHonestPartyWord` activation decrements `stepsLeft` by `1` and multiplies `2 * rawLen + 1` by
at most `dsStepFactor n t`, giving zero encoded-state growth on all states (including unreachable
states and states with `stS.corrupt ≠ C`). Every other transition leaves `nextRound` unchanged and
grows the encoded state by at most `dsGrowthConst n t * (|request| + 1)` bits.

Deterministic `ComputableInPolyTime` certificates for `SyncSigWordState.onInput` and
`SyncSigWordState.onBackdoor` are recovered from the extracted `PPTCertificate` via
`Cslib.Probability.computable_of_isPPTOn_pure` (evaluating a total seeded evaluator on the empty
coin tape). Because `encDSWordState` and `dsWordStateDecoder` extract the codec from the
existential `fSyncSigWord_exists_stepPolyBounded`, they are `noncomputable` and are not executable
Lean functions; their `Decoder.computable` and `ComputableInPolyTime` theorems certify genuine
uniform deterministic multi-tape Turing machines. All wire ports, `dsWordProtocol`, and its pure
step functions are computable. No `ComputableInPolyTime.of_finite` or `Decoder.finite` is used on
`List Bool` payloads, chains, or message/chain sets; directly, `of_finite` is called only on the
fixed finite corruption-set type `Finset (Fin n)` (alongside `computable_finset_mem` on
`Finset (Fin n)` and `finite_cases` on `Fin n` and the `Unit ⊕ Unit` channel tag).

## Scope and model boundary

* **Fixed `(n, t)` and non-polynomial padding constant:** `n ≥ 1` and `t : ℕ` are fixed constants,
  not functions of the security parameter `κ`. Because `dsHybrid` omits the two-value relay cap and
  per-round deduplication of [DolevStrong1983] (§4, Theorem 3) and the black-box potential charges
  one factor of `dsStepFactor n t` per remaining party-round step, `dsGrowthConst n t` is
  exponential in `n * (t + 2)`. Polynomial time and degree-`1` `StepPolyBounded` growth hold in
  `κ`, `replyBound`, request length, and state length for each fixed `(n, t)`, not uniformly or
  polynomially in `n` or `t`, and Theorem 3's `O(n²)` communication bound is not claimed.
* **No global `Machine.IsReplyBounded`:** stored payloads are echoed by `inspectParty` (and `poll`
  / `readInbox`), so `Machine.IsReplyBounded` fails for every `n ≥ 1`, `sender`, and `t` — in fact
  from a two-step reachable state at `C = ∅` (`not_isReplyBounded_dsWordProtocol`,
  `dsWordProtocol_reachable_reply_gt`). The positive bound is `StepPolyBounded` of degree
  `1` (`dsWordProtocol_exists_stepPolyBounded`).
* **Word-port UC model and remaining scope:** all statements live in this library's
  static-corruption, pull-based, monolithic-state word-port UC model over the library-specific
  `fSyncSigWord` hybrid; no equivalence with interactive Turing machine UC [Canetti2020] is
  claimed. The companion word-state simulator and strict-PPT UC realization of `fbc` are outside
  this module (`#1212`); `encDSWordState`, `dsWordStateDecoder`, `dsGrowthConst`, and their length
  and `ComputableInPolyTime` lemmas are exposed as its shared state-codec interface.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.DSNetQ.equivFin`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSNetR.equivUnit`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsNetPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsFullNetPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsRoutedNetPort`: total binary word ports for
  `dsWordProtocol`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.stepHonestPartyWord`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsSyncSigStepRouted`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordStep`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol`: word-state Dolev–Strong protocol and its
  pure deterministic transition functions.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsStepFactor`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsGrowthConst`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.encDSWordState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordStateDecoder`: potential-padded state encoding,
  total polynomial-time decoder, and linear per-step growth constant (shared with the companion
  word-state simulator under `#1212`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.encDSHybridState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybridStateDecoder`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsStepsLeft`: unpadded encoding and decoder of the local
  hybrid state, and the number of remaining active round steps.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol_handle_eq_pure`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol_polyBounded`: exact pure single-step
  equation and zero call budget for `dsWordProtocol`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.exec_dsWordProtocol_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dsWordProtocol_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dsWordProtocol_honest_complete`: exact UC
  execution equivalence with `dsProtocol` and honest completeness for all `List Bool` payloads.
* `Cslib.Crypto.Protocols.UC.DolevStrong.length_stepHonestPartyWord_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_dsWordState_setSenderInput_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_dsWordState_decided_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_dsSyncSigStepRouted_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_encDSWordState_pos`: amortized encoded-length
  bounds for `encDSWordState`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.computable_stepHonestPartyWord`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_dsSyncSigStepRouted`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_dsWordState_currentRound`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_dsWordState_nextRound`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_dsWordState_setSenderInput`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_dsWordState_decided`: polynomial-time step and
  projection certificates under `encDSWordState`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol_exists_stepPolyBounded`: uniform strict-PPT
  certification and degree-`1` `StepPolyBounded` certificate for `dsWordProtocol`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_isPPT`: uniform strict PPT of the hybrid protocol
  `dsHybrid` alone, over the subroutine party port `syncSigPartyPort n`, for composition with a
  subroutine other than `fSyncSigWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_handle_party`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_dsRoundCompute_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsStepsLeft_le`: per-activation length bounds and the bound
  on active round steps for `dsHybrid`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isEmpty_wordCodec_dsProtocolState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_dsProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordProtocol_reachable_reply_gt`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_isReplyBounded_dsWordProtocol`: uncountability
  obstruction for `dsProtocol` and reachable failure of `Machine.IsReplyBounded` for
  `dsWordProtocol`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM Cslib.Probability

/-! ### Binary word ports -/

/-- Equivalence between `DSNetQ n` and `Fin n` (`stepParty i ↦ i`). -/
@[expose] def DSNetQ.equivFin (n : ℕ) : DSNetQ n ≃ Fin n :=
  port_equiv% (DSNetQ n ≃ Fin n)
    | .stepParty i <=> i

/-- Equivalence between `DSNetR` and `Unit` (`ack ↦ ()`). -/
@[expose] def DSNetR.equivUnit : DSNetR ≃ Unit :=
  port_equiv% (DSNetR ≃ Unit)
    | .ack <=> ()

/-- Total binary word port for `dsHybrid`'s party-activation network interface: party indices use
unary `WordPort.finDecoder n` and `DSNetR.ack` uses the empty word `Decoder.unit`. -/
@[expose] def dsNetPort (n : ℕ) [NeZero n] : WordPort (DSNetQ n) DSNetR :=
  WordPort.ofEquiv (DSNetQ.equivFin n) (WordPort.finDecoder n) DSNetR.equivUnit Decoder.unit

/-- Total binary word port for the full network interface `DSFullNetQ` / `DSFullNetR` of
`dsWordProtocol` over `List Bool` payloads (`dsNetPort n` beside `syncSigIdealNetPort n`). -/
abbrev dsFullNetPort (n : ℕ) [NeZero n] :
    WordPort (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) :=
  WordPort.sum (dsNetPort n) (syncSigIdealNetPort n)

/-- Statically routed network word port of `dsWordProtocol` over `List Bool` payloads
(`broadcastPartyPort n .bits` beside `dsFullNetPort n`). -/
abbrev dsRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) :=
  WordPort.sum (broadcastPartyPort n .bits) (dsFullNetPort n)

/-! ### Word-state protocol and pure transitions -/

/-- Joint state of `dsWordProtocol n sender t`, matching `Machine.comp`'s product state
`DSHybridState n (List Bool) × SyncSigWordState n` definitionally. -/
abbrev DSWordState (n : ℕ) : Type :=
  DSHybridState n (List Bool) × SyncSigWordState n

/-- Pure combined step of honest party `i` against `SyncSigWordState n`, mirroring
`stepHonestParty` with `SyncSigWordState.prevInbox` in place of `delivered (currentRound - 1)`. -/
@[expose] def stepHonestPartyWord {n : ℕ} (sender : Fin n) (t : ℕ) (i : Fin n)
    (stH : DSHybridState n (List Bool)) (stS : SyncSigWordState n) : DSWordState n :=
  let inbox := if stS.currentRound = 0 then ∅ else stS.prevInbox i
  let res := dsRoundCompute sender t i stS.currentRound inbox stH
  match res.2 with
  | some chains => (res.1, (stS.onInput sender (t + 1) i (.sendRound stS.currentRound chains)).2)
  | none => (res.1, stS)

/-- Pure routed-network transition of `corruptRouter C (fSyncSigWord n sender rounds).toProtocol`,
built from `UC.routedPure` and mirroring `SyncSigState.stepRouted`. -/
@[expose] def dsSyncSigStepRouted {n : ℕ} (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)))
    (stS : SyncSigWordState n) :
    RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool)) × SyncSigWordState n :=
  routedPure C (SyncSigWordState.onInput sender rounds)
    (SyncSigWordState.onBackdoor sender rounds) q stS

/-- Pure single-activation transition of `dsWordProtocol n sender t` for static corruption set `C`
on either the party port or the full network port. -/
@[expose] def dsWordStep {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) (st : DSWordState n) :
    protocolSpec n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) q × DSWordState n :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then (none, st)
    else match x with
      | .broadcast m => (none, (st.1.recordSenderInput sender i m, st.2))
      | .poll => ((st.1.decided t i).map .delivered, st)
  | .inr (.inl (.stepParty i)) =>
    (.inl .ack, if i ∈ C then st else stepHonestPartyWord sender t i st.1 st.2)
  | .inr (.inr subQ) =>
    let res := dsSyncSigStepRouted sender (t + 1) C subQ st.2
    (.inr res.1, (st.1, res.2))

/-- Word-state `n`-party Dolev–Strong broadcast protocol over `List Bool` payloads, reusing
`dsHybrid` verbatim over `(fSyncSigWord n sender (t + 1)).toProtocol`. -/
@[expose] def dsWordProtocol (n : ℕ) (sender : Fin n) (t : ℕ) :
    Protocol n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) :=
  compose (dsHybrid n sender t (List Bool)) (fSyncSigWord n sender (t + 1)).toProtocol

/-! ### Single-step equation, call budget, and execution equivalence -/

private theorem dsWordProtocol_init_eq {n : ℕ} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n)) :
    (dsWordProtocol n sender t κ C).init = pure (({}, { corrupt := C }) : DSWordState n) := by
  simp only [dsWordProtocol, compose, Machine.comp, hybridWrap, dsHybrid, corruptRouter,
    IdealFunctionality.toProtocol, fSyncSigWord, pure_bind]

/-- Every activation of `dsWordProtocol n sender t` evaluates deterministically to
`pure (dsWordStep sender t C q st)` with no remaining oracle calls or coin samples. -/
theorem dsWordProtocol_handle_eq_pure {n : ℕ} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) (st : DSWordState n) :
    ((dsWordProtocol n sender t κ C).handle q).run st = pure (dsWordStep sender t C q st) := by
  rcases st with ⟨stH, stS⟩
  let M := dsHybrid n sender t (List Bool) κ C
  let F := fSyncSigWord n sender (t + 1)
  let P := corruptRouter C (F.toProtocol κ C)
  let sS : P.State := stS
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | subQ
  · have hc : P.runFrom (liftParty ((M.handle (.inl (i, x))).run stH)) sS =
        pure (((dsWordStep sender t C (.inl (i, x)) (stH, stS)).1,
          (dsWordStep sender t C (.inl (i, x)) (stH, stS)).2.1),
          (dsWordStep sender t C (.inl (i, x)) (stH, stS)).2.2) := by
      dsimp only [M, dsHybrid, StateT.run, dsWordStep]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        rfl
      · cases x <;> simp only [hi, ↓reduceIte] <;> rfl
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (P.runFrom · sS) (hybridWrap_handle_inl M (i, x) stH)).trans hc)).trans
      (map_pure _ _)
  · let st' : DSWordState n :=
      if i ∈ C then (stH, stS) else stepHonestPartyWord sender t i stH stS
    have hrun : P.runFrom (liftParty ((M.handle (.inr (.stepParty i))).run stH)) sS =
        pure ((DSNetR.ack, st'.1), st'.2) := by
      dsimp only [M, dsHybrid, StateT.run, st']
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        rfl
      · simp only [hi, ↓reduceIte]
        have hqp (x : SyncSigIn n (List Bool)) (s : SyncSigWordState n) :
            P.runFrom (liftParty (ProbOracleComp.query (spec := partySpec n _ _) (i, x))) s =
              pure ((s.onInput sender (t + 1) i x).1, (s.onInput sender (t + 1) i x).2) :=
          (congrArg (P.runFrom · s) (liftParty_query i x)).trans
            (runFrom_corruptRouter_toProtocol_queryParty_pure F κ C hi x s _ rfl)
        refine (runFrom_liftParty_bind_of_pure P _ (hqp .readInbox stS)).trans ?_
        dsimp only [SyncSigWordState.onInput, stepHonestPartyWord]
        cases (dsRoundCompute sender t i stS.currentRound
            (if stS.currentRound = 0 then ∅ else stS.prevInbox i) stH).2 with
        | none => rfl
        | some chains =>
          exact runFrom_liftParty_bind_of_pure P _
            (hqp (.sendRound stS.currentRound chains) stS)
    have hmap := (congrArg (P.runFrom · sS) (hybridWrap_handle_inr_inl M (.stepParty i) stH)).trans
      ((Machine.runFrom_map P _ _ sS).trans
        ((congrArg (Prod.map (fun p : DSNetR × M.State =>
          ((Sum.inl p.1 : DSFullNetR n (List Bool)), p.2)) _root_.id <$> ·) hrun).trans
          (map_pure _ _)))
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hmap).trans (map_pure _ _)
  · have hq := (Machine.runFrom_query P (.inr subQ) sS).trans
      (F.corruptRouter_handle_inr_run_pure κ C
        (onIn := SyncSigWordState.onInput sender (t + 1))
        (onBack := SyncSigWordState.onBackdoor sender (t + 1))
        (fun _ _ _ => rfl) (fun _ _ => rfl) subQ stS)
    have hmap := (congrArg (P.runFrom · sS) (hybridWrap_handle_inr_inr M subQ stH)).trans
      ((Machine.runFrom_map P _ _ sS).trans
        ((congrArg (Prod.map (fun a => ((Sum.inr a : DSFullNetR n (List Bool)), stH))
          _root_.id <$> ·) hq).trans (map_pure _ _)))
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hmap).trans (map_pure _ _)

private theorem dsWordProtocol_lowerWith_handle {n : ℕ} (sender : Fin n) (t κ b : ℕ)
    (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool))
    (st : (dsWordProtocol n sender t κ C).State) :
    ProbOracleComp.lowerWith WordInterface.empty b
        (((dsWordProtocol n sender t κ C).handle q).run st) =
      pure (dsWordStep sender t C q st) :=
  (congrArg (ProbOracleComp.lowerWith WordInterface.empty b)
    (dsWordProtocol_handle_eq_pure sender t κ C q st)).trans (ProbOracleComp.lowerWith_pure ..)

/-- `dsWordProtocol` makes `0` external oracle calls and `0` private coin samples per activation. -/
theorem dsWordProtocol_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) :
    (dsWordProtocol n sender t).PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨?_, fun q st => ?_⟩
  · rw [dsWordProtocol_init_eq]
    exact .pure _ 0
  · exact (dsWordProtocol_handle_eq_pure sender t κ C q st).symm ▸ .pure _ 0

/-- Exact program-level UC execution equivalence between `dsWordProtocol n sender t` and
`dsProtocol n sender t (List Bool)` for every adversary, static corruption set, environment,
security parameter, and auxiliary word. -/
theorem exec_dsWordProtocol_eq {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (dsWordProtocol n sender t) A C Z κ z =
      exec (dsProtocol n sender t (List Bool)) A C Z κ z := by
  rw [exec_eq_exec_dummy, exec_eq_exec_dummy (dsProtocol n sender t (List Bool)),
    dsWordProtocol, dsProtocol, exec_compose_dummy, exec_compose_dummy,
    exec_fSyncSigWord_eq sender (t + 1)]

/-- Exact PMF-level UC execution equivalence between `dsWordProtocol n sender t` and
`dsProtocol n sender t (List Bool)`. -/
theorem eval_exec_dsWordProtocol_eq {n : ℕ} {AdvQ AdvR : Type} (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dsWordProtocol n sender t) A C Z κ z).eval =
      (exec (dsProtocol n sender t (List Bool)) A C Z κ z).eval :=
  congrArg ProbComp.eval (exec_dsWordProtocol_eq sender t A C Z κ z)

/-- Honest completeness of `dsWordProtocol`: with `C = ∅`, running `honestBroadcastEnv` with any
`List Bool` payload `m` against `dsWordProtocol` and `dummyAdversary` outputs `PMF.pure true`. -/
theorem eval_exec_dsWordProtocol_honest_complete {n : ℕ} (sender : Fin n) (t : ℕ)
    (m : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (dsWordProtocol n sender t) (dummyAdversary n _ _) ∅
      (honestBroadcastEnv n sender t (List Bool) m) κ z).eval = PMF.pure true :=
  (eval_exec_dsWordProtocol_eq sender t (dummyAdversary n _ _) ∅ _ κ z).trans
    (eval_exec_dolevStrong_honest_complete sender t m κ z)

/-! ### Potential-padded state encoding -/

/-- Framed binary encoding and total decoder of the local hybrid state `DSHybridState n (List Bool)`
of all parties. -/
dec_structure encDSHybridState dsHybridStateDecoder (n : ℕ) :
    DSHybridState n (List Bool) where
  senderInput : (Decoder.option Decoder.bits),
  nextRound : (Decoder.finFn n Decoder.nat),
  extracted : (Decoder.finFn n (sortedFinsetDecoder Decoder.bits))

private noncomputable def syncSigSubCert (n t : ℕ) [NeZero n] (sender : Fin n) :
    PPTCertificate (fSyncSigWord n sender (t + 1)).toProtocol WordInterface.empty
      (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)) :=
  (fSyncSigWord_exists_stepPolyBounded n sender (t + 1)).choose

private theorem syncSigSubCert_stepPolyBounded (n t : ℕ) [NeZero n] (sender : Fin n) :
    StepPolyBounded (syncSigSubCert n t sender) (n + 8) 1 :=
  (fSyncSigWord_exists_stepPolyBounded n sender (t + 1)).choose_spec

private noncomputable def encSyncSigSub (n t : ℕ) (sender : Fin n) :
    SyncSigWordState n ↪ List Bool :=
  letI : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  ((syncSigSubCert n t sender).codec 0 ∅).enc

private noncomputable def syncSigSubDecoder (n t : ℕ) (sender : Fin n) :
    Decoder (encSyncSigSub n t sender) :=
  letI : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  let cert := syncSigSubCert n t sender
  let p₀ : PPTParam n := ⟨0, 0, ∅⟩
  { decode := (cert.codec 0 ∅).decode
    decode_enc := (cert.codec 0 ∅).decode_enc
    computable :=
      (show ComputableInPolyTime (cert.codec 0 ∅).decode encBits (encSyncSigSub n t sender) from
        (cert.normalize.comp ((ComputableInPolyTime.const p₀).prod .id')).of_enc_eq
          fun _ => rfl).exists_degree }

private noncomputable abbrev encDSRaw (n t : ℕ) (sender : Fin n) : DSWordState n ↪ List Bool :=
  encProd (encDSHybridState n) (encSyncSigSub n t sender)

private noncomputable def dsRawDecoder (n t : ℕ) (sender : Fin n) :
    Decoder (encDSRaw n t sender) :=
  (dsHybridStateDecoder n).pair (syncSigSubDecoder n t sender)

/-- Total number of remaining active round steps (`0 .. t + 1`) across all `n` parties. -/
@[expose] def dsStepsLeft (n t : ℕ) (stH : DSHybridState n (List Bool)) : ℕ :=
  ∑ i : Fin n, ((t + 2) - stH.nextRound i)

/-- Per-step multiplicative amplification factor absorbed by `encDSWordState` whenever an honest
party advances `nextRound i` by `1` inside `stepHonestPartyWord`. Fixed in `(n, t)`. -/
@[expose] def dsStepFactor (n t : ℕ) : ℕ :=
  let b := (n + 8) * (2 * n + 2)
  (2 * b + 8) * (b + 1) + 2 * (n + 8) * (6 * n + 2 * t + 11) + 20

/-- Linear per-step growth coefficient of `encDSWordState` for fixed `(n, t)`. Exponential in
`n * (t + 2)` because `dsHybrid` is uncapped and each of the at most `n * (t + 2)` remaining
party-round steps reserves a factor of `dsStepFactor n t`; constant in `κ`, `replyBound`, request
length, and state length. -/
@[expose] def dsGrowthConst (n t : ℕ) : ℕ :=
  dsStepFactor n t ^ (n * (t + 2)) * (2 * (n + 8))

private noncomputable def dsPotential (n t : ℕ) (sender : Fin n) (st : DSWordState n) : ℕ :=
  (dsStepFactor n t ^ dsStepsLeft n t st.1 - 1) * (2 * (encDSRaw n t sender st).length + 1)

/-- Potential-padded binary state encoding of `DSWordState n` (noncomputable, not an executable Lean
function): frames the raw pair `(encDSHybridState n, encSyncSigSub)` (where the `SyncSigWordState n`
codec is extracted from `fSyncSigWord_exists_stepPolyBounded` at `⟨0, 0, ∅⟩`) followed by an
unframed unary padding tail raising the total bit length to
`dsStepFactor n t ^ stepsLeft * (2 * rawLen + 1)`. Shared with the companion word-state simulator
(`#1212`). -/
noncomputable def encDSWordState (n t : ℕ) (sender : Fin n) : DSWordState n ↪ List Bool where
  toFun st := encProd (encDSRaw n t sender) encUnary (st, dsPotential n t sender st)
  inj' _ _ h := congrArg Prod.fst ((encProd (encDSRaw n t sender) encUnary).injective h)

/-! ### Encoded-length and potential-growth bounds -/

private theorem dsStepFactor_pos (n t : ℕ) : 0 < dsStepFactor n t := by
  dsimp only [dsStepFactor]
  omega

private theorem length_encDSHybridState {n : ℕ} (stH : DSHybridState n (List Bool)) :
    (encDSHybridState n stH).length =
      2 * (encSilentOption encBits stH.senderInput).length +
      2 * (encFinFn n encNat stH.nextRound).length +
      (encFinFn n (encSortedFinset encBits) stH.extracted).length + 2 := by
  enc_len [encDSHybridState_apply, encDSHybridStateFields]

private theorem length_encDSWordState_eq {n t : ℕ} (sender : Fin n) (st : DSWordState n) :
    (encDSWordState n t sender st).length =
      dsStepFactor n t ^ dsStepsLeft n t st.1 *
        (4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + 3) :=
  by
  have hpow : 1 ≤ dsStepFactor n t ^ dsStepsLeft n t st.1 :=
    Nat.one_le_pow _ _ (dsStepFactor_pos ..)
  have hraw : 2 * (encDSRaw n t sender st).length + 1 =
      4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + 3 := by
    dsimp only [encDSRaw]
    enc_len
  change (encProd (encDSRaw n t sender) encUnary (st, dsPotential n t sender st)).length = _
  rw [length_encProd, encUnary_apply, List.length_replicate, dsPotential, hraw]
  set R := 4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + 3
  calc
    R + (dsStepFactor n t ^ dsStepsLeft n t st.1 - 1) * R
        = (1 + (dsStepFactor n t ^ dsStepsLeft n t st.1 - 1)) * R := by rw [Nat.add_mul, one_mul]
    _ = dsStepFactor n t ^ dsStepsLeft n t st.1 * R := by rw [Nat.add_sub_cancel' hpow]

private theorem rawLen_le_encDSWordState {n t : ℕ} (sender : Fin n) (st : DSWordState n) :
    4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + 3 ≤
      (encDSWordState n t sender st).length := by
  rw [length_encDSWordState_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (dsStepFactor_pos n t))

/-- Every encoded `DSWordState n` word is strictly nonempty (at least `3` bits). -/
theorem length_encDSWordState_pos {n t : ℕ} (sender : Fin n) (st : DSWordState n) :
    0 < (encDSWordState n t sender st).length :=
  lt_of_lt_of_le (by omega) (rawLen_le_encDSWordState sender st)

/-- At most `n * (t + 2)` active round steps remain in any hybrid state. -/
theorem dsStepsLeft_le (n t : ℕ) (stH : DSHybridState n (List Bool)) :
    dsStepsLeft n t stH ≤ n * (t + 2) := by
  calc
    dsStepsLeft n t stH ≤ ∑ _i : Fin n, (t + 2) :=
      Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = n * (t + 2) := by simp

private theorem dsStepsLeft_update_succ {n t r : ℕ} (stH : DSHybridState n (List Bool))
    (i : Fin n) (ext' : Fin n → Finset (List Bool))
    (hnr : stH.nextRound i = r) (hr : r ≤ t + 1) :
    dsStepsLeft n t stH =
      dsStepsLeft n t
        { stH with nextRound := Function.update stH.nextRound i (r + 1), extracted := ext' } + 1 :=
  by
  dsimp only [dsStepsLeft]
  rw [Finset.sum_congr rfl (fun j _ =>
      Function.apply_update (fun _ v => (t + 2) - v) stH.nextRound i (r + 1) j),
    Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
      (fun j => (t + 2) - stH.nextRound j), hnr]
  omega

private theorem length_encDSWordState_of_same_nextRound {n t δ : ℕ} (sender : Fin n)
    (st st' : DSWordState n) (hnr : st'.1.nextRound = st.1.nextRound)
    (hraw : 4 * (encDSHybridState n st'.1).length + 2 * (encSyncSigSub n t sender st'.2).length ≤
      4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + δ) :
    (encDSWordState n t sender st').length ≤
      (encDSWordState n t sender st).length + dsStepFactor n t ^ (n * (t + 2)) * δ := by
  have hs : dsStepsLeft n t st'.1 = dsStepsLeft n t st.1 := by simp only [dsStepsLeft, hnr]
  rw [length_encDSWordState_eq, length_encDSWordState_eq, hs]
  set k := dsStepFactor n t ^ dsStepsLeft n t st.1
  set r := 4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length + 3
  have h1 : k * (4 * (encDSHybridState n st'.1).length +
      2 * (encSyncSigSub n t sender st'.2).length + 3) ≤ k * (r + δ) :=
    Nat.mul_le_mul_left k (by omega)
  exact h1.trans ((Nat.mul_add k r δ).le.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right δ
      (Nat.pow_le_pow_right (dsStepFactor_pos n t) (dsStepsLeft_le n t st.1))) _))

private theorem length_encDSWordState_of_step {n t : ℕ} (sender : Fin n)
    (st st' : DSWordState n) (hs : dsStepsLeft n t st.1 = dsStepsLeft n t st'.1 + 1)
    (hraw : 4 * (encDSHybridState n st'.1).length + 2 * (encSyncSigSub n t sender st'.2).length +
        3 ≤ dsStepFactor n t *
          (4 * (encDSHybridState n st.1).length + 2 * (encSyncSigSub n t sender st.2).length +
            3)) :
    (encDSWordState n t sender st').length ≤ (encDSWordState n t sender st).length := by
  rw [length_encDSWordState_eq, length_encDSWordState_eq, hs, pow_succ, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hraw

private theorem syncSigSub_onInput_bounds {n t : ℕ} [NeZero n] (sender : Fin n)
    (i : Fin n) (x : SyncSigIn n (List Bool)) (s : SyncSigWordState n) :
    ((syncSigPartyPort n).reply (s.onInput sender (t + 1) i x).1).length ≤
        (encSyncSigSub n t sender s).length +
          (n + 8) * (((syncSigPartyPort n).query (i, x)).length + 1) ∧
      (encSyncSigSub n t sender (s.onInput sender (t + 1) i x).2).length ≤
        (encSyncSigSub n t sender s).length +
          (n + 8) * (((syncSigPartyPort n).query (i, x)).length + 1) := by
  have h := syncSigSubCert_stepPolyBounded n t sender ⟨0, 0, ∅⟩ (.inl (i, x)) s
    (s.onInput sender (t + 1) i x) (by
      dsimp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run]
      rw [ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _)
  rw [pow_one] at h
  exact h

private theorem syncSigSub_onBackdoor_bounds {n t : ℕ} [NeZero n] (sender : Fin n)
    (bq : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    ((syncSigBackPort n).reply (s.onBackdoor sender (t + 1) bq).1).length ≤
        (encSyncSigSub n t sender s).length +
          (n + 8) * (((syncSigBackPort n).query bq).length + 1) ∧
      (encSyncSigSub n t sender (s.onBackdoor sender (t + 1) bq).2).length ≤
        (encSyncSigSub n t sender s).length +
          (n + 8) * (((syncSigBackPort n).query bq).length + 1) := by
  have h := syncSigSubCert_stepPolyBounded n t sender ⟨0, 0, ∅⟩ (.inr bq) s
    (s.onBackdoor sender (t + 1) bq) (by
      dsimp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run]
      rw [ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _)
  rw [pow_one] at h
  exact h

private theorem length_extractNew_le {n : ℕ} (inbox : Finset (SyncSigChain n (List Bool)))
    (ext : Finset (List Bool)) :
    (encSortedFinset encBits (extractNew inbox ext)).length ≤
      (encSortedFinset encBits ext).length + (encChainSet n inbox).length := by
  have himg : (encSortedFinset encBits (inbox.image SyncSigChain.msg)).length ≤
      (encChainSet n inbox).length :=
    length_encSortedFinset_image_le _ _ (fun ch => by
      rw [encBits_apply, length_encSyncSigChain]
      omega) inbox
  exact (length_encSortedFinset_union_le encBits ext _).trans (Nat.add_le_add_left himg _)

private theorem length_relayNew_le {n : ℕ} (i : Fin n)
    (inbox : Finset (SyncSigChain n (List Bool))) (ext : Finset (List Bool)) :
    (encChainSet n (relayNew i inbox ext)).length ≤
      (2 * n + 2) * (encChainSet n inbox).length := by
  dsimp only [encChainSet, relayNew]
  rw [length_encSortedFinset, length_encSortedFinset, Finset.mul_sum]
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      (Finset.sum_le_sum fun ch _ => ?_))
  have h1 := length_encSyncSigChain (⟨ch.msg, ch.signers ++ [i]⟩ : SyncSigChain n (List Bool))
  have h2 := length_encSyncSigChain ch
  rw [length_encList_append_singleton, encFinEnum_fin_apply, encUnary_apply,
    List.length_replicate] at h1
  dsimp only at h1
  nlinarith [i.isLt]

private theorem length_hybrid_advance_le {n r g : ℕ} (stH : DSHybridState n (List Bool))
    (i : Fin n) (ext' : Finset (List Bool)) (hnr : stH.nextRound i = r)
    (hext : (encSortedFinset encBits ext').length ≤
      (encSortedFinset encBits (stH.extracted i)).length + g) :
    (encDSHybridState n { stH with
        nextRound := Function.update stH.nextRound i (r + 1)
        extracted := Function.update stH.extracted i ext' }).length ≤
      (encDSHybridState n stH).length + 4 + 2 * g := by
  have h1 := length_encFinFn_update_le encNat stH.nextRound i (r + 1) (growth := 1) (by
    rw [hnr]
    exact length_encNat_add_le r 1)
  have h2 := length_encFinFn_update_le (encSortedFinset encBits) stH.extracted i ext' hext
  rw [length_encDSHybridState, length_encDSHybridState]
  dsimp only
  omega

private theorem length_sendRound_sub_le {n t r : ℕ} [NeZero n] (sender i : Fin n)
    (hr : r ≤ t + 1) (chains : Finset (SyncSigChain n (List Bool))) (stS : SyncSigWordState n) :
    (encSyncSigSub n t sender (stS.onInput sender (t + 1) i (.sendRound r chains)).2).length ≤
      (encSyncSigSub n t sender stS).length +
        (n + 8) * ((encChainSet n chains).length + 2 * n + 2 * t + 6) := by
  have hq : ((syncSigPartyPort n).query (i, .sendRound r chains)).length ≤
      (encChainSet n chains).length + 2 * n + 2 * t + 5 := by
    have hrlen : (encNat r).length ≤ t + 1 := (length_encNat_le_self r).trans hr
    have hi : i.val < n := i.isLt
    change (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
      (i, some (r, chains))).length ≤ _
    enc_len [encFinEnum_fin_apply]
  exact (syncSigSub_onInput_bounds sender i (.sendRound r chains) stS).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (n + 8) (by omega)) _)

private theorem length_prevInbox_le {n t : ℕ} [NeZero n] (sender i : Fin n)
    (stS : SyncSigWordState n) (hr0 : stS.currentRound ≠ 0) :
    (encChainSet n (stS.prevInbox i)).length ≤
      (encSyncSigSub n t sender stS).length + (n + 8) * (2 * n + 2) := by
  have hq : ((syncSigPartyPort n).query (i, .readInbox)).length ≤ 2 * n + 1 := by
    have hi : i.val < n := i.isLt
    change (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
      (i, none)).length ≤ _
    enc_len [encFinEnum_fin_apply]
  have hb := (syncSigSub_onInput_bounds (t := t) sender i .readInbox stS).1
  dsimp only [SyncSigWordState.onInput] at hb
  rw [ite_eq_right hr0, length_syncSigPartyPort_reply] at hb
  dsimp only at hb
  have hmul : (n + 8) * (((syncSigPartyPort n).query (i, .readInbox)).length + 1) ≤
      (n + 8) * (2 * n + 2) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem stepFactor_absorbs {n t lH lS : ℕ} :
    (20 + 8 * (n + 8)) * lH + 2 * lS + (2 * (n + 8) * (6 * n + 2 * t + 11) + 19) ≤
        dsStepFactor n t * (4 * lH + 2 * lS + 3) ∧
      4 * lH + (2 * ((n + 8) * (2 * n + 2)) + 10) * lS +
          ((2 * ((n + 8) * (2 * n + 2)) + 8) * ((n + 8) * (2 * n + 2)) +
            2 * (n + 8) * (2 * n + 2 * t + 6) + 19) ≤
        dsStepFactor n t * (4 * lH + 2 * lS + 3) := by
  set b := (n + 8) * (2 * n + 2)
  set K := dsStepFactor n t
  have hK : K = (2 * b + 8) * (b + 1) + 2 * (n + 8) * (6 * n + 2 * t + 11) + 20 := rfl
  have h1 : 20 + 8 * (n + 8) ≤ K := by
    have : 8 * (n + 8) ≤ 2 * (n + 8) * (6 * n + 2 * t + 11) := by nlinarith
    omega
  have h2 : 2 * b + 10 ≤ K := by
    have : 2 * b + 8 ≤ (2 * b + 8) * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
    omega
  have h3 : (2 * b + 8) * b + 2 * (n + 8) * (2 * n + 2 * t + 6) + 19 ≤ K := by
    have ha : (2 * b + 8) * b ≤ (2 * b + 8) * (b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ b)
    have hb : 2 * (n + 8) * (2 * n + 2 * t + 6) ≤ 2 * (n + 8) * (6 * n + 2 * t + 11) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 2 * (n + 8) * (6 * n + 2 * t + 11) + 19 ≤ K := by omega
  have hsum : K * lH + K * lS + K ≤ K * (4 * lH + 2 * lS + 3) := by
    calc
      K * lH + K * lS + K = K * (lH + lS + 1) := by ring
      _ ≤ K * (4 * lH + 2 * lS + 3) := Nat.mul_le_mul_left K (by omega)
  exact ⟨(by nlinarith : _ ≤ K * lH + K * lS + K).trans hsum,
    (by nlinarith : _ ≤ K * lH + K * lS + K).trans hsum⟩

private theorem length_encChainSet_origin_le {n : ℕ} (i : Fin n) (m : List Bool) :
    (encChainSet n ({⟨m, [i]⟩} : Finset (SyncSigChain n (List Bool)))).length ≤
      4 * m.length + 4 * n + 5 := by
  have hi : i.val < n := i.isLt
  rw [encChainSet, length_encSortedFinset, Finset.sum_singleton, length_encSyncSigChain]
  enc_len [encFinEnum_fin_apply]

private theorem length_stepHonest_round0_le {n t : ℕ} [NeZero n] (sender i : Fin n)
    (stH : DSHybridState n (List Bool)) (stS : SyncSigWordState n)
    (hr0 : stS.currentRound = 0) (hnr : stH.nextRound i = 0) :
    (encDSWordState n t sender (stepHonestPartyWord sender t i stH stS)).length ≤
      (encDSWordState n t sender (stH, stS)).length := by
  have habs := (stepFactor_absorbs (n := n) (t := t)
    (lH := (encDSHybridState n stH).length) (lS := (encSyncSigSub n t sender stS).length)).1
  by_cases his : i = sender
  · subst his
    cases hinp : stH.senderInput with
    | none => simp [stepHonestPartyWord, dsRoundCompute, hr0, hnr, hinp]
    | some m =>
      simp only [stepHonestPartyWord, dsRoundCompute, hr0, hnr, hinp, ne_eq, not_true_eq_false,
        Nat.not_lt_zero, or_self, ↓reduceIte]
      have hm : m.length + 1 ≤ (encDSHybridState n stH).length := by
        rw [length_encDSHybridState, hinp]
        enc_len
      have hH := length_hybrid_advance_le stH i (insert m (stH.extracted i)) hnr
        (length_encSortedFinset_insert_le encBits m _)
      have hch := length_encChainSet_origin_le i m
      have hS := length_sendRound_sub_le (t := t) i i (Nat.zero_le _) {⟨m, [i]⟩} stS
      refine length_encDSWordState_of_step i (stH, stS) _
        (dsStepsLeft_update_succ stH i (Function.update stH.extracted i
          (insert m (stH.extracted i))) hnr (Nat.zero_le _)) ?_
      dsimp only at hH hS ⊢
      rw [encBits_apply, hinp, Nat.zero_add] at hH
      nlinarith
  · simp only [stepHonestPartyWord, dsRoundCompute, hr0, hnr, his, ne_eq, not_true_eq_false,
      Nat.not_lt_zero, or_self, ↓reduceIte]
    have hH := length_hybrid_advance_le (g := 0) stH i (stH.extracted i) hnr le_rfl
    rw [Function.update_eq_self] at hH
    have hS := length_sendRound_sub_le (t := t) sender i (Nat.zero_le _) ∅ stS
    rw [encChainSet, length_encSortedFinset_empty] at hS
    refine length_encDSWordState_of_step sender (stH, stS) _
      (dsStepsLeft_update_succ stH i stH.extracted hnr (Nat.zero_le _)) ?_
    dsimp only at hH hS ⊢
    nlinarith

/-- Every `stepHonestPartyWord` activation has zero additive growth under `encDSWordState` on all
states (including unreachable states and states with `stS.corrupt ≠ C`). -/
theorem length_stepHonestPartyWord_le {n t : ℕ} (sender i : Fin n) (st : DSWordState n) :
    (encDSWordState n t sender (stepHonestPartyWord sender t i st.1 st.2)).length ≤
      (encDSWordState n t sender st).length := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  rcases st with ⟨stH, stS⟩
  by_cases hnoop : stH.nextRound i ≠ stS.currentRound ∨ t + 1 < stS.currentRound
  · simp [stepHonestPartyWord, dsRoundCompute, hnoop]
  push Not at hnoop
  obtain ⟨hnr, hrle⟩ := hnoop
  by_cases hr0 : stS.currentRound = 0
  · exact length_stepHonest_round0_le sender i stH stS hr0 (hnr.trans hr0)
  set b := (n + 8) * (2 * n + 2)
  set inb := stS.prevInbox i with hinb_def
  have habs := (stepFactor_absorbs (n := n) (t := t)
    (lH := (encDSHybridState n stH).length) (lS := (encSyncSigSub n t sender stS).length)).2
  rw [show (n + 8) * (2 * n + 2) = b from rfl] at habs
  have hinb : (encChainSet n inb).length ≤ (encSyncSigSub n t sender stS).length + b :=
    length_prevInbox_le (t := t) sender i stS hr0
  have hH := length_hybrid_advance_le stH i (extractNew inb (stH.extracted i)) hnr
    (length_extractNew_le _ _)
  have hbinb := Nat.mul_le_mul_left (2 * b + 8) hinb
  by_cases hrlt : stS.currentRound < t + 1
  · simp only [stepHonestPartyWord, dsRoundCompute, hnr, hr0, hrlt, ne_eq, not_true_eq_false,
      Nat.not_lt.mpr hrle, or_self, ↓reduceIte, ← hinb_def]
    have hrel := Nat.mul_le_mul_left (n + 8) (length_relayNew_le i inb (stH.extracted i))
    rw [← Nat.mul_assoc, show (n + 8) * (2 * n + 2) = b from rfl] at hrel
    have hS := length_sendRound_sub_le (t := t) sender i hrle
      (relayNew i inb (stH.extracted i)) stS
    refine length_encDSWordState_of_step sender (stH, stS) _
      (dsStepsLeft_update_succ stH i (Function.update stH.extracted i
        (extractNew inb (stH.extracted i))) hnr hrle) ?_
    dsimp only at hH hS ⊢
    nlinarith
  · have hreq : stS.currentRound = t + 1 := by omega
    simp only [stepHonestPartyWord, dsRoundCompute, hnr, hr0, hrlt, ne_eq, not_true_eq_false,
      Nat.not_lt.mpr hrle, or_self, ↓reduceIte, ← hinb_def]
    rw [hreq, show t + 1 + 1 = t + 2 from rfl] at hH
    refine length_encDSWordState_of_step sender (stH, stS) _
      (dsStepsLeft_update_succ stH i (Function.update stH.extracted i
        (extractNew inb (stH.extracted i))) (hnr.trans hreq) le_rfl) ?_
    dsimp only at hH ⊢
    nlinarith

/-- Overwriting `senderInput` with `some m` grows `encDSHybridState` by at most
`2 * (m.length + 1)` bits. -/
theorem length_dsHybrid_setSenderInput_le {n : ℕ} (stH : DSHybridState n (List Bool))
    (m : List Bool) :
    (encDSHybridState n { stH with senderInput := some m }).length ≤
      (encDSHybridState n stH).length + 2 * (m.length + 1) := by
  rw [length_encDSHybridState, length_encDSHybridState]
  dsimp only
  enc_len

/-- Overwriting `senderInput` with `some m` grows `encDSWordState` by at most
`dsGrowthConst n t * (m.length + 1)` bits. -/
theorem length_dsWordState_setSenderInput_le {n t : ℕ} (sender : Fin n) (st : DSWordState n)
    (m : List Bool) :
    (encDSWordState n t sender ({ st.1 with senderInput := some m }, st.2)).length ≤
      (encDSWordState n t sender st).length + dsGrowthConst n t * (m.length + 1) := by
  have hH := length_dsHybrid_setSenderInput_le st.1 m
  refine (length_encDSWordState_of_same_nextRound (δ := 8 * (m.length + 1)) sender st
    ({ st.1 with senderInput := some m }, st.2) rfl (by
      dsimp only at hH ⊢
      omega)).trans (Nat.add_le_add_left ?_ _)
  rw [dsGrowthConst, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

/-- The encoded decision of party `i` fits inside `encDSHybridState`. -/
theorem length_dsHybrid_decided_le {n : ℕ} (t : ℕ) (stH : DSHybridState n (List Bool))
    (i : Fin n) :
    (encSilentOption encBits ((stH.decided t i).getD none)).length ≤
      (encDSHybridState n stH).length := by
  rcases hd : stH.decided t i with _ | (_ | m)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · have hm : m ∈ stH.extracted i :=
      decideSingleton_eq_some_iff.mp ((decided_eq_some_iff t stH i).mp hd).2 ▸
        Finset.mem_singleton_self m
    have hsing : 2 * m.length + 1 ≤ (encSortedFinset encBits (stH.extracted i)).length := by
      rw [length_encSortedFinset]
      simpa only [encBits_apply] using Finset.single_le_sum
        (f := fun x : List Bool => 2 * (encBits x).length + 1)
        (fun _ _ => Nat.zero_le _) hm
    have hent := length_encFinFn_entry_le (encSortedFinset encBits) stH.extracted i
    rw [length_encDSHybridState]
    dsimp only [Option.getD_some]
    enc_len

/-- The encoded decision of party `i` (plus one framing bit) fits inside `encDSWordState`. -/
theorem length_dsWordState_decided_le {n t : ℕ} (sender : Fin n) (st : DSWordState n) (i : Fin n) :
    (encSilentOption encBits ((st.1.decided t i).getD none)).length + 1 ≤
      (encDSWordState n t sender st).length := by
  have h := length_dsHybrid_decided_le t st.1 i
  exact le_trans (by omega) (rawLen_le_encDSWordState sender st)

/-- Reply-length and amortized state-growth bounds for `dsSyncSigStepRouted` under
`encDSWordState`. The `+ 2` slack on the reply absorbs up to two enclosing `WordPort.sum` tag bits
(`dsFullNetPort` and `dsRoutedNetPort`). -/
theorem length_dsSyncSigStepRouted_le {n t : ℕ} [NeZero n] (sender : Fin n) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)))
    (st : DSWordState n) :
    ((syncSigIdealNetPort n).reply (dsSyncSigStepRouted sender (t + 1) C subQ st.2).1).length + 2 ≤
        (encDSWordState n t sender st).length +
          (n + 8) * (((syncSigIdealNetPort n).query subQ).length + 1) ∧
      (encDSWordState n t sender
          (st.1, (dsSyncSigStepRouted sender (t + 1) C subQ st.2).2)).length ≤
        (encDSWordState n t sender st).length +
          dsGrowthConst n t * (((syncSigIdealNetPort n).query subQ).length + 1) := by
  have hraw := rawLen_le_encDSWordState (t := t) sender st
  have hstate {s' : SyncSigWordState n}
      (hs' : (encSyncSigSub n t sender s').length ≤ (encSyncSigSub n t sender st.2).length +
        (n + 8) * (((syncSigIdealNetPort n).query subQ).length + 1)) :
      (encDSWordState n t sender (st.1, s')).length ≤ (encDSWordState n t sender st).length +
        dsGrowthConst n t * (((syncSigIdealNetPort n).query subQ).length + 1) := by
    refine (length_encDSWordState_of_same_nextRound
      (δ := 2 * (n + 8) * (((syncSigIdealNetPort n).query subQ).length + 1)) sender st (st.1, s')
      rfl ?_).trans_eq ?_
    · dsimp only
      rw [Nat.mul_assoc 2]
      omega
    · rw [dsGrowthConst]
      ring
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [dsSyncSigStepRouted]
    rw [routedPure_inl]
    have hq : ((syncSigPartyPort n).query (i, x)).length ≤
        ((syncSigIdealNetPort n).query (.inl (i, x))).length := by
      change _ ≤ (encSum (syncSigPartyPort n).query (syncSigBackPort n).query (.inl (i, x))).length
      enc_len
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      obtain ⟨hr, hs⟩ := syncSigSub_onInput_bounds (t := t) sender i x st.2
      have hmul := Nat.mul_le_mul_left (n + 8) (Nat.add_le_add_right hq 1)
      have hrep : ((syncSigIdealNetPort n).reply
          (.inl (st.2.onInput sender (t + 1) i x).1)).length =
          ((syncSigPartyPort n).reply (st.2.onInput sender (t + 1) i x).1).length + 1 := rfl
      exact ⟨by omega, hstate (hs.trans (Nat.add_le_add_left hmul _))⟩
    · simp only [hi, ↓reduceIte]
      have hrep : ((syncSigIdealNetPort n).reply (.inl none)).length = 1 := rfl
      exact ⟨by omega, Nat.le_add_right _ _⟩
  · dsimp only [dsSyncSigStepRouted]
    rw [routedPure_inr]
    have hq : ((syncSigBackPort n).query bq).length ≤
        ((syncSigIdealNetPort n).query (.inr bq)).length := by
      change _ ≤ (encSum (syncSigPartyPort n).query (syncSigBackPort n).query (.inr bq)).length
      enc_len
    obtain ⟨hr, hs⟩ := syncSigSub_onBackdoor_bounds (t := t) sender bq st.2
    have hmul := Nat.mul_le_mul_left (n + 8) (Nat.add_le_add_right hq 1)
    have hrep : ((syncSigIdealNetPort n).reply
        (.inr (st.2.onBackdoor sender (t + 1) bq).1)).length =
        ((syncSigBackPort n).reply (st.2.onBackdoor sender (t + 1) bq).1).length + 1 := rfl
    dsimp only
    exact ⟨by omega, hstate (hs.trans (Nat.add_le_add_left hmul _))⟩

private theorem length_dsWordStep_le {n t : ℕ} [NeZero n] (sender : Fin n) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) (st : DSWordState n) :
    let iE := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
    (iE.reply q (dsWordStep sender t C q st).1).length ≤
        (encDSWordState n t sender st).length + dsGrowthConst n t * ((iE.request q).length + 1) ∧
      (encDSWordState n t sender (dsWordStep sender t C q st).2).length ≤
        (encDSWordState n t sender st).length + dsGrowthConst n t * ((iE.request q).length + 1) :=
  by
  have hraw := rawLen_le_encDSWordState (t := t) sender st
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | subQ
  · dsimp only [dsWordStep, WordInterface.protocol, WordInterface.sum, WordInterface.net]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    · simp only [hi, ↓reduceIte]
      cases x with
      | broadcast m =>
        refine ⟨Nat.zero_le _, ?_⟩
        dsimp only [DSHybridState.recordSenderInput]
        split_ifs
        · have hq : m.length ≤ ((broadcastPartyPort n .bits).query (i, .broadcast m)).length := by
            change _ ≤ (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (i, some m)).length
            enc_len
          exact (length_dsWordState_setSenderInput_le sender st m).trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq 1)) _)
        · exact Nat.le_add_right _ _
      | poll =>
        refine ⟨?_, Nat.le_add_right _ _⟩
        have hd := length_dsWordState_decided_le (t := t) sender st i
        have hrep : ((broadcastPartyPort n .bits).reply
            ((st.1.decided t i).map .delivered)).length ≤
            (encSilentOption encBits ((st.1.decided t i).getD none)).length + 1 := by
          cases st.1.decided t i with
          | none => exact Nat.zero_le _
          | some out => exact le_rfl
        exact (hrep.trans hd).trans (Nat.le_add_right _ _)
  · dsimp only [dsWordStep, WordInterface.protocol, WordInterface.sum, WordInterface.net]
    have hack : ((dsFullNetPort n).reply (.inl .ack)).length = 1 := rfl
    refine ⟨by omega, ?_⟩
    split_ifs
    · exact Nat.le_add_right _ _
    · exact (length_stepHonestPartyWord_le sender i st).trans (Nat.le_add_right _ _)
  · dsimp only [dsWordStep, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      Sum.elim_inr]
    obtain ⟨hr, hs⟩ := length_dsSyncSigStepRouted_le (t := t) sender C subQ st
    have hq : ((syncSigIdealNetPort n).query subQ).length ≤
        ((dsFullNetPort n).query (.inr subQ)).length := Nat.le_succ _
    have hrep : ((dsFullNetPort n).reply
        (.inr (dsSyncSigStepRouted sender (t + 1) C subQ st.2).1)).length =
        ((syncSigIdealNetPort n).reply
          (dsSyncSigStepRouted sender (t + 1) C subQ st.2).1).length + 1 := rfl
    have hc : n + 8 ≤ dsGrowthConst n t := by
      have hp : 1 ≤ dsStepFactor n t ^ (n * (t + 2)) := Nat.one_le_pow _ _ (dsStepFactor_pos n t)
      rw [dsGrowthConst]
      exact (show n + 8 ≤ 2 * (n + 8) by omega).trans (Nat.le_mul_of_pos_left _ hp)
    exact ⟨by
      have := Nat.mul_le_mul hc (Nat.add_le_add_right hq 1)
      omega,
      hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq 1)) _)⟩

/-! ### Polynomial-time padding and total state decoder -/

private theorem computable_dsStepsLeft (n t : ℕ) :
    ComputableInPolyTime (dsStepsLeft n t) (encDSHybridState n) encUnary := by
  have hsub := ComputableInPolyTime.binary_boundedTable (fun r => (t + 2) - r) (t + 2)
  have hsum := ComputableInPolyTime.unary_sum.comp <|
    ComputableInPolyTime.mapConst (List.finRange n)
      (f := fun (stH : DSHybridState n (List Bool)) i =>
        if stH.nextRound i ≤ t + 2 then (t + 2) - stH.nextRound i else 0)
      fun i _ => hsub.comp ((ComputableInPolyTime.finFn_apply encNat i).comp (by realize_ppt))
  refine hsum.of_enc_eq fun stH => congrArg encUnary ?_
  rw [dsStepsLeft, ← List.sum_ofFn, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  split_ifs <;> omega

private theorem computable_dsPotential (n t : ℕ) (sender : Fin n) :
    ComputableInPolyTime (dsPotential n t sender) (encDSRaw n t sender) encUnary := by
  let E := encDSRaw n t sender
  have hsteps : ComputableInPolyTime (fun st : DSWordState n => dsStepsLeft n t st.1) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((computable_dsStepsLeft n t).comp (.fst _ _))
  have htab := (ComputableInPolyTime.binary_boundedTable (fun s => dsStepFactor n t ^ s - 1)
    (n * (t + 2))).comp hsteps
  have _ : ComputableInPolyTime
      (fun st : DSWordState n => dsStepFactor n t ^ dsStepsLeft n t st.1 - 1) E encUnary :=
    htab.of_enc_eq fun st => by simp [Function.comp_apply, dsStepsLeft_le n t st.1]
  have _ := ComputableInPolyTime.encoding_length E
  realize_ppt [dsPotential]

private theorem computable_dsWordState_pad (n t : ℕ) (sender : Fin n) :
    ComputableInPolyTime (id : DSWordState n → DSWordState n)
      (encDSRaw n t sender) (encDSWordState n t sender) :=
  (ComputableInPolyTime.id'.prod (computable_dsPotential n t sender)).of_enc_eq fun _ => rfl

private theorem computable_dsWordState_unpad (n t : ℕ) (sender : Fin n) :
    ComputableInPolyTime (id : DSWordState n → DSWordState n)
      (encDSWordState n t sender) (encDSRaw n t sender) :=
  (ComputableInPolyTime.fst (encDSRaw n t sender) encUnary).comp
    (ComputableInPolyTime.of_eq
      (f := fun st : DSWordState n => (st, dsPotential n t sender st)) fun _ => rfl)

/-- Total polynomial-time decoder for `encDSWordState n t sender` (noncomputable, matching
`encDSWordState`; its `computable` field certifies a uniform deterministic polynomial-time
multi-tape Turing machine). -/
noncomputable def dsWordStateDecoder (n t : ℕ) (sender : Fin n) :
    Decoder (encDSWordState n t sender) :=
  let dPair := (dsRawDecoder n t sender).pair Decoder.unary
  { decode := fun w => (dPair.decode w).1
    decode_enc := fun st => congrArg Prod.fst (dPair.decode_enc (st, dsPotential n t sender st))
    computable := ((computable_dsWordState_pad n t sender).comp
      ((ComputableInPolyTime.fst _ _).comp dPair.computableInPolyTime)).exists_degree }

/-! ### Polynomial-time transitions and projections -/

private theorem computable_syncSigSub_branch {n t : ℕ} [NeZero n] (sender : Fin n)
    {Q R : Type} (port : WordPort Q R)
    (ch : (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)).Channel)
    (step : Q × SyncSigWordState n → R × SyncSigWordState n)
    (hstep : ∀ q s,
      wordHandle (fSyncSigWord n sender (t + 1)).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n))
        (syncSigSubCert n t sender).codec ⟨0, 0, ∅⟩ (ch, port.query q)
        (encSyncSigSub n t sender s) =
        pure (port.reply (step (q, s)).1, encSyncSigSub n t sender (step (q, s)).2)) :
    ComputableInPolyTime step (encProd port.query (encSyncSigSub n t sender))
      (encProd port.reply (encSyncSigSub n t sender)) := by
  let iP := WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)
  let eS := encSyncSigSub n t sender
  let p₀ : PPTParam n := ⟨0, 0, ∅⟩
  have _ := (ComputableInPolyTime.fst port.query eS).encoding_comp
  have _ := (ComputableInPolyTime.snd port.query eS).encoding_comp
  have hprep : ComputableInPolyTime
      (fun x : Q × SyncSigWordState n => (p₀, (ch, port.query x.1), eS x.2))
      (encProd port.query eS) (encHandlerCall (encPPTParam n) (encFinite iP.Channel) encBits) := by
    unfold encHandlerCall
    realize_ppt
  have hppt : IsPPTOn (encProd port.query eS) (encProd encBits encBits)
      (fun x => pure (port.reply (step x).1, eS (step x).2)) :=
    isPPTOn_iff_isOraclePPTOn_empty.mpr <|
      ((syncSigSubCert n t sender).handle.preprocess hprep).congr fun ⟨q, s⟩ _ _ _ => by
        dsimp only [Function.comp_apply, p₀, eS]
        rw [hstep q s, ProbOracleComp.sample_pure]
        rfl
  exact (computable_of_isPPTOn_pure hppt).of_enc_eq fun _ => rfl

private theorem syncSigSub_decode_enc {n t : ℕ} [NeZero n] (sender : Fin n)
    (s : SyncSigWordState n) :
    ((syncSigSubCert n t sender).codec 0 ∅).decode (encSyncSigSub n t sender s) = s :=
  ((syncSigSubCert n t sender).codec 0 ∅).decode_enc s

private theorem computable_syncSigSub_onInput {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun p : (Fin n × SyncSigIn n (List Bool)) × SyncSigWordState n =>
        p.2.onInput sender (t + 1) p.1.1 p.1.2)
      (encProd (syncSigPartyPort n).query (encSyncSigSub n t sender))
      (encProd (syncSigPartyPort n).reply (encSyncSigSub n t sender)) :=
  computable_syncSigSub_branch sender (syncSigPartyPort n) (.inl ()) _ fun ⟨i, x⟩ s => by
    simp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      (syncSigPartyPort n).queryDecoder.decode_enc, syncSigSub_decode_enc,
      IdealFunctionality.toProtocol, fSyncSigWord, StateT.run, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith_pure, map_pure]
    rfl

private theorem computable_syncSigSub_onBackdoor {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun p : SyncSigBackQ n (List Bool) × SyncSigWordState n =>
        p.2.onBackdoor sender (t + 1) p.1)
      (encProd (syncSigBackPort n).query (encSyncSigSub n t sender))
      (encProd (syncSigBackPort n).reply (encSyncSigSub n t sender)) :=
  computable_syncSigSub_branch sender (syncSigBackPort n) (.inr ()) _ fun bq s => by
    simp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      (syncSigBackPort n).queryDecoder.decode_enc, syncSigSub_decode_enc,
      IdealFunctionality.toProtocol, fSyncSigWord, StateT.run, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith_pure, map_pure]
    rfl

private theorem computable_syncSigSub_readInbox {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun p : Fin n × SyncSigWordState n =>
        (p.2.currentRound, if p.2.currentRound = 0 then ∅ else p.2.prevInbox p.1))
      (encProd (encFinEnum (Fin n)) (encSyncSigSub n t sender))
      (encProd encNat (encChainSet n)) := by
  let eS := encSyncSigSub n t sender
  let ePair := encProd encNat (encChainSet n)
  have hcall : ComputableInPolyTime
      (fun p : Fin n × SyncSigWordState n =>
        (p.2.onInput sender (t + 1) p.1 .readInbox).1)
      (encProd (encFinEnum (Fin n)) eS) (syncSigPartyPort n).reply :=
    (ComputableInPolyTime.fst _ _).comp <| (computable_syncSigSub_onInput sender).comp
      (((ComputableInPolyTime.fst (encFinEnum (Fin n)) eS).prod
        (ComputableInPolyTime.const (encOut := (syncSigInPort n).query) .readInbox)).prod
        (.snd _ _))
  have hopt : ComputableInPolyTime
      (fun r : Option (SyncSigOut n (List Bool)) => r.map (syncSigOutEquiv n))
      (syncSigPartyPort n).reply (encSilentOption (encSilentOption ePair)) :=
    .of_eq fun r => by cases r <;> rfl
  have hget : ComputableInPolyTime
      (fun o : Option (Option (ℕ × Finset (SyncSigChain n (List Bool)))) =>
        (o.getD none).getD (0, ∅))
      (encSilentOption (encSilentOption ePair)) ePair := by realize_ppt
  exact ((hget.comp hopt).comp hcall).of_enc_eq fun _ => rfl

private theorem computable_decideSingleton :
    ComputableInPolyTime (decideSingleton (M := List Bool))
      (encSortedFinset encBits) (encSilentOption encBits) := by
  have h : ComputableInPolyTime
      (fun s : Finset (List Bool) =>
        if (sortedFinsetList encBits s).tail.isEmpty then (sortedFinsetList encBits s).head?
        else none)
      (encSortedFinset encBits) (encSilentOption encBits) := by realize_ppt
  refine h.of_enc_eq fun s => congrArg (encSilentOption encBits) ?_
  have hnodup : (sortedFinsetList encBits s : Multiset (List Bool)).Nodup :=
    Multiset.coe_nodup.mpr (nodup_sortedFinsetList encBits s)
  have hval : s = ⟨↑(sortedFinsetList encBits s), hnodup⟩ :=
    Finset.ext fun m => by simp [mem_sortedFinsetList]
  conv_lhs => rw [hval]
  generalize sortedFinsetList encBits s = l at hnodup ⊢
  rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> rfl

private theorem computable_extractNew (n : ℕ) :
    ComputableInPolyTime
      (fun p : Finset (SyncSigChain n (List Bool)) × Finset (List Bool) => extractNew p.1 p.2)
      (encProd (encChainSet n) (encSortedFinset encBits)) (encSortedFinset encBits) := by
  have hmsg : ComputableInPolyTime
      (fun q : (Finset (SyncSigChain n (List Bool)) × Finset (List Bool)) ×
          SyncSigChain n (List Bool) => q.2.msg)
      (encProd (encProd (encChainSet n) (encSortedFinset encBits)) (encSyncSigChain n)) encBits :=
    (ComputableInPolyTime.fst encBits (encList (encFinEnum (Fin n)))).comp
      ((ComputableInPolyTime.snd _ (encSyncSigChain n)).of_enc_eq fun _ => rfl)
  have _ := computable_sortedFinset_image (f := fun _ (ch : SyncSigChain n (List Bool)) => ch.msg)
    (.fst (encChainSet n) (encSortedFinset encBits)) hmsg
  realize_ppt [extractNew]

private theorem computable_relayNew (n : ℕ) :
    ComputableInPolyTime
      (fun p : (Fin n × Finset (SyncSigChain n (List Bool))) × Finset (List Bool) =>
        relayNew p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinEnum (Fin n)) (encChainSet n)) (encSortedFinset encBits))
      (encChainSet n) := by
  let E := encProd (encProd (encFinEnum (Fin n)) (encChainSet n)) (encSortedFinset encBits)
  let A := (Fin n × Finset (SyncSigChain n (List Bool))) × Finset (List Bool)
  have hch : ComputableInPolyTime (fun q : A × SyncSigChain n (List Bool) => (q.2.msg, q.2.signers))
      (encProd E (encSyncSigChain n)) (encProd encBits (encList (encFinEnum (Fin n)))) :=
    (ComputableInPolyTime.snd E (encSyncSigChain n)).of_enc_eq fun _ => rfl
  have _ := hch.fst'
  have hfilt := computable_sortedFinset_filter
    (p := fun (p : A) (ch : SyncSigChain n (List Bool)) => !decide (ch.msg ∈ p.2))
    ((ComputableInPolyTime.fst _ (encSortedFinset encBits)).snd') (by realize_ppt)
  have happ : ComputableInPolyTime (fun q : A × SyncSigChain n (List Bool) =>
      (⟨q.2.msg, q.2.signers ++ [q.1.1.1]⟩ : SyncSigChain n (List Bool)))
      (encProd E (encSyncSigChain n)) (encSyncSigChain n) :=
    (hch.fst'.prod (hch.snd'.listAppend' (by realize_ppt))).of_enc_eq fun _ => rfl
  exact (computable_sortedFinset_image
    (f := fun (p : A) (ch : SyncSigChain n (List Bool)) =>
      (⟨ch.msg, ch.signers ++ [p.1.1]⟩ : SyncSigChain n (List Bool)))
    hfilt happ).of_enc_eq fun _ =>
    congrArg _ (by simp only [relayNew, Bool.not_eq_true', decide_eq_false_iff_not])

private abbrev RoundArg (n : ℕ) : Type :=
  (Fin n × (ℕ × Finset (SyncSigChain n (List Bool)))) × DSHybridState n (List Bool)

private abbrev encRoundArg (n : ℕ) : RoundArg n ↪ List Bool :=
  encProd (encProd (encFinEnum (Fin n)) (encProd encNat (encChainSet n))) (encDSHybridState n)

private theorem computable_dsRoundCompute {n : ℕ} (sender : Fin n) (t : ℕ) :
    ComputableInPolyTime
      (fun p : RoundArg n => dsRoundCompute sender t p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encRoundArg n) (encProd (encDSHybridState n) (encSilentOption (encChainSet n))) := by
  let E := encRoundArg n
  let R := encProd (encDSHybridState n) (encSilentOption (encChainSet n))
  have hf := ComputableInPolyTime.fst
    (encProd (encFinEnum (Fin n)) (encProd encNat (encChainSet n))) (encDSHybridState n)
  have _ : ComputableInPolyTime (fun p : RoundArg n => p.2.nextRound p.1.1) E encNat :=
    .finFn_apply' (by realize_ppt) hf.fst'
  have hextI : ComputableInPolyTime (fun p : RoundArg n => p.2.extracted p.1.1) E
      (encSortedFinset encBits) := .finFn_apply' (by realize_ppt) hf.fst'
  have _ := (computable_extractNew n).comp (hf.snd'.snd'.prod hextI)
  have _ := (computable_relayNew n).comp ((hf.fst'.prod hf.snd'.snd').prod hextI)
  have hch : ComputableInPolyTime
      (fun m : List Bool => (⟨m, [sender]⟩ : SyncSigChain n (List Bool)))
      encBits (encSyncSigChain n) :=
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const
      (encOut := encList (encFinEnum (Fin n))) [sender])).of_enc_eq fun _ => rfl
  have hsing : ComputableInPolyTime (fun m : List Bool => ({⟨m, [sender]⟩} : Finset _))
      encBits (encChainSet n) := computable_sortedFinset_insert hch (.const ∅)
  let s0 (p : RoundArg n) (m : List Bool) :
      DSHybridState n (List Bool) × Option (Finset (SyncSigChain n (List Bool))) :=
    ({ p.2 with
        nextRound := Function.update p.2.nextRound p.1.1 1
        extracted := Function.update p.2.extracted p.1.1 (insert m (p.2.extracted p.1.1)) },
      some {⟨m, [sender]⟩})
  have _ : ComputableInPolyTime (fun p : RoundArg n => p.2.senderInput.elim (p.2, none) (s0 p))
      E R := by
    have _ := hextI.comp (ComputableInPolyTime.fst E encBits)
    have _ := hsing.comp (ComputableInPolyTime.snd E encBits)
    exact (by realize_ppt : ComputableInPolyTime (fun p : RoundArg n => p.2.senderInput) E
      (encSilentOption encBits)).optionElimWithInput (body := s0) (by realize_ppt)
      (by realize_ppt [s0])
  refine (show ComputableInPolyTime (fun p : RoundArg n =>
      if p.2.nextRound p.1.1 ≠ p.1.2.1 ∨ t + 1 < p.1.2.1 then (p.2, none)
      else if p.1.2.1 = 0 then
        if p.1.1 = sender then p.2.senderInput.elim (p.2, none) (s0 p)
        else ({ p.2 with nextRound := Function.update p.2.nextRound p.1.1 1 }, some ∅)
      else if p.1.2.1 < t + 1 then
        ({ p.2 with
            nextRound := Function.update p.2.nextRound p.1.1 (p.1.2.1 + 1)
            extracted := Function.update p.2.extracted p.1.1
              (extractNew p.1.2.2 (p.2.extracted p.1.1)) },
          some (relayNew p.1.1 p.1.2.2 (p.2.extracted p.1.1)))
      else ({ p.2 with
          nextRound := Function.update p.2.nextRound p.1.1 (t + 2)
          extracted := Function.update p.2.extracted p.1.1
            (extractNew p.1.2.2 (p.2.extracted p.1.1)) }, none)) E R by
      realize_ppt).of_enc_eq fun ⟨⟨_, _, _⟩, ⟨si, _, _⟩⟩ => by cases si <;> rfl

/-- Reading `st.2.currentRound` from an `encDSWordState`-encoded state is polynomial time (via
`fSyncSigWord`'s deterministic `readInbox` transition). -/
theorem computable_dsWordState_currentRound {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime (fun st : DSWordState n => st.2.currentRound)
      (encDSWordState n t sender) encNat := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  have _ := (computable_dsWordState_unpad n t sender).snd'
  have harg : ComputableInPolyTime (fun st : DSWordState n => (sender, st.2))
      (encDSWordState n t sender) (encProd (encFinEnum (Fin n)) (encSyncSigSub n t sender)) := by
    realize_ppt
  exact ((computable_syncSigSub_readInbox (t := t) sender).comp harg).fst'

/-- Reading `st.1.nextRound i` from an `encDSWordState`-encoded state is polynomial time. -/
theorem computable_dsWordState_nextRound {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime (fun p : DSWordState n × Fin n => p.1.1.nextRound p.2)
      (encProd (encDSWordState n t sender) (encFinEnum (Fin n))) encNat := by
  have hh := (ComputableInPolyTime.fst (encDSHybridState n) (encSyncSigSub n t sender)).comp
    ((computable_dsWordState_unpad n t sender).comp
      (ComputableInPolyTime.fst (encDSWordState n t sender) (encFinEnum (Fin n))))
  exact .finFn_apply' (by realize_ppt) (.snd _ _)

/-- Overwriting `senderInput` with `some m` is polynomial time under `encDSWordState`. -/
theorem computable_dsWordState_setSenderInput {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime
      (fun p : DSWordState n × List Bool => ({ p.1.1 with senderInput := some p.2 }, p.1.2))
      (encProd (encDSWordState n t sender) encBits) (encDSWordState n t sender) := by
  have hraw : ComputableInPolyTime
      (fun p : DSWordState n × List Bool => ({ p.1.1 with senderInput := some p.2 }, p.1.2))
      (encProd (encDSRaw n t sender) encBits) (encDSRaw n t sender) := by realize_ppt
  exact (computable_dsWordState_pad n t sender).comp
    (hraw.comp (((computable_dsWordState_unpad n t sender).comp (.fst _ _)).prod (.snd _ _)))

/-- Computing party `i`'s derived decision `st.1.decided t i` from an `encDSWordState`-encoded state
is polynomial time. -/
theorem computable_dsWordState_decided {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime (fun p : DSWordState n × Fin n => p.1.1.decided t p.2)
      (encProd (encDSWordState n t sender) (encFinEnum (Fin n)))
      (encSilentOption (encSilentOption encBits)) := by
  have hh := (ComputableInPolyTime.fst (encDSHybridState n) (encSyncSigSub n t sender)).comp
    ((computable_dsWordState_unpad n t sender).comp
      (ComputableInPolyTime.fst (encDSWordState n t sender) (encFinEnum (Fin n))))
  have _ : ComputableInPolyTime (fun p : DSWordState n × Fin n => p.1.1.nextRound p.2)
      (encProd (encDSWordState n t sender) (encFinEnum (Fin n))) encNat :=
    computable_dsWordState_nextRound sender
  have hext : ComputableInPolyTime (fun p : DSWordState n × Fin n => p.1.1.extracted p.2)
      (encProd (encDSWordState n t sender) (encFinEnum (Fin n))) (encSortedFinset encBits) :=
    .finFn_apply' (by realize_ppt) (.snd _ _)
  have _ := computable_decideSingleton.comp hext
  realize_ppt [DSHybridState.decided]

/-- Executing `stepHonestPartyWord` is polynomial time under `encDSWordState`. -/
theorem computable_stepHonestPartyWord {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime
      (fun p : DSWordState n × Fin n => stepHonestPartyWord sender t p.2 p.1.1 p.1.2)
      (encProd (encDSWordState n t sender) (encFinEnum (Fin n))) (encDSWordState n t sender) := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  let eRaw := encDSRaw n t sender
  let E := encProd eRaw (encFinEnum (Fin n))
  let hfst := ComputableInPolyTime.fst eRaw (encFinEnum (Fin n))
  let hsnd := ComputableInPolyTime.snd eRaw (encFinEnum (Fin n))
  have hread := (computable_syncSigSub_readInbox (t := t) sender).comp (hsnd.prod hfst.snd')
  have hrc := (computable_dsRoundCompute sender t).comp ((hsnd.prod hread).prod hfst.fst')
  have hsendIn : ComputableInPolyTime
      (fun rc : ℕ × Finset (SyncSigChain n (List Bool)) => SyncSigIn.sendRound rc.1 rc.2)
      (encProd encNat (encChainSet n)) (syncSigInPort n).query :=
    (show ComputableInPolyTime Option.some (encProd encNat (encChainSet n))
      (encSilentOption (encProd encNat (encChainSet n))) by realize_ppt).of_enc_eq fun _ => rfl
  let rc (p : DSWordState n × Fin n) := dsRoundCompute sender t p.2 p.1.2.currentRound
    (if p.1.2.currentRound = 0 then ∅ else p.1.2.prevInbox p.2) p.1.1
  let body (p : DSWordState n × Fin n) (chains : Finset (SyncSigChain n (List Bool))) :
      DSWordState n :=
    ((rc p).1, (p.1.2.onInput sender (t + 1) p.2 (.sendRound p.1.2.currentRound chains)).2)
  have hf := ComputableInPolyTime.fst E (encChainSet n)
  have hq := (hsnd.comp hf).prod (hsendIn.comp ((hread.fst'.comp hf).prod (.snd E (encChainSet n))))
  have hsome : ComputableInPolyTime (fun q => body q.1 q.2) (encProd E (encChainSet n)) eRaw :=
    (hrc.fst'.comp hf).prod
      (((computable_syncSigSub_onInput sender).comp (hq.prod (hfst.snd'.comp hf))).snd')
  have hraw : ComputableInPolyTime
      (fun p : DSWordState n × Fin n => stepHonestPartyWord sender t p.2 p.1.1 p.1.2) E eRaw :=
    (hrc.snd'.optionElimWithInput (body := body) (hrc.fst'.prod hfst.snd') hsome).of_enc_eq
      fun ⟨⟨stH, stS⟩, i⟩ => by
        dsimp only [stepHonestPartyWord, body, rc, Function.comp_apply]
        cases (dsRoundCompute sender t i stS.currentRound
          (if stS.currentRound = 0 then ∅ else stS.prevInbox i) stH).2 <;> rfl
  exact (computable_dsWordState_pad n t sender).comp
    (hraw.comp (((computable_dsWordState_unpad n t sender).comp (.fst _ _)).prod (.snd _ _)))

/-- Executing `dsSyncSigStepRouted` on the `SyncSigWordState` component of `DSWordState n` is
polynomial time under `encDSWordState`. -/
theorem computable_dsSyncSigStepRouted {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun (((C, st), subQ) :
          (Finset (Fin n) × DSWordState n) ×
            RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool))) =>
        ((dsSyncSigStepRouted sender (t + 1) C subQ st.2).1,
          (st.1, (dsSyncSigStepRouted sender (t + 1) C subQ st.2).2)))
      (encProd (encProd (encFinite (Finset (Fin n))) (encDSWordState n t sender))
        (syncSigIdealNetPort n).query)
      (encProd (syncSigIdealNetPort n).reply (encDSWordState n t sender)) := by
  let eC := encFinite (Finset (Fin n))
  let eRaw := encDSRaw n t sender
  let eCtx := encProd eC eRaw
  let eOut := encProd (syncSigIdealNetPort n).reply eRaw
  let Ctx := Finset (Fin n) × DSWordState n
  let RR := RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool))
  let left (c : Ctx) (pq : Fin n × SyncSigIn n (List Bool)) : RR × DSWordState n :=
    if pq.1 ∈ c.1 then
      (Sum.inl (c.2.2.onInput sender (t + 1) pq.1 pq.2).1,
        (c.2.1, (c.2.2.onInput sender (t + 1) pq.1 pq.2).2))
    else (Sum.inl none, c.2)
  let right (c : Ctx) (bq : SyncSigBackQ n (List Bool)) : RR × DSWordState n :=
    (Sum.inr (c.2.2.onBackdoor sender (t + 1) bq).1,
      (c.2.1, (c.2.2.onBackdoor sender (t + 1) bq).2))
  have hinl : ComputableInPolyTime (Sum.inl : Option (SyncSigOut n (List Bool)) → RR)
      (syncSigPartyPort n).reply (syncSigIdealNetPort n).reply := by
    realize_ppt [syncSigIdealNetPort, WordPort.sum]
  have hinr : ComputableInPolyTime (Sum.inr : SyncSigBackR n (List Bool) → RR)
      (syncSigBackPort n).reply (syncSigIdealNetPort n).reply := by
    realize_ppt [syncSigIdealNetPort, WordPort.sum]
  have hleft : ComputableInPolyTime (fun q : Ctx × _ => left q.1 q.2)
      (encProd eCtx (syncSigPartyPort n).query) eOut := by
    have hf := ComputableInPolyTime.fst eCtx (syncSigPartyPort n).query
    have hs := ComputableInPolyTime.snd eCtx (syncSigPartyPort n).query
    have hrun := (computable_syncSigSub_onInput (t := t) sender).comp (hs.prod hf.snd'.snd')
    exact ComputableInPolyTime.ite_decide (computable_finset_mem hf.fst' hs.fst')
      ((hinl.comp hrun.fst').prod (hf.snd'.fst'.prod hrun.snd'))
      ((ComputableInPolyTime.const (Sum.inl none : RR)).prod hf.snd')
  have hright : ComputableInPolyTime (fun q : Ctx × _ => right q.1 q.2)
      (encProd eCtx (syncSigBackPort n).query) eOut := by
    have hf := ComputableInPolyTime.fst eCtx (syncSigBackPort n).query
    have hs := ComputableInPolyTime.snd eCtx (syncSigBackPort n).query
    have hrun := (computable_syncSigSub_onBackdoor (t := t) sender).comp (hs.prod hf.snd'.snd')
    exact (hinr.comp hrun.fst').prod (hf.snd'.fst'.prod hrun.snd')
  have hraw := ComputableInPolyTime.sumElimSnd (left := left) (right := right) hleft hright
  have hpre : ComputableInPolyTime
      (id : Ctx × RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)) → _)
      (encProd (encProd eC (encDSWordState n t sender)) (syncSigIdealNetPort n).query)
      (encProd eCtx (syncSigIdealNetPort n).query) :=
    ((ComputableInPolyTime.fst _ _).fst'.prod
      ((computable_dsWordState_unpad n t sender).comp (ComputableInPolyTime.fst _ _).snd')).prod
      (.snd _ _)
  have hpost : ComputableInPolyTime (id : RR × DSWordState n → _)
      eOut (encProd (syncSigIdealNetPort n).reply (encDSWordState n t sender)) :=
    (ComputableInPolyTime.fst _ _).prod ((computable_dsWordState_pad n t sender).comp (.snd _ _))
  refine (hpost.comp (hraw.comp hpre)).of_enc_eq fun ⟨⟨C, st⟩, subQ⟩ => ?_
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C <;> simp [dsSyncSigStepRouted, routedPure_inl, left, hi]
  · simp [dsSyncSigStepRouted, routedPure_inr, right]

private theorem computable_dsWordPartyStep {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun x : (PPTParam n × DSWordState n) × (Fin n × BroadcastInput (List Bool)) =>
        dsWordStep sender t x.1.1.corrupted (.inl x.2) x.1.2)
      (encProd (encProd (encPPTParam n) (encDSWordState n t sender))
        (broadcastPartyPort n .bits).query)
      (encProd (broadcastPartyPort n .bits).reply (encDSWordState n t sender)) := by
  let eW := encDSWordState n t sender
  let eP := encProd (encPPTParam n) eW
  let E := encProd eP (broadcastPartyPort n .bits).query
  let A := (PPTParam n × DSWordState n) × (Fin n × BroadcastInput (List Bool))
  have hst := (ComputableInPolyTime.fst eP (broadcastPartyPort n .bits).query).snd'
  have hi := (ComputableInPolyTime.snd eP (broadcastPartyPort n .bits).query).fst'
  have hC : ComputableInPolyTime (fun x : A => x.1.1.corrupted) E (encFinite (Finset (Fin n))) := by
    realize_ppt
  have hinp : ComputableInPolyTime (fun x : A => BroadcastInput.equivOption (List Bool) x.2.2) E
      (encSilentOption encBits) :=
    (ComputableInPolyTime.snd eP (broadcastPartyPort n .bits).query).snd'.of_enc_eq fun _ => rfl
  have hdecR : ComputableInPolyTime
      (fun x : A => (x.1.2.1.decided t x.2.1).map BroadcastOutput.delivered)
      E (broadcastPartyPort n .bits).reply :=
    ((computable_dsWordState_decided (t := t) sender).comp (hst.prod hi)).of_enc_eq fun x => by
      dsimp only [Function.comp_apply]
      cases x.1.2.1.decided t x.2.1 <;> rfl
  let bc (x : A) (m : List Bool) : Option (BroadcastOutput (List Bool)) × DSWordState n :=
    (none, (x.1.2.1.recordSenderInput sender x.2.1 m, x.1.2.2))
  have hbc : ComputableInPolyTime (fun q : A × List Bool => bc q.1 q.2)
      (encProd E encBits) (encProd (broadcastPartyPort n .bits).reply eW) := by
    have hf := ComputableInPolyTime.fst E encBits
    have hh := ((computable_dsWordState_unpad n t sender).comp (hst.comp hf)).fst'
    have hnone : ComputableInPolyTime (fun q : A × List Bool =>
        decide (q.1.1.2.1.senderInput.isNone = true)) (encProd E encBits) encBool :=
      ((show ComputableInPolyTime (fun s : DSHybridState n (List Bool) => s.senderInput.isNone)
        (encDSHybridState n) encBool by realize_ppt).comp hh).of_enc_eq fun q => by
          cases h : q.1.1.2.1.senderInput <;> simp [h]
    have heqS : ComputableInPolyTime (fun q : A × List Bool => decide (q.1.2.1 = sender))
        (encProd E encBits) encBool :=
      (show ComputableInPolyTime (fun i : Fin n => decide (i = sender))
        (encFinEnum (Fin n)) encBool by realize_ppt).comp (hi.comp hf)
    have hset := (computable_dsWordState_setSenderInput (t := t) sender).comp
      ((hst.comp hf).prod (.snd E encBits))
    exact (ComputableInPolyTime.const none).prod
      ((ComputableInPolyTime.ite_decide heqS
        (ComputableInPolyTime.ite_decide hnone hset (hst.comp hf)) (hst.comp hf)).of_enc_eq
        fun _ => by
          dsimp only [DSHybridState.recordSenderInput, Function.comp_apply]
          split_ifs <;> simp_all [eW])
  have hhon := hinp.optionElimWithInput (body := bc) (hdecR.prod hst) hbc
  refine (ComputableInPolyTime.ite_decide (computable_finset_mem hC hi)
    ((ComputableInPolyTime.const none).prod hst) hhon).of_enc_eq fun ⟨⟨p, st⟩, i, x⟩ => ?_
  by_cases him : i ∈ p.corrupted
  · simp [dsWordStep, him, eW]
  · cases x <;> simp [dsWordStep, him, BroadcastInput.equivOption, bc, eW]

private theorem computable_dsWordNetStep {n t : ℕ} [NeZero n] (sender : Fin n) :
    ComputableInPolyTime
      (fun x : (PPTParam n × DSWordState n) × DSFullNetQ n (List Bool) =>
        dsWordStep sender t x.1.1.corrupted (.inr x.2) x.1.2)
      (encProd (encProd (encPPTParam n) (encDSWordState n t sender)) (dsFullNetPort n).query)
      (encProd (dsFullNetPort n).reply (encDSWordState n t sender)) := by
  let eW := encDSWordState n t sender
  let eP := encProd (encPPTParam n) eW
  let Ctx := PPTParam n × DSWordState n
  let left (c : Ctx) (nq : DSNetQ n) : DSFullNetR n (List Bool) × DSWordState n :=
    (Sum.inl DSNetR.ack, if DSNetQ.equivFin n nq ∈ c.1.corrupted then c.2
      else stepHonestPartyWord sender t (DSNetQ.equivFin n nq) c.2.1 c.2.2)
  let right (c : Ctx) (subQ : RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool))) :
      DSFullNetR n (List Bool) × DSWordState n :=
    (Sum.inr (dsSyncSigStepRouted sender (t + 1) c.1.corrupted subQ c.2.2).1,
      (c.2.1, (dsSyncSigStepRouted sender (t + 1) c.1.corrupted subQ c.2.2).2))
  have hleft : ComputableInPolyTime (fun q : Ctx × DSNetQ n => left q.1 q.2)
      (encProd eP (dsNetPort n).query) (encProd (dsFullNetPort n).reply eW) := by
    have hf := ComputableInPolyTime.fst eP (dsNetPort n).query
    have hi : ComputableInPolyTime (fun q : Ctx × DSNetQ n => DSNetQ.equivFin n q.2)
        (encProd eP (dsNetPort n).query) (encFinEnum (Fin n)) :=
      (ComputableInPolyTime.snd eP (dsNetPort n).query).of_enc_eq fun _ => rfl
    have hC : ComputableInPolyTime (fun q : Ctx × DSNetQ n => q.1.1.corrupted)
        (encProd eP (dsNetPort n).query) (encFinite (Finset (Fin n))) := by realize_ppt
    exact (ComputableInPolyTime.const (Sum.inl DSNetR.ack : DSFullNetR n (List Bool))).prod
      (ComputableInPolyTime.ite_decide (computable_finset_mem hC hi) hf.snd'
        ((computable_stepHonestPartyWord sender).comp (hf.snd'.prod hi)))
  have hright : ComputableInPolyTime (fun q : Ctx × _ => right q.1 q.2)
      (encProd eP (syncSigIdealNetPort n).query) (encProd (dsFullNetPort n).reply eW) := by
    have hf := ComputableInPolyTime.fst eP (syncSigIdealNetPort n).query
    have hC : ComputableInPolyTime (fun q : Ctx × _ => q.1.1.corrupted)
        (encProd eP (syncSigIdealNetPort n).query) (encFinite (Finset (Fin n))) := by realize_ppt
    have hrun := (computable_dsSyncSigStepRouted (t := t) sender).comp
      ((hC.prod hf.snd').prod (.snd _ _))
    have hinr : ComputableInPolyTime (Sum.inr : _ → DSFullNetR n (List Bool))
        (syncSigIdealNetPort n).reply (dsFullNetPort n).reply := by
      realize_ppt [dsFullNetPort, WordPort.sum]
    exact (hinr.comp hrun.fst').prod hrun.snd'
  refine (ComputableInPolyTime.sumElimSnd (left := left) (right := right) hleft hright).of_enc_eq
    fun ⟨⟨_, _⟩, nq⟩ => by rcases nq with ⟨i⟩ | subQ <;> rfl

/-! ### Strict-PPT certificate and `StepPolyBounded` -/

private noncomputable abbrev dsWordStateCodec (n t : ℕ) (sender : Fin n) :
    StateCodec (dsWordProtocol n sender t) :=
  fun _ _ => WordCodec.ofDecoder (dsWordStateDecoder n t sender)

private theorem dsWordProtocolCert_init (n : ℕ) (sender : Fin n) (t : ℕ) :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (dsWordStateCodec n t sender p.secParam p.corrupted).enc <$>
        (dsWordProtocol n sender t p.secParam p.corrupted).init) := by
  have hC : ComputableInPolyTime
      (fun C : Finset (Fin n) => (({}, { corrupt := C }) : DSWordState n))
      (encFinite (Finset (Fin n))) (encDSWordState n t sender) := .of_finite _
  have hp : ComputableInPolyTime (fun p : PPTParam n => p.corrupted)
      (encPPTParam n) (encFinite (Finset (Fin n))) := by realize_ppt
  refine (isPPTOn_iff_encoded.mp (hC.comp hp).isPPTOn).congr fun p => ?_
  rw [dsWordProtocol_init_eq]
  rfl

private theorem dsWordProtocolCert_handle (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    let iE := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dsWordProtocol n sender t) WordInterface.empty iE
        (dsWordStateCodec n t sender) x.1 x.2.1 x.2.2) := by
  intro iE
  let dS := dsWordStateDecoder n t sender
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (dsWordProtocol n sender t) WordInterface.empty iE
      (dsWordStateCodec n t sender) x.1 (c, x.2.1.2) x.2.2)
    (by realize_ppt [encHandlerCall]) ?_
  rintro (⟨⟩ | ⟨⟩)
  on_goal 1 => refine (PPTCertificate.ofDecoder_branch (iI := .empty) dS _
    (computable_dsWordPartyStep sender).isOraclePPTOn).congr ?_
  on_goal 2 => refine (PPTCertificate.ofDecoder_branch (iI := .empty) dS _
    (computable_dsWordNetStep sender).isOraclePPTOn).congr ?_
  all_goals
    rintro ⟨p, ⟨_, w⟩, sw⟩ _ o st
    dsimp only [wordHandle, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      dsWordStateCodec, WordCodec.ofDecoder]
    rw [dsWordProtocol_lowerWith_handle]
    rfl

private theorem dsWordProtocolCert_preserve (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n)
    (req : (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)).Channel ×
      List Bool)
    (s : (dsWordProtocol n sender t p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (dsWordProtocol n sender t) WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n))
      (dsWordStateCodec n t sender) p req
      ((dsWordStateCodec n t sender p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((dsWordStateCodec n t sender p.secParam p.corrupted).enc s).length +
      dsGrowthConst n t *
        (((broadcastPartyPort n .bits).query
            ((broadcastPartyPort n .bits).queryDecoder.decode req.2)).length +
          ((dsFullNetPort n).query ((dsFullNetPort n).queryDecoder.decode req.2)).length + 1) := by
  let iE := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
  rw [wordHandle, (dsWordStateCodec n t sender p.secParam p.corrupted).decode_enc] at hres
  dsimp only at hres
  rw [dsWordProtocol_lowerWith_handle] at hres
  let q := iE.decodeQuery req.1 req.2
  let s' : DSWordState n := s
  have hres' : res ∈ OracleComp.support
      ((fun result : _ × DSWordState n =>
        (iE.reply q result.1, encDSWordState n t sender result.2)) <$>
        (pure (dsWordStep sender t p.corrupted q s') :
          FunctionOracleComp WordInterface.empty.Channel _)) := hres
  rw [map_pure] at hres'
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
  have hb := (length_dsWordStep_le (t := t) sender p.corrupted q s').2
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩ <;>
    exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by
      dsimp only [q, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim]
      omega)) _)

private noncomputable def dsWordProtocolCert (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    PPTCertificate (dsWordProtocol n sender t) WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)) :=
  let dS := dsWordStateDecoder n t sender
  let party := broadcastPartyPort n .bits
  let net := dsFullNetPort n
  { codec := dsWordStateCodec n t sender
    init := dsWordProtocolCert_init n sender t
    handle := dsWordProtocolCert_handle n sender t
    normalize := WordCodec.computable_normalize_ofDecoder dS
    growth := fun _ w =>
      dsGrowthConst n t * ((party.query (party.queryDecoder.decode w)).length +
        (net.query (net.queryDecoder.decode w)).length + 1)
    growth_poly := (PolyBounded.const (dsGrowthConst n t)).mul
      (((party.queryDecoder.computableInPolyTime.polyBounded_length.add
        net.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1)).comp
          (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)
    preserve := dsWordProtocolCert_preserve n sender t }

/-- For every fixed `n ≥ 1`, `sender : Fin n`, and `t : ℕ`, `dsWordProtocol n sender t` is uniform
strict PPT over `(broadcastPartyPort n .bits, dsFullNetPort n)` in this library's static-corruption
word-port UC model. (The implicit constant is exponential in `n * (t + 2)`; see `dsGrowthConst`.) -/
theorem dsWordProtocol_isPPT (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    (dsWordProtocol n sender t).IsPPT (broadcastPartyPort n .bits) (dsFullNetPort n) :=
  ⟨dsWordProtocolCert n sender t⟩

/-- `dsWordProtocol n sender t` admits a `PPTCertificate` satisfying degree-`1`
`StepPolyBounded cert (dsGrowthConst n t) 1`: every reply and next encoded state exceed the current
encoded state by at most `dsGrowthConst n t * (|request| + 1)` bits. -/
theorem dsWordProtocol_exists_stepPolyBounded (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    ∃ cert : PPTCertificate (dsWordProtocol n sender t) WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)),
      StepPolyBounded cert (dsGrowthConst n t) 1 := by
  refine ⟨dsWordProtocolCert n sender t, fun p q s y hy => ?_⟩
  rw [dsWordProtocol_lowerWith_handle] at hy
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
  rw [pow_one]
  dsimp only [dsWordProtocolCert, dsWordStateCodec, WordCodec.ofDecoder]
  exact length_dsWordStep_le (t := t) sender p.corrupted q s

/-! ### Strict PPT and per-round bounds for `dsHybrid` -/

/-- One local round step either leaves party `i` idle, or consumes one unit of `dsStepsLeft` and
produces a next state and a relay batch whose encoded lengths are linear in the current hybrid state
and the inbox. -/
theorem length_dsRoundCompute_le {n t : ℕ} (sender i : Fin n) (r : ℕ)
    (inbox : Finset (SyncSigChain n (List Bool))) (stH : DSHybridState n (List Bool)) :
    let res := dsRoundCompute sender t i r inbox stH
    res = (stH, none) ∨
      (dsStepsLeft n t stH = dsStepsLeft n t res.1 + 1 ∧ r ≤ t + 1 ∧
        (encDSHybridState n res.1).length ≤
          5 * (encDSHybridState n stH).length + 2 * (encChainSet n inbox).length + 4 ∧
        ∀ chains ∈ res.2, (encChainSet n chains).length ≤
          4 * (encDSHybridState n stH).length + (2 * n + 2) * (encChainSet n inbox).length +
            4 * n + 5) := by
  intro res
  by_cases hnoop : stH.nextRound i ≠ r ∨ t + 1 < r
  · exact .inl (by simp [res, dsRoundCompute, hnoop])
  push Not at hnoop
  obtain ⟨hnr, hrle⟩ := hnoop
  have hext := length_hybrid_advance_le stH i (extractNew inbox (stH.extracted i)) hnr
    (length_extractNew_le _ _)
  have hdrop (ext' : Fin n → Finset (List Bool)) := dsStepsLeft_update_succ stH i ext' hnr hrle
  by_cases hr0 : r = 0
  · subst hr0
    by_cases his : i = sender
    · subst his
      cases hinp : stH.senderInput with
      | none => exact .inl (by simp [res, dsRoundCompute, hnr, hinp])
      | some m =>
        have hm : m.length + 1 ≤ (encDSHybridState n stH).length := by
          rw [length_encDSHybridState, hinp]
          enc_len
        have hH := length_hybrid_advance_le stH i (insert m (stH.extracted i)) hnr
          (length_encSortedFinset_insert_le encBits m _)
        rw [encBits_apply] at hH
        have hch := length_encChainSet_origin_le i m
        simp only [res, dsRoundCompute, hnr, hinp, ne_eq, not_true_eq_false, Nat.not_lt_zero,
          or_self, ↓reduceIte, Option.mem_def, Option.some.injEq, forall_eq']
        have hd := hdrop (Function.update stH.extracted i (insert m (stH.extracted i)))
        rw [hinp] at hd hH
        exact .inr ⟨hd, hrle, Nat.le_trans hH (by omega), by omega⟩
    · have hH := length_hybrid_advance_le (g := 0) stH i (stH.extracted i) hnr le_rfl
      have hd := hdrop stH.extracted
      rw [Function.update_eq_self] at hH
      simp only [res, dsRoundCompute, hnr, his, ne_eq, not_true_eq_false, Nat.not_lt_zero,
        or_self, ↓reduceIte, Option.mem_def, Option.some.injEq, forall_eq', encChainSet,
        length_encSortedFinset_empty]
      refine .inr ⟨hd, hrle, Nat.le_trans hH ?_, Nat.zero_le _⟩
      omega
  · by_cases hrlt : r < t + 1
    · have hrel := length_relayNew_le i inbox (stH.extracted i)
      simp only [res, dsRoundCompute, hnr, hr0, hrlt, ne_eq, not_true_eq_false,
        Nat.not_lt.mpr hrle, or_self, ↓reduceIte, Option.mem_def, Option.some.injEq, forall_eq']
      refine .inr ⟨hdrop _, hrle, Nat.le_trans hext ?_, by omega⟩
      omega
    · obtain rfl : r = t + 1 := by omega
      simp only [res, dsRoundCompute, hnr, hr0, ne_eq, not_true_eq_false,
        Nat.lt_irrefl, or_self, ↓reduceIte, Option.mem_def, reduceCtorEq, false_implies,
        implies_true, and_true]
      refine .inr ⟨hdrop _, le_rfl, Nat.le_trans hext ?_⟩
      omega

/-- Potential-padded encoding of the local hybrid state: `encDSWordState` with the initial
`SyncSigWordState` as a fixed second component. -/
private noncomputable def encDSHybridPadded (n t : ℕ) (sender : Fin n) :
    DSHybridState n (List Bool) ↪ List Bool where
  toFun stH := encDSWordState n t sender (stH, { corrupt := ∅ })
  inj' _ _ h := congrArg Prod.fst ((encDSWordState n t sender).injective h)

private theorem computable_dsHybrid_pad (n t : ℕ) (sender : Fin n) :
    ComputableInPolyTime (id : DSHybridState n (List Bool) → _)
        (encDSHybridState n) (encDSHybridPadded n t sender) ∧
      ComputableInPolyTime (id : DSHybridState n (List Bool) → _)
        (encDSHybridPadded n t sender) (encDSHybridState n) := by
  let s₀ : SyncSigWordState n := { corrupt := ∅ }
  have hpair : ComputableInPolyTime (fun stH => ((stH, s₀) : DSWordState n))
      (encDSHybridState n) (encDSRaw n t sender) := by realize_ppt [encDSRaw]
  exact ⟨((computable_dsWordState_pad n t sender).comp hpair).of_enc_eq fun _ => rfl,
    (computable_dsWordState_unpad n t sender).fst'.comp
      (g := fun stH => ((stH, s₀) : DSWordState n)) (.of_eq fun _ => rfl)⟩

private noncomputable def dsHybridPaddedDecoder (n t : ℕ) (sender : Fin n) :
    Decoder (encDSHybridPadded n t sender) where
  decode w := ((dsWordStateDecoder n t sender).decode w).1
  decode_enc stH := congrArg Prod.fst ((dsWordStateDecoder n t sender).decode_enc (stH, _))
  computable := ((computable_dsHybrid_pad n t sender).1.comp
    ((computable_dsWordState_unpad n t sender).fst'.comp
      (dsWordStateDecoder n t sender).computableInPolyTime)).exists_degree

private theorem isOraclePPTOn_dsHybrid_stepParty {n t : ℕ} [NeZero n] (sender : Fin n) :
    IsOraclePPTOn (encProd (encProd (encPPTParam n) (encDSHybridPadded n t sender))
        (dsNetPort n).query)
      (encProd (dsNetPort n).reply (encDSHybridPadded n t sender)) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (syncSigPartyPort n)) x.1.1.replyBound
          (((dsHybrid n sender t (List Bool) x.1.1.secParam x.1.1.corrupted).handle
            (.inr x.2)).run x.1.2) := by
  let port := syncSigPartyPort n
  let ePair := encProd encNat (encChainSet n)
  let E := encProd (encProd (encPPTParam n) (encDSHybridState n)) (encFinEnum (Fin n))
  obtain ⟨hpad, hunpad⟩ := computable_dsHybrid_pad n t sender
  have hinb : ComputableInPolyTime (fun r : Option (SyncSigOut n (List Bool)) =>
      r.bind (syncSigOutEquiv n)) port.reply (encSilentOption ePair) :=
    ((show ComputableInPolyTime (fun o => o.getD none) (encSilentOption (encSilentOption ePair))
        (encSilentOption ePair) by realize_ppt).comp (g := Option.map (syncSigOutEquiv n))
      (.of_eq fun r => by cases r <;> rfl)).of_enc_eq fun r => by cases r <;> rfl
  have hsend : ComputableInPolyTime (fun p => SyncSigIn.sendRound p.1 p.2)
      ePair (syncSigInPort n).query :=
    (show ComputableInPolyTime Option.some ePair (encSilentOption ePair) by
      realize_ppt).of_enc_eq fun _ => rfl
  have hrc := (computable_dsRoundCompute sender t).comp
    (encIn := encProd (encProd E port.reply) ePair)
    (g := fun q => ((q.1.1.2, q.2), q.1.1.1.2)) (by realize_ppt [encRoundArg])
  have hraw : IsOraclePPTOn E (encDSHybridState n) fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) x.1.1.replyBound
        (if x.2 ∈ x.1.1.corrupted then pure x.1.2 else queryNet (x.2, .readInbox) >>= fun r =>
          (r.bind (syncSigOutEquiv n)).elim (pure x.1.2) fun p =>
            (dsRoundCompute sender t x.2 p.1 p.2 x.1.2).2.elim
              (pure (dsRoundCompute sender t x.2 p.1 p.2 x.1.2).1) fun ch =>
                queryNet (x.2, .sendRound p.1 ch) >>= fun _ =>
                  pure (dsRoundCompute sender t x.2 p.1 p.2 x.1.2).1) :=
    port.lowerWith_ite (computable_finset_mem (by realize_ppt) (by realize_ppt))
      (port.lowerWith_pure (by realize_ppt)) (port.lowerWith_bind
        (port.isOraclePPTOn_netCall (by realize_ppt [port, syncSigPartyPort, WordPort.party])
          (by realize_ppt))
        ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases ePair (hinb.comp (.snd _ _))
          ((WordInterface.net port).isOraclePPTOn_lowerWith_optionCases (encChainSet n) hrc.snd'
            (port.lowerWith_queryPure (by realize_ppt)
              (by realize_ppt [port, syncSigPartyPort, WordPort.party]) (hrc.fst'.comp (.fst _ _)))
            (port.lowerWith_pure hrc.fst'))
          (port.lowerWith_pure (by realize_ppt))))
  refine ((hraw.preprocess (prepare := fun x => ((x.1.1, x.1.2), DSNetQ.equivFin n x.2)) (by
      have hf := ComputableInPolyTime.fst (encProd (encPPTParam n) (encDSHybridPadded n t sender))
        (dsNetPort n).query
      exact ((hf.fst'.prod (hunpad.comp hf.snd')).prod
        (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl)).map
    ((ComputableInPolyTime.const DSNetR.ack).prod hpad)).of_eq fun ⟨⟨p, stH⟩, ⟨i⟩⟩ => ?_
  rw [← ProbOracleComp.lowerWith_map]
  refine congrArg _ ?_
  dsimp only [dsHybrid, StateT.run, DSNetQ.equivFin, Equiv.coe_fn_mk]
  by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte, map_pure, map_bind, queryNet, id_eq]
  refine bind_congr fun r => ?_
  rcases r with _ | (⟨rd, inbox⟩ | _) <;> simp only [Option.bind_none, Option.bind_some,
    syncSigOutEquiv, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some, map_pure]
  cases (dsRoundCompute sender t i rd inbox stH).2 <;> simp

/-- A party activation of `dsHybrid` makes no calls or coin flips and keeps `dsStepsLeft`. Its reply
fits in the encoded state, and the state grows by at most twice the request cost. -/
theorem dsHybrid_handle_party {n t κ : ℕ} [NeZero n] (sender i : Fin n)
    (x : BroadcastInput (List Bool)) (C : Finset (Fin n)) (s : DSHybridState n (List Bool)) :
    ∃ y : Option (BroadcastOutput (List Bool)) × DSHybridState n (List Bool),
      ((dsHybrid n sender t (List Bool) κ C).handle (.inl (i, x))).run s = pure y ∧
        dsStepsLeft n t y.2 = dsStepsLeft n t s ∧
        ((broadcastPartyPort n .bits).reply y.1).length ≤ (encDSHybridState n s).length + 1 ∧
        (encDSHybridState n y.2).length ≤ (encDSHybridState n s).length +
          (((broadcastPartyPort n .bits).query (i, x)).length + 1) * 2 := by
  dsimp only [dsHybrid, StateT.run]
  split_ifs
  · exact ⟨_, rfl, rfl, Nat.zero_le _, Nat.le_add_right _ _⟩
  cases x with
  | broadcast m =>
    refine ⟨_, rfl, ?_, Nat.zero_le _, ?_⟩ <;> dsimp only [DSHybridState.recordSenderInput] <;>
      split_ifs
    · rfl
    · rfl
    · have hq : m.length ≤ ((broadcastPartyPort n .bits).query (i, .broadcast m)).length := by
        change _ ≤ (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (i, some m)).length
        enc_len
      exact (length_dsHybrid_setSenderInput_le s m).trans (by omega)
    · exact Nat.le_add_right _ _
  | poll =>
    refine ⟨_, rfl, rfl, ?_, Nat.le_add_right _ _⟩
    have hd := length_dsHybrid_decided_le t s i
    cases hdec : s.decided t i with
    | none => exact Nat.zero_le _
    | some out =>
      rw [hdec] at hd
      exact Nat.succ_le_succ hd

private theorem length_dsHybrid_stepParty_le {n t B : ℕ} [NeZero n]
    (sender : Fin n) (p : PPTParam n)
    (hrep : ∀ w : List Bool, ((syncSigPartyPort n).reply
      ((syncSigPartyPort n).replyDecoder.decode (List.take p.replyBound w))).length ≤ B)
    (s : DSHybridState n (List Bool)) (i : Fin n)
    {y : DSNetR × DSHybridState n (List Bool)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (syncSigPartyPort n)) p.replyBound
      (((dsHybrid n sender t (List Bool) p.secParam p.corrupted).handle
        (.inr (.stepParty i))).run s))) :
    (encDSHybridPadded n t sender y.2).length ≤ (encDSHybridPadded n t sender s).length +
      dsStepFactor n t ^ (n * (t + 2)) * (8 * B + 16) := by
  dsimp only [dsHybrid, StateT.run] at hy
  split_ifs at hy
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.le_add_right _ _
  obtain ⟨r, hr, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rcases r with _ | (⟨rd, inbox⟩ | _) <;>
    try exact WordInterface.eq_of_mem_lowerWith_pure hcont ▸ Nat.le_add_right _ _
  obtain ⟨u, hu, hdec⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ _ _ hr
  have hinb := hrep u
  rw [List.take_of_length_le hu, show (syncSigPartyPort n).replyDecoder.decode u =
    some (.inbox rd inbox) from hdec, length_syncSigPartyPort_reply] at hinb
  dsimp only at hinb hcont
  have hout : y.2 = (dsRoundCompute sender t i rd inbox s).1 := by
    cases hres : (dsRoundCompute sender t i rd inbox s).2 <;> rw [hres] at hcont
    · exact congrArg Prod.snd (WordInterface.eq_of_mem_lowerWith_pure hcont)
    · obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
      exact congrArg Prod.snd (WordInterface.eq_of_mem_lowerWith_pure hret)
  rw [hout]
  rcases length_dsRoundCompute_le (t := t) sender i rd inbox s with h | ⟨hs, -, hlen, -⟩
  · exact h ▸ Nat.le_add_right _ _
  change (encDSWordState n t sender _).length ≤ (encDSWordState n t sender _).length + _
  simp only [length_encDSWordState_eq, hs, pow_succ, Nat.mul_assoc]
  have hK : 20 ≤ dsStepFactor n t := Nat.le_add_left _ _
  have hpow := Nat.pow_le_pow_right (dsStepFactor_pos n t)
    ((Nat.le_succ _).trans (hs.symm.le.trans (dsStepsLeft_le n t s)))
  refine le_trans (Nat.mul_le_mul_left _ ?_)
    ((Nat.mul_add _ _ _).le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpow) _))
  nlinarith

/-- For every fixed `n ≥ 1`, `sender : Fin n`, and `t : ℕ`, the hybrid protocol `dsHybrid` is
uniform strict PPT over the broadcast party port, `dsNetPort n`, and the subroutine party port
`syncSigPartyPort n`. Its growth bound depends on `PPTParam.replyBound`, since `stepParty` extracts
the messages of the inbox it receives. -/
theorem dsHybrid_isPPT (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    (dsHybrid n sender t (List Bool)).IsPPT (broadcastPartyPort n .bits) (dsNetPort n)
      (syncSigPartyPort n) := by
  let s₀ : SyncSigWordState n := { corrupt := ∅ }
  let step (q : Fin n × BroadcastInput (List Bool)) (stH : DSHybridState n (List Bool)) :=
    ((dsWordStep sender t ∅ (.inl q) (stH, s₀)).1, (dsWordStep sender t ∅ (.inl q) (stH, s₀)).2.1)
  obtain ⟨B, hB, hrep⟩ := (WordInterface.net (syncSigPartyPort n)).exists_polyBounded_reply_take
  refine ⟨PPTCertificate.ofDecoder (dsHybridPaddedDecoder n t sender) (broadcastPartyPort n .bits)
    (dsNetPort n) {} (fun κ C => (dsHybrid n sender t (List Bool) κ C).handle) (fun _ => step)
    (dsGrowthConst n t)
    (fun p => dsGrowthConst n t + dsStepFactor n t ^ (n * (t + 2)) * (8 * B p + 16))
    (by growth_poly [hB]) (fun κ C ⟨i, x⟩ s => ?_) ?_ (isOraclePPTOn_dsHybrid_stepParty sender)
    (fun p ⟨i, x⟩ s => ?_) fun p ⟨i⟩ s y hy =>
      (length_dsHybrid_stepParty_le sender p (hrep p (i, .readInbox)) s i hy).trans (by omega)⟩
  · cases x <;> by_cases hi : i ∈ C <;> simp [dsHybrid, dsWordStep, step, hi, StateT.run]
  · refine ((computable_dsWordPartyStep (t := t) sender).comp
      (g := fun x : (PPTParam n × DSHybridState n (List Bool)) × _ => ((x.1.1, (x.1.2, s₀)), x.2))
      (.of_eq fun _ => rfl)).of_enc_eq fun ⟨⟨p, s⟩, i, x⟩ => ?_
    cases x <;> by_cases hi : i ∈ p.corrupted <;>
      simp only [Function.comp_apply, dsWordStep, step, hi, Finset.notMem_empty, ↓reduceIte] <;> rfl
  · have hb := (length_dsWordStep_le (t := t) sender ∅ (.inl (i, x)) (s, s₀)).2
    rw [show (dsWordStep sender t ∅ (.inl (i, x)) (s, s₀)).2 = ((step (i, x) s).2, s₀) by
      cases x <;> simp [dsWordStep, step], Nat.mul_succ] at hb
    exact hb.trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _)

/-! ### Impossibility and reply-bound boundary witnesses -/

/-- `DSHybridState n (List Bool) × SyncSigState n (List Bool)` cannot carry a `WordCodec` when
`n ≥ 1`, because it embeds `SyncSigState n (List Bool)` (`isEmpty_wordCodec_syncSigState`). -/
theorem isEmpty_wordCodec_dsProtocolState (n : ℕ) [NeZero n] :
    IsEmpty (WordCodec (DSHybridState n (List Bool) × SyncSigState n (List Bool))) :=
  ⟨fun c => (isEmpty_wordCodec_syncSigState n).false
    { enc := ⟨fun s => c.enc ({}, s), fun _ _ h => congrArg Prod.snd (c.enc.injective h)⟩
      decode := fun w => (c.decode w).2
      decode_enc := fun s => congrArg Prod.snd (c.decode_enc ({}, s)) }⟩

/-- Consequently, `dsProtocol n sender t (List Bool)` admits no direct `Protocol.IsPPT` certificate
over any pair of word ports. -/
theorem not_dsProtocol_isPPT (n : ℕ) (sender : Fin n) (t : ℕ)
    (party : WordPort (Fin n × BroadcastInput (List Bool)) (Option (BroadcastOutput (List Bool))))
    (net : WordPort (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool))) :
    ¬ (dsProtocol n sender t (List Bool)).IsPPT party net := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  exact fun ⟨cert⟩ => (isEmpty_wordCodec_dsProtocolState n).false (cert.codec 0 ∅)

/-- Replies of `dsWordProtocol n sender t` are unbounded even on reachable states: for every
`B : ℕ`, two `dsWordStep` transitions from the initial state `({}, { corrupt := ∅ })` (submitting a
`B`-bit payload and stepping `sender`) reach a state where `inspectParty sender` returns a reply
strictly longer than `B` bits. -/
theorem dsWordProtocol_reachable_reply_gt (n : ℕ) [NeZero n] (sender : Fin n) (t B : ℕ) :
    let w := List.replicate B false
    let s₁ := (dsWordStep sender t ∅ (.inl (sender, .broadcast w)) ({}, { corrupt := ∅ })).2
    let s₂ := (dsWordStep sender t ∅ (.inr (.inl (.stepParty sender))) s₁).2
    B < ((dsFullNetPort n).reply
      (dsWordStep sender t ∅ (.inr (.inr (.inr (.inspectParty sender)))) s₂).1).length := by
  dsimp only [dsWordStep, DSHybridState.recordSenderInput, stepHonestPartyWord, dsRoundCompute,
    dsSyncSigStepRouted]
  have hrep : ∀ r : SyncSigBackR n (List Bool),
      ((dsFullNetPort n).reply (.inr (.inr r))).length =
        ((syncSigBackPort n).reply r).length + 2 := fun _ => rfl
  simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceIte, Option.isNone_none, and_self,
    ne_eq, not_true_eq_false, Nat.not_lt_zero, or_self, SyncSigWordState.onInput, Nat.zero_lt_succ,
    SyncSigWordState.canSendChain, decide_true, Finset.filter_singleton, routedPure_inr,
    SyncSigWordState.onBackdoor, Function.update_self, hrep, length_syncSigBackPort_reply,
    encChainSet, length_encSortedFinset, Finset.sum_singleton, length_encSyncSigChain,
    List.length_replicate]
  omega

/-- `dsWordProtocol n sender t` is not `Machine.IsReplyBounded` for any `n ≥ 1`, `sender`, or `t`,
witnessed by the two-step reachable state of `dsWordProtocol_reachable_reply_gt`. -/
theorem not_isReplyBounded_dsWordProtocol (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    ¬ Machine.IsReplyBounded (dsWordProtocol n sender t) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let w := List.replicate (bound p) false
  let s₁ := (dsWordStep sender t ∅ (.inl (sender, .broadcast w)) ({}, { corrupt := ∅ })).2
  let s₂ := (dsWordStep sender t ∅ (.inr (.inl (.stepParty sender))) s₁).2
  let q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool) :=
    .inr (.inr (.inr (.inspectParty sender)))
  have hmem : dsWordStep sender t ∅ q s₂ ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (((dsWordProtocol n sender t 0 ∅).handle q).run s₂)) := by
    rw [dsWordProtocol_lowerWith_handle sender t 0 0 ∅ q s₂]
    exact Set.mem_singleton_self _
  exact Nat.not_lt_of_ge (hle p q s₂ _ hmem)
    (dsWordProtocol_reachable_reply_gt n sender t (bound p))

end Cslib.Crypto.Protocols.UC.DolevStrong

end
