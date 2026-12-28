/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Intermediate Synchronous-Barrier `Profile.execCut` Hardening for Two-Party Authenticated GMW

Intermediate synchronous-barrier `#1212` / `#10521` step module (falls short of a distributed,
party-local, `C`-independent strict-PPT UC realization, unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and interactive Turing machine UC [Canetti2020]; `#1212`, `#5293`,
and `#10521` all remain open). `authGMW2WordProtocol` inherits `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` synchronous barrier (reading both honest parties' uncommunicated `wireCmd`
lists, branching on `i ∈ C` in `netMaybeCanFinalizeWord`, and atomically marking honest `ready` logs
via `agmwSetReadyWord`) and `Finset.Nonempty`-gated `AGMWNetQ.abort` (`agmwSetAbortWord`, branching
directly on `C`), while `authGMW2ExecCutSource` retains `AdversaryRequestCostBounded` on
adversaries (`#5293`) and a polynomial-time computable unary bound on the environment's total
`WordInterface.requestCost` over all reply sequences (`#10521`).

Within that boundary, this module hardens `AuthGMWFromHComMul.WordRealize` from the uncapped target
`authGMW2Target` (`Computational.Profile.all`) and `SteadyAdversaryAdmissible` source
`authGMW2Source` onto the shared execution-capped target `authGMWExecCutTarget 2 cap control`
(`AuthGMWMultiParty.AuthGMWExecCut`) and the request-cost-bounded source `authGMW2ExecCutSource`,
dropping `SteadyAdversaryAdmissible` from both the emulation step and the closed ideal/real
strict-PPT output-law theorems.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2ExecCutSource`: real-world `Computational.Profile` source for
  `authGMW2WordProtocol cap` over `agmwRealNetPort` and `control`, admitting every strict-PPT
  adversary with `AdversaryRequestCostBounded` (`#5293`) and every strict-PPT environment with a
  polynomial-time computable unary bound on its total `WordInterface.requestCost` (`#10521`),
  without `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.agmwClampedSimWord`: computable straight-line simulator wrapping
  `authGMW2SimWord` with a stateless slot-index clamp at `6 * cap κ + 1` so encoded replies obey a
  state-independent linear-in-query bound for downstream composition without
  `SteadyAdversaryAdmissible`.

## Main results

* `Cslib.Crypto.Protocols.UC.agmwClampedSimWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.agmwClampedSimWord_reply_le`,
  `Cslib.Crypto.Protocols.UC.eval_exec_agmwClampedSimWord_eq`: uniform strict-PPT certificate,
  state-independent linear-in-query reply-length bound, and exact execution equivalence with
  `authGMW2SimWord` against `fAuthGMWWord`.
* `Cslib.Crypto.Protocols.UC.authGMW2_execCut_emulatesOn_of_syncBarrier`: intermediate
  synchronous-barrier `Computational.EmulatesOn` step for `authGMW2WordProtocol cap` targeting
  `(fAuthGMWWord 2 cap).toProtocol` from `authGMW2ExecCutSource control` to
  `authGMWExecCutTarget 2 cap control` whenever `ComputableInPolyTime cap encUnary encNat`, without
  `SteadyAdversaryAdmissible` (`#1212`, `#5293`, and `#10521` remain open).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMW2_execCut` and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMW2_execCut`: closed strict-PPT output-law
  theorems for `compSim (authGMW2SimWord cap) A` against `(fAuthGMWWord 2 cap).toProtocol` and for
  `authGMW2WordProtocol cap` against `A` under `authGMW2ExecCutSource` alone (same
  synchronous-barrier / `fHComMulWord`-hybrid / `#5293` / `#10521` model boundary).

## Model boundary and proof idea

All statements operate in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model over ideal
`fHComMulWord (authGMW2MulCap cap)` with zero computational hardness assumptions, inheriting
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier, `C`-branching, and
`Finset.Nonempty`-gated `AGMWNetQ.abort` (`AuthGMWFromHComMul.WordState.Hybrid`).
`Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
non-uniform advice. No equivalence with interactive Turing machine UC [Canetti2020] is claimed, and
`#1212`, `#5293`, and `#10521` remain open.

The witness `agmwClampedSimWord` composes `authGMW2SimWord cap` with `hybridSim` of a stateless
subroutine adversary that clamps out-of-range `MulSpec` entries and AND-slot indices at or above
`6 * cap κ + 1` on `HComMulBackdoor.queryMul` and `HComAndBackdoor.queryAnd` replies. Because this
wrapper is `SteadyAdversaryAdmissible`, `isPPT_compSim_authGMW2SimWord` and
`SteadyAdversaryAdmissible.hybridSim` certify it strict PPT, while its `κ`-dependent linear reply
bound lets `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply_poly` and
`execCap_fAuthGMWWord_compSim_of_cost` compose it with any `AdversaryRequestCostBounded` adversary
`A` without `SteadyAdversaryAdmissible`. Exact execution equivalence pushes the clamp across
`eval_exec_authGMW2Word_dummy_eq`, `eval_exec_compose_hybridSim`, and `eval_exec_fHComMulWord_eq`
onto `fHComMul (authGMW2MulCap cap)`, where a slot-bounds invariant on `HComMulState` and
`Machine.eval_run_eq_of_kernel` show the clamp never triggers on reachable states.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Library definition (no cited definition): real-world `Computational.Profile` source for
`authGMW2WordProtocol cap` over `agmwRealNetPort` and control port `control`, requiring
`AdversaryRequestCostBounded` on the adversary (without `SteadyAdversaryAdmissible`, `#5293`) and a
polynomial-time computable unary bound on the environment's total `WordInterface.requestCost` for
`Z κ z` across all reply sequences (`#1212`, `#10521`). -/
@[expose] def authGMW2ExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R where
  network := agmwRealNetPort
  adversary A := AdversaryRequestCostBounded agmwRealNetPort control A
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z))

/-! ### Clamped simulator wrapper and polynomial-time certification -/

private def clampMulOpt (c : ℕ) : Option MulSpec → Option MulSpec
  | some sp => if sp.inBounds (6 * c + 1) then some sp else none
  | none => none

private def clampMulReq (c : ℕ) (req : Fin 2 → Option MulSpec) : Fin 2 → Option MulSpec :=
  mkMulReq (clampMulOpt c (req 0)) (clampMulOpt c (req 1))

private def isQueryMul : HComMulBackdoor → Bool
  | .queryMul _ => true
  | _ => false

private def isQueryAnd : HComMulBackdoor → Bool
  | .hcomAnd (.queryAnd _ _) => true
  | _ => false

private def clampMulStatusR (c : ℕ) : HComMulBackR → HComMulBackR
  | .mulStatus req sh del ab => .mulStatus (clampMulReq c req) sh del ab
  | br => br

private def clampAndQueryR (c : ℕ) : HComMulBackR → HComMulBackR
  | .hcomAnd (some (.andVerified sender idA idB idD)) =>
    .hcomAnd (if idA < 6 * c + 1 && idB < 6 * c + 1 then
      some (.andVerified sender idA idB idD) else none)
  | br => br

private def agmwClampBackR (c : ℕ) (bq : HComMulBackdoor) (br : HComMulBackR) : HComMulBackR :=
  if isQueryMul bq then clampMulStatusR c br
  else if isQueryAnd bq then clampAndQueryR c br
  else br

private def agmwClampSubR (c : ℕ)
    (q : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (r : RoutedNetR HComMulOutput HComMulBackR) :
    RoutedNetR HComMulOutput HComMulBackR :=
  match q, r with
  | .inr bq, .inr br => .inr (agmwClampBackR c bq br)
  | _, r => r

private def agmwClampSubAdv (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) := fun κ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q _ => (fun r => (agmwClampSubR (cap κ) q r, PUnit.unit)) <$> queryNet q }

/-- Library construction (no cited definition): computable straight-line simulator for
`authGMW2WordProtocol cap` against `fAuthGMWWord 2 cap`, composing `authGMW2SimWord cap` with a
stateless `hybridSim` wrapper that clamps out-of-range `MulSpec` entries and AND-slot indices at or
above `6 * cap κ + 1` on `HComMulBackdoor.queryMul` and `HComAndBackdoor.queryAnd` replies. Kept
non-exposed; callers use `agmwClampedSimWord_isPPT`, `agmwClampedSimWord_reply_le`, and
`eval_exec_agmwClampedSimWord_eq` (`#1212`, `#5293`, `#10521`). -/
def agmwClampedSimWord (cap : ℕ → ℕ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AGMWRealQ AGMWRealR :=
  compSim (authGMW2SimWord cap) (hybridSim (agmwClampSubAdv cap))

@[local fun_prop] private theorem computable_clampMulOpt :
    ComputableInPolyTime (fun p : ℕ × Option MulSpec => clampMulOpt p.1 p.2)
      (encProd encNat (encSilentOption encMulSpec)) (encSilentOption encMulSpec) := by
  have h := ComputableInPolyTime.optionElimWithInput
    (encA := encProd encNat (encSilentOption encMulSpec))
    (encB := encMulSpec) (encC := encSilentOption encMulSpec)
    (value := fun p : ℕ × Option MulSpec => p.2)
    (fallback := fun _ => none)
    (body := fun p sp => if sp.inBounds (6 * p.1 + 1) then some sp else none)
    (by realize_ppt) (ComputableInPolyTime.const none) (by realize_ppt)
  exact h.of_enc_eq fun ⟨c, o⟩ => by cases o <;> rfl

@[local fun_prop] private theorem computable_clampMulReq :
    ComputableInPolyTime (fun p : ℕ × (Fin 2 → Option MulSpec) => clampMulReq p.1 p.2)
      (encProd encNat encMulReq) encMulReq := by
  have hpair : ComputableInPolyTime
      (fun p : ℕ × (Fin 2 → Option MulSpec) => (p.1, (p.2 0, p.2 1)))
      (encProd encNat encMulReq)
      (encProd encNat (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmk : ComputableInPolyTime
      (fun p : Option MulSpec × Option MulSpec => mkMulReq p.1 p.2)
      (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)) encMulReq :=
    ComputableInPolyTime.of_eq fun _ => by simp [mkMulReq, encMulReq]
  exact hmk.comp ((by
    realize_ppt : ComputableInPolyTime
      (fun p : ℕ × Option MulSpec × Option MulSpec =>
        (clampMulOpt p.1 p.2.1, clampMulOpt p.1 p.2.2))
      (encProd encNat (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)))
      (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec))).comp hpair)

@[local fun_prop] private theorem computable_isQueryMul :
    ComputableInPolyTime isQueryMul encHComMulBackdoor encBool := by
  have h := encHComMulBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
    (g0 := fun _ : Unit × HComAndBackdoor => false)
    (g1 := fun _ : Unit × ℕ => true)
    (g2 := fun _ : Unit × (ℕ × Bool) => false)
    (g3 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g4 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g5 := fun _ : Unit × (ℕ × Fin 2) => false)
    (.const false) (.const true) (.const false) (.const false) (.const false) (.const false)
  exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComMulBackdoor => ((), x))
    encHComMulBackdoor (encProd encUnit encHComMulBackdoor))).of_enc_eq fun q => by
      cases q <;> rfl

@[local fun_prop] private theorem computable_isQueryAnd :
    ComputableInPolyTime isQueryAnd encHComMulBackdoor encBool := by
  have hand : ComputableInPolyTime
      (fun q : HComAndBackdoor => match q with | .queryAnd _ _ => true | _ => false)
      encHComAndBackdoor encBool := by
    have h := encHComAndBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
      (g0 := fun _ : Unit × HCom2Backdoor => false)
      (g1 := fun _ : Unit × (Fin 2 × ℕ) => true)
      (g2 := fun _ : Unit × (Fin 2 × ℕ) => false)
      (g3 := fun _ : Unit × (Fin 2 × ℕ) => false)
      (.const false) (.const true) (.const false) (.const false)
    exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComAndBackdoor => ((), x))
      encHComAndBackdoor (encProd encUnit encHComAndBackdoor))).of_enc_eq fun q => by
        cases q <;> rfl
  have h := encHComMulBackdoor_elim_polyTime (encP := encUnit) (encE := encBool)
    (g0 := fun p : Unit × HComAndBackdoor =>
      match p.2 with | .queryAnd _ _ => true | _ => false)
    (g1 := fun _ : Unit × ℕ => false)
    (g2 := fun _ : Unit × (ℕ × Bool) => false)
    (g3 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g4 := fun _ : Unit × (ℕ × Fin 2) => false)
    (g5 := fun _ : Unit × (ℕ × Fin 2) => false)
    (hand.comp (.snd _ _)) (.const false) (.const false)
    (.const false) (.const false) (.const false)
  exact (h.comp (by realize_ppt : ComputableInPolyTime (fun x : HComMulBackdoor => ((), x))
    encHComMulBackdoor (encProd encUnit encHComMulBackdoor))).of_enc_eq fun q => by
      cases q with
      | hcomAnd bq => cases bq <;> rfl
      | _ => rfl

@[local fun_prop] private theorem computable_clampMulStatusR :
    ComputableInPolyTime (fun p : ℕ × HComMulBackR => clampMulStatusR p.1 p.2)
      (encProd encNat encHComMulBackR) encHComMulBackR := by
  have h := encHComMulBackR_elim_polyTime (encP := encNat) (encE := encHComMulBackR)
    (g0 := fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd p.2)
    (g1 := fun p : ℕ × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
      HComMulBackR.mulStatus (clampMulReq p.1 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g2 := fun _ : ℕ × Unit => HComMulBackR.ack)
    (by realize_ppt) (by realize_ppt) (.const HComMulBackR.ack)
  exact h.of_enc_eq fun ⟨c, br⟩ => by cases br <;> rfl

@[local fun_prop] private theorem computable_clampAndQueryR :
    ComputableInPolyTime (fun p : ℕ × HComMulBackR => clampAndQueryR p.1 p.2)
      (encProd encNat encHComMulBackR) encHComMulBackR := by
  have hOut : ComputableInPolyTime (fun p : ℕ × HComAndOutput => match p.2 with
      | .andVerified s a b d =>
        if a < 6 * p.1 + 1 && b < 6 * p.1 + 1 then some (.andVerified s a b d) else none
      | o => some o) (encProd encNat encHComAndOutput) (encSilentOption encHComAndOutput) := by
    have hel := encHComAndOutput_elim_polyTime (encP := encNat)
      (encE := encSilentOption encHComAndOutput)
      (g0 := fun p : ℕ × ℕ => some (HComAndOutput.committed p.2))
      (g1 := fun p : ℕ × (List ℕ × Bool) => some (HComAndOutput.openedLin p.2.1 p.2.2))
      (g2 := fun p : ℕ × (Fin 2 × ℕ × ℕ × ℕ) =>
        if p.2.2.1 < 6 * p.1 + 1 && p.2.2.2.1 < 6 * p.1 + 1 then
          some (.andVerified p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) else none)
      (g3 := fun _ : ℕ × Unit => some HComAndOutput.aborted)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const (some HComAndOutput.aborted))
    exact hel.of_enc_eq fun ⟨c, o⟩ => by cases o <;> rfl
  have hOpt : ComputableInPolyTime
      (fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd (match p.2 with
        | some (.andVerified sender idA idB idD) =>
          if idA < 6 * p.1 + 1 && idB < 6 * p.1 + 1 then
            some (.andVerified sender idA idB idD)
          else none
        | o => o))
      (encProd encNat (encSilentOption encHComAndOutput)) encHComMulBackR := by
    have ho := ComputableInPolyTime.optionElimWithInput
      (encA := encProd encNat (encSilentOption encHComAndOutput)) (encB := encHComAndOutput)
      (encC := encSilentOption encHComAndOutput)
      (value := fun p : ℕ × Option HComAndOutput => p.2)
      (fallback := fun _ => none)
      (body := fun p o => match o with
        | .andVerified sender idA idB idD =>
          if idA < 6 * p.1 + 1 && idB < 6 * p.1 + 1 then
            some (HComAndOutput.andVerified sender idA idB idD)
          else none
        | o => some o)
      (by realize_ppt) (.const none) (hOut.comp (by
        realize_ppt : ComputableInPolyTime
          (fun x : (ℕ × Option HComAndOutput) × HComAndOutput => (x.1.1, x.2))
          (encProd (encProd encNat (encSilentOption encHComAndOutput)) encHComAndOutput)
          (encProd encNat encHComAndOutput)))
    exact (by realize_ppt : ComputableInPolyTime HComMulBackR.hcomAnd
      (encSilentOption encHComAndOutput) encHComMulBackR).comp
      (ho.of_enc_eq fun ⟨c, o⟩ => by cases o with | none => rfl | some val => cases val <;> rfl)
  have h := encHComMulBackR_elim_polyTime (encP := encNat) (encE := encHComMulBackR)
    (g0 := fun p : ℕ × Option HComAndOutput => HComMulBackR.hcomAnd (match p.2 with
      | some (.andVerified s a b d) =>
        if a < 6 * p.1 + 1 && b < 6 * p.1 + 1 then some (.andVerified s a b d) else none
      | o => o))
    (g1 := fun p : ℕ × ((Fin 2 → Option MulSpec) × Bool × (Fin 2 → Bool) × (Fin 2 → Bool)) =>
      HComMulBackR.mulStatus p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g2 := fun _ : ℕ × Unit => HComMulBackR.ack) hOpt (by realize_ppt) (.const HComMulBackR.ack)
  exact h.of_enc_eq fun ⟨c, br⟩ => congrArg encHComMulBackR (by
    cases br with
    | hcomAnd o =>
      cases o with
      | none => rfl
      | some v => cases v <;> rfl
    | _ => rfl)

@[local fun_prop] private theorem computable_agmwClampBackR :
    ComputableInPolyTime
      (fun p : ℕ × HComMulBackdoor × HComMulBackR => agmwClampBackR p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encHComMulBackdoor encHComMulBackR)) encHComMulBackR := by
  unfold agmwClampBackR
  realize_ppt

@[local fun_prop] private theorem computable_agmwClampSubR :
    ComputableInPolyTime
      (fun p : ℕ × RoutedNetQ 2 HComMulInput HComMulBackdoor ×
          RoutedNetR HComMulOutput HComMulBackR => agmwClampSubR p.1 p.2.1 p.2.2)
      (encProd encNat (encProd hcomMulIdealNetPort.query hcomMulIdealNetPort.reply))
      hcomMulIdealNetPort.reply := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × RoutedNetQ 2 HComMulInput HComMulBackdoor ×
          RoutedNetR HComMulOutput HComMulBackR =>
        p.2.1.getRight?.elim p.2.2 fun bq =>
          p.2.2.getRight?.elim p.2.2 fun br => Sum.inr (agmwClampBackR p.1 bq br))
      (encProd encNat (encProd (encSum hcomMulPartyPort.query hcomMulBackPort.query)
        (encSum hcomMulPartyPort.reply hcomMulBackPort.reply)))
      (encSum hcomMulPartyPort.reply hcomMulBackPort.reply) := by
    realize_ppt
  exact hbody.of_enc_eq fun ⟨_, q, r⟩ => by cases q <;> cases r <;> rfl

private theorem agmwClampSubAdv_steady {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible hcomMulIdealNetPort hcomMulIdealNetPort (agmwClampSubAdv cap) := by
  let iN := WordInterface.net hcomMulIdealNetPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iN.Channel) encBits
  have _ := hcomMulIdealNetPort.queryDecoder.computableInPolyTime
  have _ := hcomMulIdealNetPort.replyDecoder.computableInPolyTime
  have _ := hcomMulIdealNetPort.queryDecoder.computableInPolyTime.encoding_comp
  have _ := ComputableInPolyTime.encoding_comp computable_agmwClampSubR
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg)
    (query := fun x => hcomMulIdealNetPort.queryDecoder.decode x.2.1.2)
    (limit := fun x => x.1.replyBound) (.const _)
    (by
      unfold EArg encHandlerCall iN WordInterface.net
      realize_ppt)
    (by
      unfold EArg encHandlerCall
      fun_prop)
  let f : (PPTParam 2 × (iN.Channel × List Bool) × List Bool) → List Bool →
      List Bool × List Bool := fun x w =>
    (hcomMulIdealNetPort.reply (agmwClampSubR (cap x.1.secParam)
      (hcomMulIdealNetPort.queryDecoder.decode x.2.1.2)
      (hcomMulIdealNetPort.replyDecoder.decode w)), [])
  have hf : ComputableInPolyTime (fun pair => f pair.1 pair.2)
      (encProd EArg encBits) (encProd encBits encBits) := by
    unfold EArg encHandlerCall f
    realize_ppt
  let cert : PPTCertificate (agmwClampSubAdv cap) iN iN :=
    { codec := fun _ _ => punitWordCodec
      init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      handle := (hq.map_with (f := f) hf).of_eq fun ⟨p, req, _⟩ => by
        dsimp only [wordHandle, agmwClampSubAdv, StateT.run]
        simp only [ProbOracleComp.lowerWith_map, Functor.map_map]
        congr 1
        funext r
        simp only [f, iN, WordInterface.net, hcomMulIdealNetPort.replyDecoder.decode_enc]
        rfl
      normalize := ComputableInPolyTime.const []
      growth := fun _ _ => 0
      growth_poly := .const 0
      preserve := fun _ _ _ _ hx => by
        dsimp only [wordHandle, agmwClampSubAdv] at hx
        supp_cases hx with ⟨_, _, rfl⟩
        exact le_rfl }
  refine ⟨⟨cert, fun _ _ _ => le_rfl⟩,
    fun _ req => (hcomMulIdealNetPort.query
      (hcomMulIdealNetPort.queryDecoder.decode req)).length + 1, by realize_ppt,
    fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

/-- Uniform strict-PPT certificate for `agmwClampedSimWord cap` over `authGMWIdealNetPort 2` and
`agmwRealNetPort` whenever `cap` is polynomial-time computable from unary `κ` to binary `encNat`. -/
theorem agmwClampedSimWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (agmwClampedSimWord cap).IsPPT (authGMWIdealNetPort 2) agmwRealNetPort :=
  isPPT_compSim_authGMW2SimWord hcap
    ((agmwClampSubAdv_steady hcap).hybridSim (authGMWPartyPort 2) agmwNetPort)

/-! ### Clamped linear reply bound -/

private theorem length_clampMulOpt_le (c : ℕ) (o : Option MulSpec) :
    (encSilentOption encMulSpec (clampMulOpt c o)).length ≤
      8 * (encNat (6 * c + 1)).length + 12 := by
  rcases o with _ | sp
  · simp [clampMulOpt, encSilentOption]
  · simp only [clampMulOpt]
    split_ifs with h
    · simp only [MulSpec.inBounds, decide_eq_true_eq] at h
      have h1 := length_encNat_mono h.1.le
      have h2 := length_encNat_mono h.2.1.le
      have h3 := length_encNat_mono h.2.2.1.le
      have h4 := length_encNat_mono h.2.2.2.1.le
      rw [encOption_some, encMulSpec_apply]
      enc_len [encMulSpecFields, encProd_apply]
    · simp [encSilentOption]

private theorem length_clampMulStatusR_queryMul_le (c mId : ℕ)
    (req : Fin 2 → Option MulSpec) (sh : Bool) (del ab : Fin 2 → Bool) :
    (hcomMulBackPort.reply (clampMulStatusR c (.mulStatus req sh del ab))).length ≤
      32 * (hcomMulBackPort.query (.queryMul mId)).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  have h0 := length_clampMulOpt_le c (req 0)
  have h1 := length_clampMulOpt_le c (req 1)
  have hmr : (encMulReq (clampMulReq c req)).length = (encProd (encSilentOption encMulSpec)
      (encSilentOption encMulSpec) (clampMulOpt c (req 0), clampMulOpt c (req 1))).length := rfl
  enc_len [clampMulStatusR, hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply,
    encHComMulBackR_toSum, encHComMulBackRPayload, encBitString_apply, List.length_ofFn,
    encProd_apply] at hmr ⊢

private theorem length_clampAndVerified_le (c : ℕ) (sender : Fin 2) (idA idB idD : ℕ) :
    (hcomMulBackPort.reply
      (clampAndQueryR c (.hcomAnd (some (.andVerified sender idA idB idD))))).length ≤
      32 * (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length +
        64 * (encNat (6 * c + 1)).length + 128 := by
  dsimp only [clampAndQueryR]
  split_ifs with hlt
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    have ha := length_encNat_mono hlt.1.le
    have hb := length_encNat_mono hlt.2.le
    enc_len [hcomMulBackPort, WordPort.ofDecoder, encHComMulBackR_apply,
      encHComMulBackR_toSum, encHComMulBackRPayload, encOption_some, encHComAndOutput_apply,
      encHComAndOutput_toSum, encHComAndOutputPayload, encHComMulBackdoor_apply,
      encHComMulBackdoor_toSum, encHComMulBackdoorPayload, encHComAndBackdoor_apply,
      encHComAndBackdoor_toSum, encHComAndBackdoorPayload, encProd_apply]
  · exact le_trans (by decide : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 128)
      (Nat.le_add_left _ _)

private theorem length_reply_agmwClampBackR_le (c : ℕ) (s : HComMulWordState)
    (bq : HComMulBackdoor) :
    (hcomMulBackPort.reply (agmwClampBackR c bq (agmwSimStepBackdoorWord bq s).1)).length ≤
      32 * (hcomMulBackPort.query bq).length + 64 * (encNat (6 * c + 1)).length + 128 := by
  have hle {k r} (h : (hcomMulBackPort.reply r).length ≤ 128) := h.trans (Nat.le_add_left 128 k)
  cases bq with
  | computeMul _ _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ =>
    exact hle (r := .ack) (by decide)
  | queryMul mId =>
    dsimp only [agmwSimStepBackdoorWord, HComMulWordState.stepBackdoorWith]
    split_ifs <;> exact length_clampMulStatusR_queryMul_le c mId _ _ _ _
  | hcomAnd bq' =>
    change (hcomMulBackPort.reply (agmwClampBackR c (.hcomAnd bq')
      (.hcomAnd (s.hcomAnd.stepBackdoor bq').1))).length ≤ _
    rw [congrArg Prod.fst (HComAndWordState.stepBackdoor_toHComAndState bq' s.hcomAnd)]
    cases bq' with
    | hcom bq'' =>
      have h2 := length_encHCom2WordState_reply_stepBackdoor_le bq'' s.hcomAnd.hcom
      simp only [HComAndState.stepBackdoor, HComAndWordState.toHComAndState_hcom,
        ← congrArg Prod.fst (HCom2WordState.stepBackdoor_toHCom2State bq'' s.hcomAnd.hcom),
        agmwClampBackR, isQueryMul, isQueryAnd, Bool.false_eq_true, ↓reduceIte]
      cases ho : (s.hcomAnd.hcom.stepBackdoor bq'').1 with
      | none => exact hle (r := .hcomAnd none) (by decide)
      | some v =>
        rw [ho] at h2
        cases v <;> enc_len [hcomMulBackPort, WordPort.ofDecoder, Option.map_some, HComOutput.toAnd,
          encOption_some, encHComMulBackR_apply, encHComMulBackR_toSum, encHComAndOutput_apply,
          encHComAndOutput_toSum, encHComOutput_apply, encHComOutput_toSum,
          encHComMulBackdoor_apply, encHComMulBackdoor_toSum, encHComAndBackdoor_apply,
          encHComAndBackdoor_toSum, encUnit_apply, encProd_apply] at h2 ⊢
    | deliverAnd sender idD | abortAnd sender idD =>
      dsimp only [HComAndState.stepBackdoor]
      cases s.hcomAnd.toHComAndState.andSlots sender idD <;> (try split_ifs) <;>
        exact hle (r := .hcomAnd none) (by decide)
    | queryAnd sender idD =>
      dsimp only [HComAndState.stepBackdoor]
      rcases s.hcomAnd.toHComAndState.andSlots sender idD with _ | ⟨a, b⟩ | ⟨a, b⟩ | _
      · split_ifs <;> first
          | exact hle (r := .hcomAnd (some .aborted)) (by decide)
          | exact hle (r := .hcomAnd none) (by decide)
      · exact length_clampAndVerified_le c sender a b idD
      · exact length_clampAndVerified_le c sender a b idD
      · exact hle (r := .hcomAnd (some .aborted)) (by decide)

/-- State-independent linear-in-query reply-length bound for `agmwClampedSimWord cap`: from every
(possibly unreachable) simulator state `s` and against arbitrary oracle replies, every supported
reply to `q` encodes under `agmwRealNetPort` in at most
`32 * (agmwRealNetPort.query q).length + 64 * (encNat (6 * cap κ + 1)).length + 140` bits (no
computability or growth hypothesis on `cap`). -/
theorem agmwClampedSimWord_reply_le (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) (s : (agmwClampedSimWord cap κ C).State)
    {y : AGMWRealR × (agmwClampedSimWord cap κ C).State}
    (hy : y ∈ OracleComp.support (((agmwClampedSimWord cap κ C).handle q).run s)) :
    (agmwRealNetPort.reply y.1).length ≤
      32 * (agmwRealNetPort.query q).length + 64 * (encNat (6 * cap κ + 1)).length + 140 := by
  rcases s with ⟨u, sS⟩
  have hle {k r} (h : (agmwRealNetPort.reply r).length ≤ 140) := h.trans (Nat.le_add_left 140 k)
  have hpass (f : AGMWRealR → AGMWRealR) (hf : ((hybridSim (agmwClampSubAdv cap) κ C).handle q).run
      u = (fun r => (f r, u)) <$> queryNet q) :
      ∃ z ∈ OracleComp.support (((authGMW2SimWord cap κ C).handle q).run sS), y.1 = f z.1 := by
    change y ∈ OracleComp.support (Equiv.prodAssoc _ _ _ <$>
      (authGMW2SimWord cap κ C).runFrom _ sS) at hy
    rw [hf, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map] at hy
    exact (OracleComp.mem_supportWith_map_iff.mp hy).imp fun _ ⟨hz, h⟩ => ⟨hz, h ▸ rfl⟩
  rcases q with pq | nq | subQ
  · obtain ⟨_, hz, hy1⟩ := hpass outerReply
      ((StateT.run_lift _ u).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _)))
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    exact hy1 ▸ hle (r := .inl none) (by decide)
  · obtain ⟨_, hz, hy1⟩ := hpass outerReply
      ((StateT.run_lift _ u).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _)))
    dsimp only [authGMW2SimWord, StateT.run] at hz
    supp_cases hz with ⟨_, _, rfl⟩
    exact hy1 ▸ hle (r := .inr (.inl .ack)) (by decide)
  · rcases u with ⟨⟩
    obtain ⟨_, hz, hy1⟩ := hpass (fun r => .inr (.inr (agmwClampSubR (cap κ) subQ (subReply r))))
      (by
        refine (congrArg liftSubNet (StateT.run_map _ _ _)).trans ?_
        refine (congrArg liftSubNet (Functor.map_map _ _ _)).trans ?_
        refine (OracleComp.interpret_map _ _ _).trans ?_
        dsimp only [queryNet, ProbOracleComp.query]
        rw [OracleComp.interpret_query]
        exact Functor.map_map _ _ _)
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    rw [hy1]
    rcases subQ with ⟨i, x⟩ | bq
    · simp only [routedPure_inl, subReply, agmwClampSubR]
      split_ifs
      · have h := HComMulWordState.length_reply_stepInput_le i x sS.hm
        enc_len [agmwRealNetPort, agmwCompNetPort, WordPort.sum, hcomMulIdealNetPort]
      · exact hle (r := .inr (.inr (.inl none))) (by decide)
    · have h := length_reply_agmwClampBackR_le (cap κ) sS.hm bq
      enc_len [routedPure_inr, subReply, agmwClampSubR, agmwRealNetPort, agmwCompNetPort,
        WordPort.sum, hcomMulIdealNetPort]

private theorem polynomiallyBounded_clampedOffset {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolynomiallyBounded (fun κ => 64 * (encNat (6 * cap κ + 1)).length + 140) := by
  obtain ⟨c, d, hcd⟩ := (by realize_ppt :
    ComputableInPolyTime (fun κ => 6 * cap κ + 1) encUnary encNat).polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hcd
  exact .of_forall_le (64 * c + 140) d fun κ => by
    nlinarith [hcd κ, Nat.one_le_pow d (κ + 1) (Nat.succ_pos κ)]

/-! ### Reachable `HComMulState` slot-bounds invariant and exact execution equivalence -/

private def AndInBounds (m : ℕ) : AndSlotState → Prop
  | .pending a b | .verified a b => a < m ∧ b < m
  | _ => True

private structure HComMulSlotsInBounds (m : ℕ) (s : HComMulState) : Prop where
  bank_cap : ∀ j : Fin 2, (s.hcomAnd.hcom.bank j).cap = m
  bank_bits : ∀ j : Fin 2, ∀ id b, (s.hcomAnd.hcom.bank j).bits id = some b → id < m
  and_bounds : ∀ sender : Fin 2, ∀ idD : ℕ, AndInBounds m (s.hcomAnd.andSlots sender idD)
  req_bounds : ∀ mId : ℕ, ∀ j : Fin 2, ∀ sp : MulSpec,
    (s.mulSlots mId).req j = some sp → sp.inBounds m = true

private theorem hcomMulSlots_setMul {m mId : ℕ} {s : HComMulState} {slot : MulSlot}
    (h : HComMulSlotsInBounds m s)
    (hreq : ∀ j sp, slot.req j = some sp → sp.inBounds m = true) :
    HComMulSlotsInBounds m (s.setMul mId slot) :=
  { h with
    req_bounds := fun k j sp hsp => by
      by_cases hk : k = mId
      · exact hreq j sp (by simpa [HComMulState.setMul, hk] using hsp)
      · exact h.req_bounds k j sp (by simpa [HComMulState.setMul, hk] using hsp) }

private theorem hcomMulSlots_setBankBit {m id : ℕ} {s : HComMulState}
    (h : HComMulSlotsInBounds m s) (i : Fin 2) (hid : id < m) (b : Bool) :
    HComMulSlotsInBounds m (s.setBankBit i id b) where
  bank_cap j := (s.setBankBit_bank_cap i id b j).trans (h.bank_cap j)
  bank_bits j k v hv := by
    by_cases hj : j = i
    · subst hj
      by_cases hk : k = id
      · exact hk ▸ hid
      · exact h.bank_bits j k v (by simpa [HComMulState.setBankBit, hk] using hv)
    · exact h.bank_bits j k v (by rwa [s.setBankBit_bank_of_ne hj] at hv)
  and_bounds := h.and_bounds
  req_bounds := h.req_bounds

private theorem hcomMulSlots_setAnd {m idD : ℕ} {s : HComMulState} {v : AndSlotState}
    (h : HComMulSlotsInBounds m s) (sender : Fin 2) (hv : AndInBounds m v) :
    HComMulSlotsInBounds m { s with hcomAnd := s.hcomAnd.setAnd sender idD v } :=
  { h with
    and_bounds := fun k d => by
      by_cases hk : k = sender <;> by_cases hd : d = idD <;>
        simp only [HComAndState.setAnd, Function.update_apply, hk, hd, ↓reduceIte]
      · exact hv
      · exact h.and_bounds sender d
      · exact h.and_bounds k idD
      · exact h.and_bounds k d }

section
open HComMulState

private theorem hcomMulSlots_stepInput {m : ℕ} {s : HComMulState}
    (h : HComMulSlotsInBounds m s) (i : Fin 2) (x : HComMulInput) :
    HComMulSlotsInBounds m (s.stepInput i x).2 := by
  cases x with
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ | queryMul _ =>
    simpa only [stepInput_queryCommit_snd, stepInput_queryOpen_snd, stepInput_queryAnd_snd,
      stepInput_queryMul_snd] using h
  | commit id b =>
    dsimp only [stepInput, stepHComAnd, HComAndState.stepInput, HCom2State.stepInput,
      HComState.stepSender]
    split_ifs with hok
    · exact hcomMulSlots_setBankBit h i (h.bank_cap i ▸ by simp_all) b
    · simpa only [Function.update_eq_self] using h
  | openLin ids =>
    refine ⟨fun j => (s.hcomAnd.stepInput_cap i (.openLin ids) j).trans (h.bank_cap j),
      fun j k v hv => h.bank_bits j k v ?_, h.and_bounds, h.req_bounds⟩
    by_cases hj : j = i <;> simp_all [stepInput, stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, apply_ite Prod.snd, apply_ite HComState.bits]
  | proveAnd a b d =>
    dsimp only [stepInput, stepHComAnd, HComAndState.stepInput]
    split_ifs with hok <;> try exact h
    obtain ⟨_, _, ha, hb, _⟩ := exists_bits_of_bitsAndHolds ((Bool.and_eq_true _ _).mp hok).2
    exact hcomMulSlots_setAnd h i ⟨h.bank_bits i a _ ha, h.bank_bits i b _ hb⟩
  | reqMul mId sp =>
    dsimp only [stepInput]
    split_ifs with hok <;> try exact h
    refine hcomMulSlots_setMul h fun j sp' hsp => ?_
    by_cases hj : j = i <;> simp_all [cap, h.bank_cap 0, h.req_bounds mId j sp']

private theorem hcomMulSlots_stepBackdoor {m : ℕ} {s : HComMulState}
    (h : HComMulSlotsInBounds m s) (bq : HComMulBackdoor) {y : HComMulBackR × HComMulState}
    (hy : y ∈ (s.stepBackdoor bq).eval.support) :
    HComMulSlotsInBounds m y.2 := by
  match bq with
  | .hcomAnd (.hcom q) =>
    supp_cases hy [stepBackdoor]
    exact ⟨fun j => (s.hcomAnd.stepBackdoor_cap (.hcom q) j).trans (h.bank_cap j),
      fun j k v hv => h.bank_bits j k v (s.hcomAnd.stepBackdoor_bits (.hcom q) j ▸ hv),
      h.and_bounds, h.req_bounds⟩
  | .hcomAnd (.queryAnd i d) | .hcomAnd (.deliverAnd i d) | .hcomAnd (.abortAnd i d) =>
    supp_cases hy [stepBackdoor, HComAndState.stepBackdoor]
    cases hs : s.hcomAnd.andSlots i d <;> (try split_ifs) <;> (try exact h) <;>
      exact hcomMulSlots_setAnd h i (by first | trivial | exact (hs ▸ h.and_bounds i d : _ ∧ _))
  | .queryMul _ | .abortMul _ _ | .computeMul _ _ | .deliverMul _ _ | .commitMulOut _ _ =>
    dsimp only [stepBackdoor, abortMulSlot] at hy
    repeat' split at hy
    all_goals supp_cases hy
    all_goals try (first | exact h | exact hcomMulSlots_setMul h (h.req_bounds _))
    all_goals
      have hsp := of_decide_eq_true (h.req_bounds _ 0 _ ‹_›)
      refine hcomMulSlots_setBankBit (hcomMulSlots_setMul h ?_) _ (by omega) _
      exact h.req_bounds _

private theorem agmwClampBackR_stepBackdoor_eq {c : ℕ} {s : HComMulState}
    (h : HComMulSlotsInBounds (6 * c + 1) s) (bq : HComMulBackdoor)
    {β : Type} (g : HComMulBackR → HComMulState → β) :
    (s.stepBackdoor bq).eval.map (fun p => g (agmwClampBackR c bq p.1) p.2) =
      (s.stepBackdoor bq).eval.map (fun p => g p.1 p.2) := by
  match bq with
  | .queryMul mId =>
    have hopt (j : Fin 2) : clampMulOpt c ((s.mulSlots mId).req j) = (s.mulSlots mId).req j := by
      cases hq : (s.mulSlots mId).req j <;> simp [clampMulOpt, h.req_bounds mId j, hq]
    dsimp only [stepBackdoor]
    split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map, agmwClampBackR, isQueryMul,
      ↓reduceIte, clampMulStatusR, clampMulReq, hopt, mkMulReq] <;>
      congr 3 <;> exact funext fun j => by fin_cases j <;> rfl
  | .hcomAnd (.queryAnd snd d) =>
    have hbd := h.and_bounds snd d
    cases hs : s.hcomAnd.andSlots snd d <;> simp_all [stepBackdoor, HComAndState.stepBackdoor,
      agmwClampBackR, isQueryMul, isQueryAnd, clampAndQueryR, AndInBounds]
  | .hcomAnd (.hcom _) | .hcomAnd (.deliverAnd _ _) | .hcomAnd (.abortAnd _ _)
  | .computeMul _ _ | .commitMulOut _ _ | .deliverMul _ _ | .abortMul _ _ => rfl

end

open Machine ProbOracleComp in
private theorem eval_exec_fHComMul_clampSubAdv_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComMul (authGMW2MulCap cap)).toProtocol (agmwClampSubAdv cap) C Z κ z).eval =
      (exec (fHComMul (authGMW2MulCap cap)).toProtocol (dummyAdversary 2 _ _) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  let F := (fHComMul (authGMW2MulCap cap)).toProtocol
  let R := corruptRouter C (F κ C)
  let Inv := HComMulSlotsInBounds (6 * cap κ + 1)
  let mkS (s : R.State) : (execMachine F (agmwClampSubAdv cap) κ C).State := (PUnit.unit, s)
  refine eval_run_eq_of_kernel _ (corruptRouter C (F κ C)) Inv (fun s => PMF.pure (mkS s))
    (fun q s hinv => ?_) (fun q s hinv y hy => ?_) (by simp [execMachine, comp, liftAdversary,
      liftRight, agmwClampSubAdv, corruptRouter, F, fHComMul, IdealFunctionality.toProtocol, mkS])
    (fun s hs => ?_) (Z κ z)
  · simp only [PMF.pure_bind, PMF.pure_map]
    rcases q with ⟨i, x⟩ | rq
    · by_cases hi : i ∈ C
      · simp [hi]
      · exact ((congrArg closeEval (execMachine_handle_inl_of_notMem F _ κ C hi x (mkS s))).trans
          (closeEval_map _ _)).trans (congrArg (PMF.map (Prod.map id mkS))
            ((closeEval_corruptRouter_inl C (F κ C) i x s).trans (ite_eq_right hi)).symm)
    · rw [execMachine_handle_inr, closeEval_map, closeEval_runFrom_liftNet]
      refine (congrArg (PMF.map _) (runWith_map _ _ (queryNet rq) s)).trans ?_
      refine (congrArg (PMF.map _) (congrArg (PMF.map _) (runWith_query _ rq s))).trans ?_
      refine (PMF.map_comp _ _ _).trans ?_
      rcases rq with _ | bq <;> try rfl
      have hcr := (closeEval_corruptRouter_inr_inr C (F κ C) bq s).trans
        (congrArg (PMF.map _) (closeEval_sample (s.stepBackdoor bq)))
      refine (congrArg (PMF.map _) hcr).trans ((PMF.map_comp _ _ _).trans ?_)
      refine (agmwClampBackR_stepBackdoor_eq hinv bq fun r s' => (Sum.inr r, mkS s')).trans ?_
      exact ((congrArg (PMF.map (Prod.map id mkS)) hcr).trans (PMF.map_comp _ _ _)).symm
  · refine corruptRouter_invariant_of_mem_support_runFrom C (F κ C) (fun a b => Inv a → Inv b)
      (fun _ => id) (fun h₁ h₂ => h₂ ∘ h₁) (fun q₀ s₀ r hr hs₀ => ?_)
      (query q) s (by rwa [runFrom_query]) hinv
    have hm {α} {c : ProbComp α} {x : α} := Eq.mp (congrArg (x ∈ ·.support) (closeEval_sample c))
    rcases q₀ with ⟨i, x⟩ | bq
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff (s₀.stepInput i x) r).mp
        (hm (c := pure _) hr)) ▸ hcomMulSlots_stepInput hs₀ i x
    · exact hcomMulSlots_stepBackdoor hs₀ bq (hm hr)
  · obtain rfl := (PMF.mem_support_pure_iff (HComMulState.init (6 * cap κ + 1) C) s).mp hs
    exact ⟨fun _ => rfl, fun _ _ _ h => (nomatch h), fun _ _ => trivial, fun _ _ _ h => (nomatch h)⟩

/-- Exact execution equivalence between `compSim (agmwClampedSimWord cap) A` and
`compSim (authGMW2SimWord cap) A` against `(fAuthGMWWord 2 cap).toProtocol`, for every capacity
schedule `cap`, arbitrary (possibly unbounded) adversary `A`, static corruption set `C`,
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_agmwClampedSimWord_eq (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 2 cap).toProtocol (compSim (agmwClampedSimWord cap) A) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z).eval := by
  unfold agmwClampedSimWord
  rw [exec_compSim, exec_compSim, exec_compSim, ← eval_exec_authGMW2Word_dummy_eq,
    ← exec_eq_exec_dummy, authGMW2WordProtocol, eval_exec_compose_hybridSim,
    eval_exec_fHComMulWord_eq, eval_exec_fHComMul_clampSubAdv_eq, ← eval_exec_fHComMulWord_eq,
    ← exec_compose_dummy, ← authGMW2WordProtocol, ← eval_exec_authGMW2Word_dummy_eq]

/-! ### Main `Profile.execCut` emulation and closed `IsPPT` theorems -/

private theorem authGMW2_execCut_clamped_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (agmwClampedSimWord cap) A) where
  eligible := ⟨hA.2.isPPT_compSim_of_linearReply_poly hA.1 (agmwClampedSimWord_isPPT hcap) 32 _
    (polynomiallyBounded_clampedOffset hcap) fun p q s _ hy =>
      agmwClampedSimWord_reply_le cap p.secParam p.corrupted q s
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy), trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fAuthGMWWord_compSim_of_cost 2 cap (agmwClampedSimWord_isPPT hcap)
    hA.1 hA.2 C Z hZ.2⟩
  close C Z _ := .of_eval_eq fun _ _ => by rw [exec_eq_exec_dummy, eval_exec_authGMW2Word_dummy_eq,
    ← exec_compSim, ← eval_exec_agmwClampedSimWord_eq]

/-- Intermediate synchronous-barrier step of `#1212` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2020]; `#1212`, `#5293`, and `#10521` remain
open; two-party, single-session, static-corruption `C : Finset (Fin 2)`, pull-based word-port model
over ideal `fHComMulWord (authGMW2MulCap cap)`, inheriting `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, atomic `agmwSetReadyWord`, and `Finset.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`, plus `AdversaryRequestCostBounded` adversaries `#5293` and a polynomial-time
computable unary bound on the environment's total `WordInterface.requestCost` `#10521`):
`Computational.EmulatesOn` of `(fAuthGMWWord 2 cap).toProtocol` by `authGMW2WordProtocol cap` from
`authGMW2ExecCutSource control` to the execution-capped target `authGMWExecCutTarget 2 cap control`,
for every polynomial-time `cap` and without `SteadyAdversaryAdmissible`. -/
theorem authGMW2_execCut_emulatesOn_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2ExecCutSource control) (authGMWExecCutTarget 2 cap control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol :=
  fun _ hA => ⟨_, authGMW2_execCut_clamped_witness hcap control hA⟩

/-- Intermediate synchronous-barrier step of `#1212` (same pull-based word-port boundary as
`authGMW2_execCut_emulatesOn_of_syncBarrier`, not ITM UC [Canetti2020]; `authGMW2SimWord` mirrors
`authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` barrier, `C`-branching, and
`Finset.Nonempty`-gated `AGMWNetQ.abort`, with `AdversaryRequestCostBounded` on `A` `#5293` and a
polynomial-time computable unary bound on `Z`'s total `WordInterface.requestCost` `#10521`; `#1212`,
`#5293`, and `#10521` remain open): closed ideal-world strict-PPT output law for
`(fAuthGMWWord 2 cap).toProtocol` paired with `compSim (authGMW2SimWord cap) A`, without
`SteadyAdversaryAdmissible`. -/
theorem isPPT_ideal_exec_authGMW2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : (authGMW2ExecCutSource control).Tests (authGMWPartyPort 2) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z) :=
  let w := authGMW2_execCut_clamped_witness hcap control hA
  (w.isPPT_ideal_exec rfl (fun _ => execCap_fAuthGMWWord_of_cost 2 cap w.eligible.1 C Z hZ.2)
    (WordPort.computable_partyIndex (authGMWInputPort 2)) (fAuthGMWWord_isPPT 2 hcap).toProtocol
    hZ).congr fun κ z => eval_exec_agmwClampedSimWord_eq cap A C Z κ z

/-- Intermediate synchronous-barrier step of `#1212` (same pull-based word-port boundary as
`authGMW2_execCut_emulatesOn_of_syncBarrier`, not ITM UC [Canetti2020]; `authGMW2WordProtocol` runs
over ideal `fHComMulWord (authGMW2MulCap cap)` and retains `authGMW2HybridWord`'s monolithic
`AGMWNetQ.finalizeWire` barrier, `C`-branching, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, with
`AdversaryRequestCostBounded` on `A` `#5293` and a polynomial-time computable unary bound on `Z`'s
total `WordInterface.requestCost` `#10521`; `#1212`, `#5293`, and `#10521` remain open): closed
real-world strict-PPT output law for `authGMW2WordProtocol cap` paired with any
`authGMW2ExecCutSource`-eligible adversary `A` and tested environment `Z`, without
`SteadyAdversaryAdmissible`. -/
theorem isPPT_real_exec_authGMW2_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2ExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : (authGMW2ExecCutSource control).Tests (authGMWPartyPort 2) control A C Z) :
    IsPPT encBool (fun κ z => exec (authGMW2WordProtocol cap) A C Z κ z) :=
  (isPPT_ideal_exec_authGMW2_execCut hcap control hA C hZ).congr fun κ z => by
    rw [exec_compSim, ← eval_exec_authGMW2Word_dummy_eq, ← exec_eq_exec_dummy]

end Cslib.Crypto.Protocols.UC

end
