/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT of the Simulator for the Explicit-Broadcast Authenticated-GMW Protocol

Intermediate step of `#1212` in this library's constant-party, static-corruption, pull-based
word-port UC model (no equivalence with interactive Turing machine UC [Canetti2020] is claimed;
general-adversary composition remains restricted to `SteadyAdversaryAdmissible`, `#5293`). For every
fixed `n ≥ 1` (`[NeZero n]`, including `n = 1` via `AuthGMWBCRelay.peekSim` and
`AuthGMWBCRelay.relayOne`) and every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to
binary `encNat`, both `authGMWBCRelay n cap` and `authGMWSimWordOfBC n cap` are
`SteadyAdversaryAdmissible`. In particular `authGMWSimWordOfBC n cap` is uniform strict PPT,
composes with every steady adversary, and can itself be placed beneath an outer protocol's
simulator.

When slot `0` (`fMultiBCWord`) of `authGMWHybridWordOfBC n cap` is replaced by a realizing protocol
with a steady simulator, `isPPT_compSim_singleSlotSim_authGMWSimWordOfBC` certifies the resulting
composed simulator with no reply bound on the slot simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWBCRelay`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWSimWordOfBC`: steadiness for all fixed
  `n ≥ 1`.
* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMWSimWordOfBC`: strict PPT of the simulator and of
  its composition with any steady adversary.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_singleSlotSim_authGMWSimWordOfBC`: strict PPT after
  replacing slot `0` (`fMultiBCWord`) via `singleSlotSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  background context for UC simulator composition, adapted here to this library's word-port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM AuthGMWBCRelay

private abbrev Sim1 := ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput
  (AuthGMWBackQ 1) (AuthGMWBackR 1) (AuthGMWRealQ 1) (AuthGMWRealR 1)

private theorem wordHandle_peekSim_eq (S : Sim1) (codec : StateCodec S) (p : PPTParam 1)
    (w sw : List Bool) :
    wordHandle (peekSim S) (WordInterface.net (authGMWIdealNetPort 1))
        (WordInterface.net peekNetPort) codec p ((), w) sw =
      if w.headD false then
        (fun res : List Bool × List Bool => (true :: res.1, res.2)) <$>
          wordHandle S (WordInterface.net (authGMWIdealNetPort 1))
            (WordInterface.net (authGMWRealNetPort 1)) codec p ((), w.tail) sw
      else
        (fun r => (false :: (authGMWIdealNetPort 1).reply r,
            (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode sw))) <$>
          ProbOracleComp.lowerWith (WordInterface.net (authGMWIdealNetPort 1)) p.replyBound
            (queryNet ((authGMWIdealNetPort 1).queryDecoder.decode w.tail)) := by
  let iI := WordInterface.net (authGMWIdealNetPort 1)
  let c := codec p.secParam p.corrupted
  change (fun res : PeekR × (S p.secParam p.corrupted).State =>
      (peekNetPort.reply res.1, c.enc res.2)) <$>
    ProbOracleComp.lowerWith iI p.replyBound
      (((peekSim S p.secParam p.corrupted).handle
        (peekNetPort.queryDecoder.decode w)).run (c.decode sw)) = _
  by_cases h : w.headD false = true
  · have hq : peekNetPort.queryDecoder.decode w =
        .inr ((authGMWRealNetPort 1).queryDecoder.decode w.tail) := ite_eq_left h
    rw [hq, ite_eq_left h]
    dsimp only [wordHandle, peekSim, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · have hq : peekNetPort.queryDecoder.decode w =
        .inl ((authGMWIdealNetPort 1).queryDecoder.decode w.tail) := ite_eq_right h
    rw [hq, ite_eq_right h]
    dsimp only [peekSim, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    rfl

private theorem oppt_peekSim_handle {S : Sim1}
    (cert : PPTCertificate S (WordInterface.net (authGMWIdealNetPort 1))
      (WordInterface.net (authGMWRealNetPort 1))) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 1) (encFinite (WordInterface.net peekNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (peekSim S) (WordInterface.net (authGMWIdealNetPort 1))
        (WordInterface.net peekNetPort) cert.codec x.1 x.2.1 x.2.2) := by
  let Call := PPTParam 1 × (Unit × List Bool) × List Bool
  let iI := WordInterface.net (authGMWIdealNetPort 1)
  let eCall := encHandlerCall (encPPTParam 1)
    (encFinite (WordInterface.net peekNetPort).Channel) encBits
  have hprep : ComputableInPolyTime (fun x : Call => (x.1, ((), x.2.1.2.tail), x.2.2)) eCall
      (encHandlerCall (encPPTParam 1)
        (encFinite (WordInterface.net (authGMWRealNetPort 1)).Channel) encBits) := by realize_ppt
  have hright := (cert.handle.preprocess hprep).map
    (by realize_ppt : ComputableInPolyTime (fun res : List Bool × List Bool =>
      (true :: res.1, res.2)) (encProd encBits encBits) (encProd encBits encBits))
  have hq : ComputableInPolyTime (fun x : Call => (authGMWIdealNetPort 1).query
      ((authGMWIdealNetPort 1).queryDecoder.decode x.2.1.2.tail)) eCall encBits :=
    (authGMWIdealNetPort 1).queryDecoder.computableInPolyTime.encoding_comp.comp (by realize_ppt)
  have hlim : ComputableInPolyTime (fun x : Call => x.1.replyBound) eCall encUnary := by realize_ppt
  let ret : Call → List Bool → List Bool × List Bool := fun x w =>
    (false :: (authGMWIdealNetPort 1).reply ((authGMWIdealNetPort 1).replyDecoder.decode w),
      (cert.codec x.1.secParam x.1.corrupted).enc
        ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))
  have hret : ComputableInPolyTime (fun y : Call × List Bool => ret y.1 y.2)
      (encProd eCall encBits) (encProd encBits encBits) := by
    have hrep := (authGMWIdealNetPort 1).replyDecoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd eCall encBits)
    have hst : ComputableInPolyTime (fun y : Call × List Bool =>
        (cert.codec y.1.1.secParam y.1.1.corrupted).enc
          ((cert.codec y.1.1.secParam y.1.1.corrupted).decode y.1.2.2))
        (encProd eCall encBits) encBits :=
      cert.normalize.comp (g := fun y : Call × List Bool => (y.1.1, y.1.2.2)) (by realize_ppt)
    dsimp only [Function.comp_def] at hrep
    realize_ppt [ret]
  have hleft := iI.isOraclePPTOn_lowerWith_queryBind (ea := eCall)
    (lim := fun x : Call => x.1.replyBound)
    (q := fun x : Call => (authGMWIdealNetPort 1).queryDecoder.decode x.2.1.2.tail)
    (k := fun x w => pure (ret x w)) (.const ()) hq hlim (iI.isOraclePPTOn_lowerWith_pure hret)
  refine (IsOraclePPTOn.cond
    (condition := fun x : Call => x.2.1.2.headD false)
    (by realize_ppt) hright hleft).of_eq fun x => ?_
  refine Eq.trans ?_ (wordHandle_peekSim_eq S cert.codec x.1 x.2.1.2 x.2.2).symm
  split_ifs
  · rfl
  · refine (congrArg (ProbOracleComp.lowerWith iI _) (bind_congr fun r => ?_)).trans
      ((congrArg (ProbOracleComp.lowerWith iI _) (bind_pure_comp _ _)).trans
        (ProbOracleComp.lowerWith_map _ _ _ _))
    exact congrArg (fun r' => pure (false :: (authGMWIdealNetPort 1).reply r', _))
      ((authGMWIdealNetPort 1).replyDecoder.decode_enc r)

private theorem steadyAdversaryAdmissible_peekSim {S : Sim1}
    (hS : SteadyAdversaryAdmissible (authGMWIdealNetPort 1) (authGMWRealNetPort 1) S) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort 1) peekNetPort (peekSim S) := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ := hS
  let iI := WordInterface.net (authGMWIdealNetPort 1)
  have htail : ComputableInPolyTime (fun x : PPTParam 1 × List Bool => (x.1, x.2.tail))
      (encProd (encPPTParam 1) encBits) (encProd (encPPTParam 1) encBits) := by realize_ppt
  refine ⟨⟨{
      codec := cert.codec, init := cert.init, handle := oppt_peekSim_handle cert
      normalize := cert.normalize, growth := fun p w => cert.growth p w.tail
      growth_poly := cert.growth_poly.comp htail.polyBounded_length
      preserve := fun p req s res hres => ?_ }, fun p b w => hsteady p b w.tail⟩,
    fun p w => budget p w.tail +
      ((authGMWIdealNetPort 1).query ((authGMWIdealNetPort 1).queryDecoder.decode w.tail)).length
        + 1, ?_, fun p w s => ?_⟩
  · have hres' := Eq.mp (congrArg (fun prog => res ∈ OracleComp.support prog)
      (wordHandle_peekSim_eq S cert.codec p req.2 ((cert.codec p.secParam p.corrupted).enc s))) hres
    split_ifs at hres'
    · obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
      exact cert.preserve p ((), req.2.tail) s y hy
    · obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
      let c := cert.codec p.secParam p.corrupted
      exact (congrArg (fun t => (c.enc t).length) (c.decode_enc s)).le.trans
        (Nat.le_add_right _ _)
  · have hb := hbudget.comp htail
    have hl := ComputableInPolyTime.length_bits.comp
      ((authGMWIdealNetPort 1).queryDecoder.computableInPolyTime.encoding_comp.comp
        (by realize_ppt : ComputableInPolyTime
          (fun x : PPTParam 1 × List Bool => x.2.tail) (encProd (encPPTParam 1) encBits) encBits))
    dsimp only [Function.comp_def] at hb hl
    realize_ppt
  · dsimp only
    by_cases h : w.headD false = true
    · rw [show peekNetPort.queryDecoder.decode w =
        .inr ((authGMWRealNetPort 1).queryDecoder.decode w.tail) from ite_eq_left h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hsends p w.tail s).mono (by omega))
    · rw [show peekNetPort.queryDecoder.decode w =
        .inl ((authGMWIdealNetPort 1).queryDecoder.decode w.tail) from ite_eq_right h]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (cost := iI.requestCost) (Sum.inr _)).mono ?_)
      dsimp only [iI, WordInterface.net, WordInterface.requestCost, Sum.elim_inr]
      omega

private theorem computable_initRelayState {n : ℕ} {cap : ℕ → ℕ} {eB : MultiBCState n ↪ List Bool}
    (hinit : ComputableInPolyTime (fun x : ℕ × Finset (Fin n) =>
        MultiBCState.init (authGMWBCCap n cap x.1) (multiBCBitMsgCap x.1) x.2)
      (encProd encUnary (encFinite (Finset (Fin n)))) eB) :
    ComputableInPolyTime (fun p : PPTParam n =>
      (⟨MultiBCState.init (authGMWBCCap n cap p.secParam) (multiBCBitMsgCap p.secParam)
        p.corrupted, fun _ => {}⟩ : AuthGMWBCRelayState n))
      (encPPTParam n) (encRelayState n eB) :=
  encRelayState_mk_polyTime n eB
    (hinit.comp (g := fun p : PPTParam n => (p.secParam, p.corrupted)) (by realize_ppt)) (.const _)

private theorem steadyAdversaryAdmissible_relayOne {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible peekNetPort (authGMWBCRealNetPort 1) (relayOne cap) := by
  obtain ⟨eB, dB, g, hinit, hIn, hBack, hg, hInLen, hBackLen⟩ :=
    fMultiBCWord_exists_computable_steps 1 (computable_authGMWBCCap 1 hcap)
      (msgCap := multiBCBitMsgCap) (.const 1)
  obtain ⟨c, e, hbound⟩ := exists_relayOne_bounds cap hg hInLen hBackLen
  exact .of_decoder (relay1StateDecoder dB) (handle := fun κ C => (relayOne cap κ C).handle)
    (encRelay1State_mk_polyTime eB (computable_initRelayState hinit) (.const false))
    (oppt_relayOneHandle hIn hBack hcap) c e
    (fun κ C q s => (hbound κ C q s).1) fun κ C q s => (hbound κ C q s).2

/-- `authGMWBCRelay n cap` is a steady adversary against `authGMWWordProtocol n cap` for every fixed
`n ≥ 1` and polynomial-time computable `cap` (`encUnary` to binary `encNat`). -/
theorem steadyAdversaryAdmissible_authGMWBCRelay (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWRealNetPort n) (authGMWBCRealNetPort n)
      (authGMWBCRelay n cap) := by
  obtain ⟨eB, dB, g, hinit, hIn, hBack, hg, hInLen, hBackLen⟩ :=
    fMultiBCWord_exists_computable_steps n (computable_authGMWBCCap n hcap)
      (msgCap := multiBCBitMsgCap) (.const 1)
  obtain ⟨c, e, hbound⟩ := exists_relay_bounds (n := n) cap hg hInLen hBackLen
  exact .of_decoder (relayStateDecoder dB)
    (handle := fun κ C => (authGMWBCRelay n cap κ C).handle) (computable_initRelayState hinit)
    (oppt_relayHandle hIn hBack hcap) c e
    (fun κ C q s => (hbound κ C q s).1) fun κ C q s => (hbound κ C q s).2

/-- `authGMWSimWordOfBC n cap` is `SteadyAdversaryAdmissible` for every fixed `n ≥ 1` (including
`n = 1`), so it can be placed beneath the simulator of an outer protocol calling
`fAuthGMWWord n cap`. -/
theorem steadyAdversaryAdmissible_authGMWSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWBCRealNetPort n)
      (authGMWSimWordOfBC n cap) := by
  rcases n with _ | _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact (steadyAdversaryAdmissible_relayOne hcap).compSim
      (steadyAdversaryAdmissible_peekSim (steadyAdversaryAdmissible_authGMWSimWord 1 hcap))
  · exact (steadyAdversaryAdmissible_authGMWBCRelay (m + 2) hcap).compSim
      (steadyAdversaryAdmissible_authGMWSimWord (m + 2) hcap)

/-- `authGMWSimWordOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWSimWordOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWSimWordOfBC n cap).IsPPT (authGMWIdealNetPort n) (authGMWBCRealNetPort n) :=
  let ⟨cert, _⟩ := (steadyAdversaryAdmissible_authGMWSimWordOfBC n hcap).steady
  ⟨cert⟩

/-- Composing `authGMWSimWordOfBC n cap` with any `SteadyAdversaryAdmissible` real-world adversary
yields a uniform strict-PPT ideal-world adversary (`#5293`). -/
theorem isPPT_compSim_authGMWSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWBCRealNetPort n) control A) :
    (compSim (authGMWSimWordOfBC n cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWSimWordOfBC_isPPT n hcap)

/-- Intermediate step of `#1212` (word-port model, not ITM UC [Canetti2020]; restricts the slot
simulator to `SteadyAdversaryAdmissible`, `#5293`): for any steady simulator `S₀` of a protocol
replacing slot `0` (`fMultiBCWord`), with backdoor port `back₁₀`, composing its `singleSlotSim` lift
with `authGMWSimWordOfBC n cap` yields a uniform strict-PPT adversary. -/
theorem isPPT_compSim_singleSlotSim_authGMWSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {NQ₁₀ NR₁₀ : Type}
    {S₀ : Adversary n (RoutedNetQ n (MultiBCInput n) NQ₁₀)
      (RoutedNetR (BroadcastOutput (List Bool)) NR₁₀)
      (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))}
    (back₁₀ : WordPort NQ₁₀ NR₁₀)
    (hS₀ : SteadyAdversaryAdmissible (multiBCNetPort n) ((multiBCPartyPort n).sum back₁₀) S₀) :
    (compSim (authGMWSimWordOfBC n cap) (singleSlotSim (SubIn := AuthGMWBCSubIn n)
      (SubOut := AuthGMWBCSubOut n) (TailNQ := AuthGMWSubBackQ n)
      (TailNR := AuthGMWSubBackR n) (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCNetQ n) AuthGMWNetR S₀)).IsPPT (authGMWIdealNetPort n)
        ((authGMWPartyPort n).sum ((authGMWBCNetPort n).hetMultiNet fun j =>
          (authGMWBCSubPartyPort n j).sum (singleSlotPort back₁₀ (authGMWSubBackPort n) j))) :=
  isPPT_compSim_authGMWSimWordOfBC n hcap (SteadyAdversaryAdmissible.singleSlotSim
    (authGMWPartyPort n) (authGMWBCNetPort n) (authGMWBCSubPartyPort n) back₁₀
    (multiBCBackPort n) (authGMWSubBackPort n) hS₀)

end Cslib.Crypto.Protocols.UC

end
