/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT of the Simulator for the Explicit-Broadcast Commitment Protocol

Intermediate step of `#1212` in this library's constant-party, static-corruption, pull-based
word-port UC model (no equivalence with interactive Turing machine UC [Canetti2020] is claimed;
general-adversary composition remains restricted to `SteadyAdversaryAdmissible`, `#5293`). The
broadcast relay and the simulator `multiHComSimWordOfBC n cap` are `SteadyAdversaryAdmissible` for
fixed `n ≥ 1` and polynomial-time computable `cap` (`encUnary` to binary `encNat`). In particular
the simulator composes with every steady adversary, and it can itself be placed beneath the
simulator of an outer protocol.

When slot `0` of `multiHComHybridWordOfBC n cap` is replaced by a protocol for `fMultiBCWord` with a
steady simulator, `isPPT_compSim_singleSlotSim_multiHComSimWordOfBC` certifies the resulting
simulator. No reply bound for the slot simulator is needed.

## Main results

* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_multiHComBCRelay`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_multiHComSimWordOfBC`: steadiness.
* `Cslib.Crypto.Protocols.UC.multiHComSimWordOfBC_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiHComSimWordOfBC`: strict PPT of the simulator, and
  of its composition with any steady adversary.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_singleSlotSim_multiHComSimWordOfBC`: strict PPT of the
  simulator after replacing the broadcast slot.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  background context for UC simulator composition, adapted here to this library's word-port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM MultiHComProtocolWord MultiHComBCRelay

/-- The broadcast relay is a steady adversary against `multiHComWordProtocol n cap`. -/
theorem steadyAdversaryAdmissible_multiHComBCRelay (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (multiHComRealNetPort n) (multiHComBCRealNetPort n)
      (multiHComBCRelay n cap) := by
  obtain ⟨eB, dB, g, hinit, hIn, hBack, hg, hInLen, hBackLen⟩ :=
    fMultiBCWord_exists_computable_steps n (computable_multiHComBCCap n hcap)
      (msgCap := multiHComBCMsgCap) (.const 1)
  obtain ⟨c, e, hbound⟩ := exists_relay_bounds (n := n) cap hg hInLen hBackLen
  have hbc : ComputableInPolyTime (fun p : PPTParam n => MultiBCState.init
      (multiHComBCCap n cap p.secParam) (multiHComBCMsgCap p.secParam) p.corrupted)
      (encPPTParam n) eB :=
    hinit.comp (g := fun p : PPTParam n => (p.secParam, p.corrupted)) (by realize_ppt)
  have hs₀ : ComputableInPolyTime (fun p : PPTParam n =>
      (⟨MultiBCState.init (multiHComBCCap n cap p.secParam) (multiHComBCMsgCap p.secParam)
        p.corrupted, fun _ => {}, []⟩ : MultiHComBCRelayState n)) (encPPTParam n)
      (encRelayState n eB) :=
    encRelayState_mk_polyTime n eB hbc (.const _) (.const [])
  exact .of_decoder (relayStateDecoder dB)
    (handle := fun κ C => (multiHComBCRelay n cap κ C).handle) hs₀
    (oppt_relayHandle hIn hBack hcap) c e (fun κ C q s => (hbound κ C q s).1)
    fun κ C q s => (hbound κ C q s).2

/-- The simulator `multiHComSimWordOfBC n cap` is itself a steady adversary, so it can be placed
beneath the simulator of an outer protocol calling `fMultiHComWord n cap`. -/
theorem steadyAdversaryAdmissible_multiHComSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (multiHComIdealNetPort n) (multiHComBCRealNetPort n)
      (multiHComSimWordOfBC n cap) :=
  (steadyAdversaryAdmissible_multiHComBCRelay n hcap).compSim
    (steadyAdversaryAdmissible_multiHComSimWord n hcap)

/-- `multiHComSimWordOfBC n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ`. -/
theorem multiHComSimWordOfBC_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComSimWordOfBC n cap).IsPPT (multiHComIdealNetPort n) (multiHComBCRealNetPort n) :=
  isPPT_compSim_multiHComSimWord n hcap (steadyAdversaryAdmissible_multiHComBCRelay n hcap)

/-- Composing `multiHComSimWordOfBC n cap` with any `SteadyAdversaryAdmissible` real-world adversary
yields a uniform strict-PPT ideal-world adversary (#5293). -/
theorem isPPT_compSim_multiHComSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (multiHComBCRealNetPort n) control A) :
    (compSim (multiHComSimWordOfBC n cap) A).IsPPT (multiHComIdealNetPort n) control :=
  hA.isPPT_compSim (multiHComSimWordOfBC_isPPT n hcap)

/-- Intermediate step of `#1212` (word-port model, not ITM UC [Canetti2020]; restricts the slot
simulator to `SteadyAdversaryAdmissible`, `#5293`): for any steady simulator `S₀` of a protocol
replacing slot `0` (`fMultiBCWord`), with backdoor port `back₁₀`, composing its `singleSlotSim` lift
with `multiHComSimWordOfBC n cap` yields a uniform strict-PPT adversary. -/
theorem isPPT_compSim_singleSlotSim_multiHComSimWordOfBC (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {NQ₁₀ NR₁₀ : Type}
    {S₀ : Adversary n (RoutedNetQ n (MultiBCInput n) NQ₁₀)
      (RoutedNetR (BroadcastOutput (List Bool)) NR₁₀)
      (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))}
    (back₁₀ : WordPort NQ₁₀ NR₁₀)
    (hS₀ : SteadyAdversaryAdmissible (multiBCNetPort n) ((multiBCPartyPort n).sum back₁₀) S₀) :
    (compSim (multiHComSimWordOfBC n cap) (singleSlotSim (SubIn := MultiHComBCSubIn n)
      (SubOut := MultiHComBCSubOut n) (TailNQ := fun _ => HCom2Backdoor)
      (TailNR := fun _ => Option HComOutput) (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCNetQ n) MultiHComNetR S₀)).IsPPT (multiHComIdealNetPort n)
        ((multiHComPartyPort n).sum ((multiHComBCNetPort n).hetMultiNet fun j =>
          (multiHComBCSubPartyPort n j).sum (singleSlotPort back₁₀ (fun _ => hcom2BackPort) j))) :=
  isPPT_compSim_multiHComSimWordOfBC n hcap (SteadyAdversaryAdmissible.singleSlotSim
    (multiHComPartyPort n) (multiHComBCNetPort n) (multiHComBCSubPartyPort n) back₁₀
    (multiBCBackPort n) (fun _ => hcom2BackPort) hS₀)

end Cslib.Crypto.Protocols.UC

end
