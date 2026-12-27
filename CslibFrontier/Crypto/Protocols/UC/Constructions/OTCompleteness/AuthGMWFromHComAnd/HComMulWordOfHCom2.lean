/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Party Committed Multiplication over `(fHCom2Word, fMulOTWord)`

Intermediate step of `#1212`: `hComMulWordProtocolOfHCom2` instantiates the committed-AND subroutine
`fHComAndWord` on session `0` of `hComMulWordProtocol` with the committed-AND protocol
`comAndWordProtocol`, leaving the string-OT subroutine `fMulOTWord` on session `1` untouched. The
result is a strict-PPT protocol for `fHComMulWord` over plain homomorphic commitments `fHCom2Word`
and `fMulOTWord`.

The simulator is the composition of two landed simulators: `comAndSimWord` lifted to session `0`
(`singleSlotSimAt`), run on top of `hComMulSimWord`. It is strict PPT because `comAndSimWord` is
itself `SteadyAdversaryAdmissible` (`steadyAdversaryAdmissible_comAndSimWord`).

## Model boundary and scope

All results live in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model, with no computational hardness assumption. They are
intermediate steps, not unrestricted `Computational.Realizes`:

* **Hybrid functionalities:** `fHCom2Word` and `fMulOTWord` are ideal. `comAndHybridWord` keeps the
  authenticated proof-announcement check of `sendChallenge`, and the challenge deliveries of both
  layers accept adversary-supplied bit lists (`#1212`).
* **Adversaries:** the source profile `hComMulOfHCom2Source` restricts general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`) and leaves environments unrestricted beyond strict PPT.
  `dummyAdversary` satisfies the restriction. The pointwise bound
  `advantage_hComMulWordProtocolOfHCom2_compSim_le` holds for every adversary.
* **Uncapped target:** the target profile is `hComMulTarget`, without a `Computational.ExecCap`
  bound (`#10521`).
* No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2CompNetPort`,
  `Cslib.Crypto.Protocols.UC.hComMulOfHCom2RealNetPort`: composed and routed network ports.
* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfHCom2`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.hComMulWordSlotSimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.hComMulWordSimOfHCom2`: the session-`0` simulator, and its composition
  with `hComMulSimWord`.
* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2Err`: the statistical error
  `mulExtCap cap κ * 2⁻¹ ^ κ + cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.hComMulOfHCom2RuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.hComMulWordSimOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComMulWordSimOfHCom2`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfHCom2_compSim_le`: pointwise advantage
  at most `hComMulOfHCom2Err cap κ`.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfHCom2_dummy_le_of_iff`: only the
  committed-AND term remains when both parties or neither are corrupted.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_emulatesOn_fHComMulWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2_emulatesOn_admissible`: concrete and asymptotic
  emulation of `fHComMulWord` and of the abstract functionality `fHComMul`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability HComMulProtoWordInternal HComMulSimWord Turing.MultiTapeTM
open scoped NNReal

/-! ### Interfaces, composed protocol, and simulators -/

/-- Session-indexed backdoor queries of `hComMulWordProtocolOfHCom2`: session `0` exposes the
network of `comAndWordProtocol`, session `1` keeps the `fMulOTWord` backdoor. -/
@[expose, reducible] def HComMulOfHCom2NQ : Fin 2 → Type :=
  Fin.cases ComAndFullNetQ fun e : Fin 1 => HComMulIdealNQ e.succ

/-- Session-indexed backdoor replies of `hComMulWordProtocolOfHCom2`. -/
@[expose, reducible] def HComMulOfHCom2NR : Fin 2 → Type :=
  Fin.cases ComAndFullNetR fun e : Fin 1 => HComMulIdealNR e.succ

/-- Composed network queries of `hComMulWordProtocolOfHCom2`. -/
abbrev HComMulOfHCom2CompNetQ : Type :=
  HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulOfHCom2NQ j)

/-- Composed network replies of `hComMulWordProtocolOfHCom2`. -/
abbrev HComMulOfHCom2CompNetR : Type :=
  MulNetR ⊕ ((j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulOfHCom2NR j))

/-- Routed real-network queries of `hComMulWordProtocolOfHCom2`. -/
abbrev HComMulOfHCom2RealQ : Type := RoutedNetQ 2 HComMulInput HComMulOfHCom2CompNetQ

/-- Routed real-network replies of `hComMulWordProtocolOfHCom2`. -/
abbrev HComMulOfHCom2RealR : Type := RoutedNetR HComMulOutput HComMulOfHCom2CompNetR

/-- Composed network port of `hComMulWordProtocolOfHCom2`: `comAndFullNetPort` on session `0` and
the `fMulOTWord` backdoor port on session `1`, each behind its party port. -/
@[expose] def hComMulOfHCom2CompNetPort :
    WordPort HComMulOfHCom2CompNetQ HComMulOfHCom2CompNetR :=
  mulNetPort.hetMultiNet fun j => (hcomMulSubPartyPort j).sum
    (singleSlotPort comAndFullNetPort (fun e : Fin 1 => hcomMulSubBackPort e.succ) j)

/-- Routed real-network port of `hComMulWordProtocolOfHCom2`. -/
@[expose] def hComMulOfHCom2RealNetPort : WordPort HComMulOfHCom2RealQ HComMulOfHCom2RealR :=
  hcomMulPartyPort.sum hComMulOfHCom2CompNetPort

/-- `hComMulHybridWord cap` over `comAndWordProtocol (mulExtCap cap)` and the ideal `fMulOTWord`:
the two-party committed-multiplication protocol in the `(fHCom2Word, fMulOTWord)`-hybrid model. -/
@[expose] def hComMulWordProtocolOfHCom2 (cap : ℕ → ℕ) :
    Protocol 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ HComMulOfHCom2CompNetR :=
  composeHetFamily (hComMulHybridWord cap)
    (singleSlotProto (comAndWordProtocol (mulExtCap cap)) fun e : Fin 1 =>
      hComMulWordIdealSubs cap e.succ)

/-- `comAndSimWord (mulExtCap cap)` lifted to session `0`: simulates the network of
`hComMulWordProtocolOfHCom2 cap` from the network of `hComMulWordProtocol cap`. -/
@[expose] def hComMulWordSlotSimOfHCom2 (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR
      HComMulOfHCom2RealQ HComMulOfHCom2RealR :=
  singleSlotSimAt (m := 1) HComMulInput HComMulOutput MulNetQ MulNetR
    (comAndSimWord (mulExtCap cap))

/-- Simulator for `hComMulWordProtocolOfHCom2 cap` against `fHComMulWord cap`:
`hComMulWordSlotSimOfHCom2 cap` run on top of `hComMulSimWord cap`. -/
@[expose] def hComMulWordSimOfHCom2 (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      HComMulOfHCom2RealQ HComMulOfHCom2RealR :=
  compSim (hComMulSimWord cap) (hComMulWordSlotSimOfHCom2 cap)

/-- Statistical error of `hComMulWordProtocolOfHCom2 cap`: the committed-AND soundness error at the
extended capacity `mulExtCap cap κ` plus the committed-multiplication error at capacity `cap κ`. -/
@[expose] def hComMulOfHCom2Err (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  (mulExtCap cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
    (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)

/-- Source profile of `hComMulWordProtocolOfHCom2` over the control port `control`: adversaries are
`SteadyAdversaryAdmissible` (`#5293`), environments are unrestricted beyond strict PPT. -/
@[expose] def hComMulOfHCom2Source {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R where
  network := hComMulOfHCom2RealNetPort
  adversary A := SteadyAdversaryAdmissible hComMulOfHCom2RealNetPort control A
  tester _ _ _ := True

/-- `hComMulOfHCom2Source control` indexed by `Computational.RuntimeBudget`, with reply-cap floor
`0`. -/
@[expose] def hComMulOfHCom2RuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomMulPartyPort control
    (hComMulOfHCom2Source control) fun _ => 0

/-- `dummyAdversary` is eligible in `hComMulOfHCom2Source` over the real-network port. -/
theorem hComMulOfHCom2Source_eligible_dummy :
    (hComMulOfHCom2Source hComMulOfHCom2RealNetPort).Eligible hComMulOfHCom2RealNetPort
      (dummyAdversary 2 HComMulOfHCom2RealQ HComMulOfHCom2RealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hComMulOfHCom2RealNetPort,
    steadyAdversaryAdmissible_dummy 2 hComMulOfHCom2RealNetPort⟩

/-! ### Strict-PPT certificates -/

/-- `hComMulWordProtocolOfHCom2 cap` is uniform strict PPT whenever `cap` is computable in
polynomial time from unary `κ` to binary `encNat`. -/
theorem hComMulWordProtocolOfHCom2_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordProtocolOfHCom2 cap).IsPPT hcomMulPartyPort hComMulOfHCom2CompNetPort := by
  obtain ⟨cert, budget, hsteady, hbudget, hsends⟩ := hComMulHybridWord_exists_steady_cert hcap
  exact composeHetFamily_isPPT_of_steady (subParty := hcomMulSubPartyPort)
    (back := singleSlotPort comAndFullNetPort fun e : Fin 1 => hcomMulSubBackPort e.succ)
    (fun
      | 0 => WordPort.computable_partyIndex (.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder)
      | 1 => WordPort.computable_partyIndex (subSessionInputPort mulOTSIDDecoder fotBitsIn))
    cert hsteady budget hbudget hsends fun
      | 0 => comAndWordProtocol_isPPT (computable_mulExtCap hcap)
      | 1 => hComMulWordIdealSubs_isPPT hcap 1

/-- The session-`0` simulator is `SteadyAdversaryAdmissible` against the network of
`hComMulWordProtocol cap`. -/
theorem steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2 {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible hcomMulRealNetPort hComMulOfHCom2RealNetPort
      (hComMulWordSlotSimOfHCom2 cap) :=
  SteadyAdversaryAdmissible.singleSlotSimAt (m := 1) hcomMulPartyPort mulNetPort
    hcomMulSubPartyPort comAndFullNetPort hcomMulSubBackPort
    (steadyAdversaryAdmissible_comAndSimWord (computable_mulExtCap hcap))

/-- `hComMulWordSimOfHCom2 cap` is uniform strict PPT whenever `cap` is computable in polynomial
time from unary `κ` to binary `encNat`. -/
theorem hComMulWordSimOfHCom2_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordSimOfHCom2 cap).IsPPT hcomMulIdealNetPort hComMulOfHCom2RealNetPort :=
  isPPT_compSim_hComMulSimWord hcap (steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2 hcap)

/-- Every `SteadyAdversaryAdmissible` adversary `A` on `hComMulWordProtocolOfHCom2 cap` yields a
strict-PPT adversary `compSim (hComMulWordSimOfHCom2 cap) A` on `fHComMulWord cap`. -/
theorem isPPT_compSim_hComMulWordSimOfHCom2 {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : SteadyAdversaryAdmissible hComMulOfHCom2RealNetPort control A) :
    (compSim (hComMulWordSimOfHCom2 cap) A).IsPPT hcomMulIdealNetPort control :=
  hA.isPPT_compSim (hComMulWordSimOfHCom2_isPPT hcap)

/-! ### Pointwise statistical bounds -/

/-- Replacing `fHComAndWord` by `comAndWordProtocol` on session `0` costs at most
`mulExtCap cap κ * 2⁻¹ ^ κ`, against the session-`0` simulator. -/
theorem advantage_hComMulWordProtocolOfHCom2_slotSim_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 cap) (hComMulWordProtocol cap) (dummyAdversary 2 _ _)
      (hComMulWordSlotSimOfHCom2 cap) C Z κ z ≤ (mulExtCap cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
  advantage_composeHetFamily_singleSlotAt_le (m := 1) (hComMulHybridWord cap)
    (comAndWordProtocol (mulExtCap cap)) (hComMulWordIdealSubs cap)
    (comAndSimWord (mulExtCap cap)) C Z κ z fun D =>
      (advantage_compSim_dummy (comAndWordProtocol (mulExtCap cap))
        (fHComAndWord (mulExtCap cap)).toProtocol (comAndSimWord (mulExtCap cap)) C D κ
          z).symm.trans_le (advantage_comAndWordProtocol_compSim_le (mulExtCap cap)
            (dummyAdversary 2 _ _) C D κ z)

/-- For every capacity, static corruption set, environment, and auxiliary input, the distinguishing
advantage between `hComMulWordProtocolOfHCom2 cap` with `dummyAdversary` and `fHComMulWord cap` with
`hComMulWordSimOfHCom2 cap` is at most `hComMulOfHCom2Err cap κ`. -/
theorem advantage_hComMulWordProtocolOfHCom2_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 _ _) (hComMulWordSimOfHCom2 cap) C Z κ z ≤ hComMulOfHCom2Err cap κ :=
  (advantage_triangle _ (hComMulWordProtocol cap) _ _ (hComMulWordSlotSimOfHCom2 cap) _
    C Z κ z).trans (add_le_add (advantage_hComMulWordProtocolOfHCom2_slotSim_le cap C Z κ z)
      (advantage_hComMulWord_compSim_le cap (hComMulWordSlotSimOfHCom2 cap) C Z κ z))

/-- When both parties or neither are corrupted, `hComMulSimWord` is exact, so only the committed-AND
error `mulExtCap cap κ * 2⁻¹ ^ κ` remains. -/
theorem advantage_hComMulWordProtocolOfHCom2_dummy_le_of_iff (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 _ _) (hComMulWordSimOfHCom2 cap) C Z κ z ≤
        (mulExtCap cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hexact : (exec (hComMulWordProtocol cap) (hComMulWordSlotSimOfHCom2 cap) C Z κ z).eval =
      (exec (fHComMulWord cap).toProtocol (hComMulWordSimOfHCom2 cap) C Z κ z).eval := by
    rw [exec_eq_exec_dummy, hComMulWordSimOfHCom2, exec_compSim]
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact eval_exec_hComMulWord_bothCorrupt cap κ h0 (hC.mp h0) _ z
    · exact eval_exec_hComMulWord_bothHonest cap κ h0 (h0 ∘ hC.mpr) _ z
  have h := advantage_hComMulWordProtocolOfHCom2_slotSim_le cap C Z κ z
  rwa [advantage, hexact] at h

/-- The bound of `advantage_hComMulWordProtocolOfHCom2_dummy_le` for an arbitrary, possibly
unbounded, adversary `A` and the simulator `compSim (hComMulWordSimOfHCom2 cap) A`. -/
theorem advantage_hComMulWordProtocolOfHCom2_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2 cap) A) C Z κ z ≤ hComMulOfHCom2Err cap κ := by
  rw [advantage_compSim]
  exact advantage_hComMulWordProtocolOfHCom2_dummy_le cap C _ κ z

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.ConcreteWitness` pairing every eligible adversary `A` with
`compSim (hComMulWordSimOfHCom2 cap) A`, with the identity budget map and error
`hComMulOfHCom2Err cap κ`. No polynomial bound on `cap` is needed. -/
theorem hComMulWordOfHCom2_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ
      HComMulOfHCom2CompNetR Q R}
    (hA : (hComMulOfHCom2Source control).Eligible control A) :
    Computational.ConcreteWitness (hComMulOfHCom2RuntimeSource control)
      (hComMulRuntimeTarget control) (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      A (compSim (hComMulWordSimOfHCom2 cap) A) (fun _ b => b)
      (fun κ _ => hComMulOfHCom2Err cap κ) where
  eligible := ⟨isPPT_compSim_hComMulWordSimOfHCom2 hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hComMulWordProtocolOfHCom2_compSim_le cap A C Z κ z

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.ConcreteEmulates` of `fHComMulWord cap` by
`hComMulWordProtocolOfHCom2 cap` over ideal `fHCom2Word` and `fMulOTWord`, with error
`hComMulOfHCom2Err cap κ`. -/
theorem hComMulWordOfHCom2_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulOfHCom2RuntimeSource control)
      (hComMulRuntimeTarget control) (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      (fun _ b => b) (fun κ _ => hComMulOfHCom2Err cap κ) :=
  fun _ hA => ⟨_, hComMulWordOfHCom2_concreteWitness hcap control hA⟩

/-- `hComMulOfHCom2Err cap` is negligible for polynomially bounded `cap`. -/
theorem negligible_hComMulOfHCom2Err {cap : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap) :
    Negligible (hComMulOfHCom2Err cap) := by
  have := mulExtCap_polynomiallyBounded hcapPoly
  unfold hComMulOfHCom2Err
  negligible

/-- Intermediate step of `#1212` (uncapped target, `#10521`): against `dummyAdversary`,
`hComMulWordSimOfHCom2 cap` itself is an asymptotic `Computational.Witness` for polynomially bounded
`cap`. -/
theorem hComMulWordOfHCom2DummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hComMulOfHCom2RealNetPort
      (hComMulOfHCom2Source hComMulOfHCom2RealNetPort)
      (hComMulTarget HComMulOfHCom2RealQ HComMulOfHCom2RealR)
      (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfHCom2RealQ HComMulOfHCom2RealR) (hComMulWordSimOfHCom2 cap) where
  eligible := ⟨hComMulWordSimOfHCom2_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_hComMulOfHCom2Err hcapPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_hComMulWordProtocolOfHCom2_dummy_le cap C Z κ z

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.EmulatesOn` of `fHComMulWord cap` by
`hComMulWordProtocolOfHCom2 cap` over ideal `fHCom2Word` and `fMulOTWord`, for polynomially bounded
`cap`. -/
theorem hComMulWordOfHCom2_emulatesOn_fHComMulWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2Source control)
      (hComMulTarget Q R) (hComMulWordProtocolOfHCom2 cap) (fHComMulWord cap).toProtocol :=
  (hComMulWordOfHCom2_concreteEmulates hcap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_hComMulOfHCom2Err hcapPoly

/-- `hComMulWordOfHCom2_emulatesOn_fHComMulWord_admissible`, with the same model boundary, for the
abstract functionality `fHComMul cap` through `eval_exec_fHComMulWord_eq`. -/
theorem hComMulWordOfHCom2_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2Source control)
      (hComMulTarget Q R) (hComMulWordProtocolOfHCom2 cap) (fHComMul cap).toProtocol :=
  fun A hA =>
    let ⟨S, w⟩ := hComMulWordOfHCom2_emulatesOn_fHComMulWord_admissible hcap hcapPoly control A hA
    ⟨S, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq (eval_exec_fHComMulWord_eq cap S C Z))⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- At the growing capacity `cap κ = κ + 2`, a concrete strict-PPT environment and sampler satisfy
the asymptotic theorem, the error is positive and below `1` at `κ = 20`, and a zero-state
`RuntimeBudget` admits neither the environment nor the sampler. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (0 < hComMulOfHCom2Err cap 20 ∧ hComMulOfHCom2Err cap 20 < 1) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (fun κ z => exec (hComMulWordProtocolOfHCom2 cap)
          (dummyAdversary 2 HComMulOfHCom2RealQ HComMulOfHCom2RealR) ∅ Z κ z) draw κ)
        (Computational.sampled (fun κ z => exec (fHComMulWord cap).toProtocol
          (hComMulWordSimOfHCom2 cap) ∅ Z κ z) draw κ)) ∧
      (∃ budget, Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, Computational.WithinRuntime hcomMulPartyPort hComMulOfHCom2RealNetPort κ (budget κ)
          Z draw) ∧
      ¬ Computational.WithinEnvControlTime hcomMulPartyPort hComMulOfHCom2RealNetPort 0 0 0
        { tapes := 1, states := 0, steps := 1 } Z ∧
      ¬ Computational.WithinSamplerControlTime 0 { tapes := 1, states := 0, steps := 1 } draw := by
  intro cap Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hZ : Z.IsPPT hcomMulPartyPort hComMulOfHCom2RealNetPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  refine ⟨?_,
    (hComMulWordOfHCom2DummyWitness hcap (by fun_prop)).close ∅ Z ⟨hZ, trivial⟩ draw hdraw,
    ⟨budget, hpoly, hrun⟩, Computational.not_withinEnvControlTime_zero_states,
    Computational.not_withinSamplerControlTime_zero_states⟩
  norm_num [cap, hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

/- At capacity `0` the error vanishes, so the advantage is exactly `0` for every corruption set. -/
private example (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2 fun _ => 0) (fHComMulWord fun _ => 0).toProtocol
      (dummyAdversary 2 _ _) (hComMulWordSimOfHCom2 fun _ => 0) C Z κ z = 0 :=
  nonpos_iff_eq_zero.mp ((advantage_hComMulWordProtocolOfHCom2_dummy_le _ C Z κ z).trans_eq
    (by simp [hComMulOfHCom2Err, mulExtCap]))

/- Off-index replies: the session-`1` forwarder keeps a session-`1` reply and maps a session-`0`
reply to the silent `none`, which has a different encoding, and the session-`0` adapter drops a
session-`1` reply. -/
private example :
    let tail : Fin 1 → Type := fun e => HComMulIdealNR e.succ
    let status : OTBackdoorReply := .status ⟨true, false, false, false⟩
    let rOT : RoutedNetR HComMulOutput (MulNetR ⊕ ((i : Fin 2) × RoutedNetR (HComMulSubOut i)
        (Fin.cases (HComMulIdealNR 0) tail i))) := .inr (.inr ⟨1, .inr status⟩)
    let rCom : RoutedNetR HComMulOutput (MulNetR ⊕ ((i : Fin 2) × RoutedNetR (HComMulSubOut i)
        (Fin.cases (HComMulIdealNR 0) tail i))) := .inr (.inr ⟨0, .inr (some (.committed 3))⟩)
    let keep : HComMulOfHCom2RealR := .inr (.inr ⟨1, .inr status⟩)
    let silent : HComMulOfHCom2RealR := .inr (.inr ⟨1, .inl none⟩)
    hetNon0Reply (m := 1) (NR₁₀ := ComAndFullNetR) (TailNR := tail) 0 rOT = keep ∧
      hetNon0Reply (m := 1) (NR₁₀ := ComAndFullNetR) (TailNR := tail) 0 rCom = silent ∧
      hComMulOfHCom2RealNetPort.reply keep ≠ hComMulOfHCom2RealNetPort.reply silent ∧
      singleSlotSub0ReplyBack (m := 1) (TailNR := tail) rCom = .inr (some (.committed 3)) ∧
      singleSlotSub0ReplyBack (m := 1) (TailNR := tail) rOT = .inl none := by
  intro tail status rOT rCom keep silent
  refine ⟨rfl, rfl, hComMulOfHCom2RealNetPort.reply.injective.ne fun h => ?_, rfl, rfl⟩
  cases Sum.inr.inj (Sum.inr.inj h)

end Cslib.Crypto.Protocols.UC

end
