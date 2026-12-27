/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible

/-!
# Two-Party Committed Multiplication over `(fHCom2Word, fot Bool)`

Intermediate step of `#1212`: `hComMulWordProtocolOfHCom2OT` replaces the ideal string-OT subroutine
`fMulOTWord` on session `1` of `hComMulWordProtocolOfHCom2` by the dynamic multi-session string-OT
protocol `dynStringOTWordProtocol` over bit OT. The result is a strict-PPT protocol for
`fHComMulWord` whose only ideal subroutines are the plain homomorphic commitment `fHCom2Word` and
the bit OT `fot Bool`.

The simulator runs `dynStringOTWordSim`, lifted to session `1` by `slot1Sim`, on top of
`hComMulWordSimOfHCom2`.

## Call budgets

String OT over bit OT is simulated exactly unless the receiver is the only corrupted party. In that
case (`C = {1}`) each of its sessions contributes `2⁻¹ ^ (κ + 1)`, so the bound counts the calls
made by the environment together with the adversary. `Environment.IsPPT` does not bound that number
in an untruncated execution (`#10521`), and it is therefore an explicit condition at `C = {1}` only.

## Model boundary and scope

All results live in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model, with no computational hardness assumption. They are
intermediate steps, not unrestricted `Computational.Realizes`:

* **Hybrid functionalities:** `fHCom2Word` and `fot Bool` are ideal. The authenticated ciphertext
  channel of `stringOTHybrid` and the authenticated proof announcement of `comAndHybridWord` are
  modelled inline, and the challenge deliveries accept adversary-supplied bit lists (`#1212`).
* **Adversaries:** `hComMulOfHCom2OTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`); `dummyAdversary` satisfies the restriction.
* **Environments:** unrestricted beyond strict PPT for every corruption set except `{1}`, where the
  interaction must make polynomially many calls (`#10521`).
* **Uncapped target:** the target profile is `hComMulTarget`, without a `Computational.ExecCap`
  bound (`#10521`).
* No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTRealNetPort`: composed and routed network ports.
* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfHCom2OT`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.hComMulWordSlotSimOfOT`,
  `Cslib.Crypto.Protocols.UC.hComMulWordSimOfHCom2OT`: the session-`1` simulator, and its
  composition with `hComMulWordSimOfHCom2`.
* `Cslib.Crypto.Protocols.UC.hComMulOTErr`: the string-OT error for `q` calls.
* `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTSource`,
  `Cslib.Crypto.Protocols.UC.hComMulOfHCom2OTCallSource`: asymptotic and call-indexed source
  profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfHCom2OT_isPPT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComMulWordSimOfHCom2OT`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfHCom2OT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact`: pointwise
  advantage bounds, the second without a call bound when string OT is simulated exactly.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_emulatesOn_fHComMulWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfHCom2OT_emulatesOn_admissible`: concrete and asymptotic
  emulation of `fHComMulWord` and of the abstract functionality `fHComMul`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability HComMulProtoWordInternal HComMulSimWord Turing.MultiTapeTM
open scoped NNReal

/-! ### Interfaces, composed protocol, and simulators -/

/-- Session-indexed backdoor queries of `hComMulWordProtocolOfHCom2OT`: session `0` exposes the
network of `comAndWordProtocol`, session `1` that of `dynStringOTWordProtocol`. -/
@[expose, reducible] def HComMulOfHCom2OTNQ : Fin 2 → Type :=
  Fin.cases ComAndFullNetQ fun _ : Fin 1 => DynStringOTCompNetQ MulOTSID

/-- Session-indexed backdoor replies of `hComMulWordProtocolOfHCom2OT`. -/
@[expose, reducible] def HComMulOfHCom2OTNR : Fin 2 → Type :=
  Fin.cases ComAndFullNetR fun _ : Fin 1 => DynStringOTCompNetR

/-- Composed network queries of `hComMulWordProtocolOfHCom2OT`. -/
abbrev HComMulOfHCom2OTCompNetQ : Type :=
  HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulOfHCom2OTNQ j)

/-- Composed network replies of `hComMulWordProtocolOfHCom2OT`. -/
abbrev HComMulOfHCom2OTCompNetR : Type :=
  MulNetR ⊕ ((j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulOfHCom2OTNR j))

/-- Routed real-network queries of `hComMulWordProtocolOfHCom2OT`. -/
abbrev HComMulOfHCom2OTRealQ : Type := RoutedNetQ 2 HComMulInput HComMulOfHCom2OTCompNetQ

/-- Routed real-network replies of `hComMulWordProtocolOfHCom2OT`. -/
abbrev HComMulOfHCom2OTRealR : Type := RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR

/-- Composed network port of `hComMulWordProtocolOfHCom2OT`: `comAndFullNetPort` on session `0` and
`dynStringOTRealNetPort` on session `1`, each behind its party port. -/
@[expose] def hComMulOfHCom2OTCompNetPort :
    WordPort HComMulOfHCom2OTCompNetQ HComMulOfHCom2OTCompNetR :=
  mulNetPort.hetMultiNet fun j => (hcomMulSubPartyPort j).sum
    (singleSlotPort comAndFullNetPort
      (fun _ : Fin 1 => dynStringOTRealNetPort mulOTSIDDecoder) j)

/-- Routed real-network port of `hComMulWordProtocolOfHCom2OT`. -/
@[expose] def hComMulOfHCom2OTRealNetPort :
    WordPort HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR :=
  hcomMulPartyPort.sum hComMulOfHCom2OTCompNetPort

/-- `hComMulHybridWord cap` over `comAndWordProtocol (mulExtCap cap)` and
`dynStringOTWordProtocol MulOTSID mulOTLen`: the two-party committed-multiplication protocol in the
`(fHCom2Word, fot Bool)`-hybrid model. -/
@[expose] def hComMulWordProtocolOfHCom2OT (cap : ℕ → ℕ) :
    Protocol 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ HComMulOfHCom2OTCompNetR :=
  composeHetFamily (hComMulHybridWord cap)
    (twoSlotProto (comAndWordProtocol (mulExtCap cap)) (dynStringOTWordProtocol MulOTSID mulOTLen))

/-- `dynStringOTWordSim MulOTSID mulOTLen` lifted to session `1`: simulates the network of
`hComMulWordProtocolOfHCom2OT cap` from the network of `hComMulWordProtocolOfHCom2 cap`. -/
@[expose] def hComMulWordSlotSimOfOT :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ HComMulOfHCom2CompNetR
      HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR :=
  slot1Sim (SubIn := HComMulSubIn) (SubOut := HComMulSubOut) (NQ₂ := HComMulOfHCom2NQ)
    (NR₂ := HComMulOfHCom2NR) HComMulInput HComMulOutput MulNetQ MulNetR
    (dynStringOTWordSim MulOTSID mulOTLen)

/-- Simulator for `hComMulWordProtocolOfHCom2OT cap` against `fHComMulWord cap`:
`hComMulWordSlotSimOfOT` run on top of `hComMulWordSimOfHCom2 cap`. -/
@[expose] def hComMulWordSimOfHCom2OT (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR :=
  compSim (hComMulWordSimOfHCom2 cap) hComMulWordSlotSimOfOT

/-- Number of calls that reach the string-OT session when `q` calls enter the composition
(environment alone for `dummyAdversary`, or environment and adversary together under
`absorbAdversary`): `q` absorbed by the hybrid protocol (`4 * κ + 8`) and then by the uniform
two-session `sessionHopPoly` bound (`2 * (228 * κ + 408)`). -/
@[expose] def hComMulOTCalls (κ q : ℕ) : ℕ :=
  ucAbsorbBound (ucAbsorbBound q (4 * κ + 8)) (2 * (228 * κ + 408))

/-- Statistical error of the string-OT session of `hComMulWordProtocolOfHCom2OT` when `q` calls
enter the composition: `2⁻¹ ^ (κ + 1)` for each string OT it can open. -/
@[expose] def hComMulOTErr (κ q : ℕ) : ℝ≥0 :=
  ((ucAbsorbBound (hComMulOTCalls κ q) 1 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)

/-! ### Strict-PPT certificates -/

/-- `hComMulWordProtocolOfHCom2OT cap` is uniform strict PPT whenever `cap` is computable in
polynomial time from unary `κ` to binary `encNat`. -/
theorem hComMulWordProtocolOfHCom2OT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordProtocolOfHCom2OT cap).IsPPT hcomMulPartyPort hComMulOfHCom2OTCompNetPort := by
  obtain ⟨cert, budget, hsteady, hbudget, hsends⟩ := hComMulHybridWord_exists_steady_cert hcap
  exact composeHetFamily_isPPT_of_steady (subParty := hcomMulSubPartyPort)
    (fun
      | 0 => WordPort.computable_partyIndex (.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder)
      | 1 => WordPort.computable_partyIndex (subSessionInputPort mulOTSIDDecoder fotBitsIn))
    cert hsteady budget hbudget hsends fun
      | 0 => comAndWordProtocol_isPPT (computable_mulExtCap hcap)
      | 1 => dynStringOTWordProtocol_isPPT mulOTSIDDecoder (computable_mulOTLen_unary .id')

/-- The session-`1` simulator is `SteadyAdversaryAdmissible` against the network of
`hComMulWordProtocolOfHCom2 cap`. -/
theorem steadyAdversaryAdmissible_hComMulWordSlotSimOfOT :
    SteadyAdversaryAdmissible hComMulOfHCom2RealNetPort hComMulOfHCom2OTRealNetPort
      hComMulWordSlotSimOfOT :=
  SteadyAdversaryAdmissible.slot1Sim (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
    (NQ₂ := HComMulOfHCom2NQ) (NR₂ := HComMulOfHCom2NR) hcomMulPartyPort mulNetPort
    hcomMulSubPartyPort (dynStringOTRealNetPort mulOTSIDDecoder)
    (singleSlotPort comAndFullNetPort fun e : Fin 1 => hcomMulSubBackPort e.succ)
    (steadyAdversaryAdmissible_dynStringOTWordSim mulOTSIDDecoder (computable_mulOTLen_unary .id'))

/-- `hComMulWordSimOfHCom2OT cap` is itself `SteadyAdversaryAdmissible`, so it can in turn be
simulated by the simulator of an outer protocol that calls `fHComMulWord cap`. -/
theorem steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible hcomMulIdealNetPort hComMulOfHCom2OTRealNetPort
      (hComMulWordSimOfHCom2OT cap) :=
  steadyAdversaryAdmissible_hComMulWordSlotSimOfOT.compSim
    ((steadyAdversaryAdmissible_hComMulWordSlotSimOfHCom2 hcap).compSim
      (steadyAdversaryAdmissible_hComMulSimWord hcap))

/-- `hComMulWordSimOfHCom2OT cap` is uniform strict PPT whenever `cap` is computable in polynomial
time from unary `κ` to binary `encNat`. -/
theorem hComMulWordSimOfHCom2OT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordSimOfHCom2OT cap).IsPPT hcomMulIdealNetPort hComMulOfHCom2OTRealNetPort :=
  steadyAdversaryAdmissible_hComMulWordSlotSimOfOT.isPPT_compSim (hComMulWordSimOfHCom2_isPPT hcap)

/-- Every `SteadyAdversaryAdmissible` adversary `A` on `hComMulWordProtocolOfHCom2OT cap` yields a
strict-PPT adversary `compSim (hComMulWordSimOfHCom2OT cap) A` on `fHComMulWord cap`. -/
theorem isPPT_compSim_hComMulWordSimOfHCom2OT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hComMulOfHCom2OTRealNetPort control A) :
    (compSim (hComMulWordSimOfHCom2OT cap) A).IsPPT hcomMulIdealNetPort control :=
  hA.isPPT_compSim (hComMulWordSimOfHCom2OT_isPPT hcap)

/-! ### Pointwise statistical bounds -/

/-- Unless the receiver is the only corrupted party, replacing `fMulOTWord` by
`dynStringOTWordProtocol` on session `1` is undetectable by every environment. -/
theorem advantage_hComMulWordProtocolOfHCom2OT_slotSim_eq_zero (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2OT cap) (hComMulWordProtocolOfHCom2 cap)
      (dummyAdversary 2 _ _) hComMulWordSlotSimOfOT C Z κ z = 0 := by
  refine nonpos_iff_eq_zero.mp ((advantage_composeHetFamily_slot1_le (hComMulHybridWord cap)
    (dynStringOTWordProtocol MulOTSID mulOTLen)
    (singleSlotProto (comAndWordProtocol (mulExtCap cap)) fun e : Fin 1 =>
      hComMulWordIdealSubs cap e.succ)
    (dynStringOTWordSim MulOTSID mulOTLen) C Z κ z).trans_eq ?_)
  refine Game.advantage_eq_zero_iff.mpr ?_
  exact (eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver mulOTLen hC _ κ
    z).trans (eval_exec_fMulOTWord_eq mulOTLen _ C _ κ z).symm

private theorem isQueryBounded_slot1HopEnv (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded (hetSessionHopEnv C (hComMulHybrid cap)
      (twoSlotProto (comAndProtocol (mulExtCap cap))
        (dynStringOTWordProtocol MulOTSID mulOTLen))
      (singleSlotProto (comAndProtocol (mulExtCap cap)) fun e : Fin 1 =>
        hComMulIdealSubs cap e.succ)
      (slot1SimFamily (SubIn := HComMulSubIn) (SubOut := HComMulSubOut) (NQ₂ := HComMulOfHCom2NQ)
        (NR₂ := HComMulOfHCom2NR) (dynStringOTWordSim MulOTSID mulOTLen)) Z 1 κ z)
      (hComMulOTCalls κ q) := by
  have hlen (κ : ℕ) : mulOTLen κ ≤ (2 * Polynomial.X + 3 : Polynomial ℕ).eval κ := by
    simp only [mulOTLen, mulCheckReps, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hcom := comAndProtocol_polyBounded (mulExtCap cap)
  have hbudget : (sessionHopPoly 2 (Polynomial.C q) (4 * Polynomial.X + 8)
      (117 * Polynomial.X + 187) (3 * Polynomial.X + 5) 35).eval κ = hComMulOTCalls κ q := by
    simp only [sessionHopPoly, sessionUnitPoly, eval_absorbPoly, hComMulOTCalls, ucAbsorbBound,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  rw [← hbudget]
  refine isQueryBounded_hetSessionHopEnv (hComMulHybrid_polyBounded cap) ?_ ?_ ?_ hq 1
  · exact fun
      | 0 => hcom.mono fun κ => by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_ofNat]
          omega
      | 1 => (dynStringOTWordProtocol_polyBounded MulOTSID hlen).mono fun κ => by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_ofNat]
          omega
  · exact fun
      | 0 => hcom
      | 1 => (hComMulIdealSubs_polyBounded cap 1).mono fun κ => by simp
  · exact fun
      | 0 => (dummyAdversary_polyBounded 2 _ _).mono fun κ => by simp
      | 1 => dynStringOTWordSim_polyBounded MulOTSID mulOTLen

/-- Replacing `fMulOTWord` by `dynStringOTWordProtocol` on session `1` costs at most
`hComMulOTErr κ q` against an environment that makes at most `q` calls. -/
theorem advantage_hComMulWordProtocolOfHCom2OT_slotSim_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (hComMulWordProtocolOfHCom2OT cap) (hComMulWordProtocolOfHCom2 cap)
      (dummyAdversary 2 _ _) hComMulWordSlotSimOfOT C Z κ z ≤ hComMulOTErr κ q := by
  have hreal := (eval_exec_composeHetFamily_hComMulHybridWord_eq cap _
    (dummyAdversary 2 _ _) C Z κ z).trans (eval_exec_composeHetFamily_congr (hComMulHybrid cap)
      (σ := twoSlotProto (comAndWordProtocol (mulExtCap cap))
        (dynStringOTWordProtocol MulOTSID mulOTLen))
      (σ' := twoSlotProto (comAndProtocol (mulExtCap cap))
        (dynStringOTWordProtocol MulOTSID mulOTLen))
      (fun
        | 0, D => eval_exec_comAndWordProtocol_eq (mulExtCap cap) _ C D κ []
        | 1, _ => rfl) _ Z z)
  have hideal := (eval_exec_composeHetFamily_hComMulHybridWord_eq cap _
    hComMulWordSlotSimOfOT C Z κ z).trans (eval_exec_composeHetFamily_congr (hComMulHybrid cap)
      (σ := singleSlotProto (comAndWordProtocol (mulExtCap cap)) fun e : Fin 1 =>
        hComMulWordIdealSubs cap e.succ)
      (σ' := singleSlotProto (comAndProtocol (mulExtCap cap)) fun e : Fin 1 =>
        hComMulIdealSubs cap e.succ)
      (fun
        | 0, D => eval_exec_comAndWordProtocol_eq (mulExtCap cap) _ C D κ []
        | 1, D => eval_exec_fMulOTWord_eq mulOTLen _ C D κ []) _ Z z)
  unfold hComMulWordProtocolOfHCom2OT hComMulWordProtocolOfHCom2
  rw [advantage, hreal, hideal]
  exact (advantage_composeHetFamily_slot1_le (hComMulHybrid cap)
    (dynStringOTWordProtocol MulOTSID mulOTLen)
    (singleSlotProto (comAndProtocol (mulExtCap cap)) fun e : Fin 1 => hComMulIdealSubs cap e.succ)
    (dynStringOTWordSim MulOTSID mulOTLen) C Z κ z).trans
      (advantage_dynStringOTWord_multiSession_dummy_le mulOTLen C _ κ (hComMulOTCalls κ q) z
        (isQueryBounded_slot1HopEnv cap C Z κ q z hq))

private theorem advantage_compSim_le_of_slotSim (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (h : advantage (hComMulWordProtocolOfHCom2OT cap) (hComMulWordProtocolOfHCom2 cap)
      (dummyAdversary 2 _ _) hComMulWordSlotSimOfOT C (absorbAdversary C A Z) κ z ≤ ε) :
    advantage (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) C Z κ z ≤ hComMulOfHCom2Err cap κ + ε := by
  rw [advantage_compSim, add_comm]
  exact (advantage_triangle _ (hComMulWordProtocolOfHCom2 cap) _ _ hComMulWordSlotSimOfOT _
    C _ κ z).trans (add_le_add h
      (advantage_hComMulWordProtocolOfHCom2_compSim_le cap hComMulWordSlotSimOfOT C _ κ z))

/-- For an arbitrary, possibly unbounded, adversary `A` and an environment that together make at
most `q` calls, the distinguishing advantage between `hComMulWordProtocolOfHCom2OT cap` with `A` and
`fHComMulWord cap` with `compSim (hComMulWordSimOfHCom2OT cap) A` is at most
`hComMulOfHCom2Err cap κ + hComMulOTErr κ q`. -/
theorem advantage_hComMulWordProtocolOfHCom2OT_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) C Z κ z ≤
        hComMulOfHCom2Err cap κ + hComMulOTErr κ q :=
  advantage_compSim_le_of_slotSim cap A C Z κ z
    (advantage_hComMulWordProtocolOfHCom2OT_slotSim_le cap C _ κ q z hq)

/-- Unless the receiver is the only corrupted party, the bound of
`advantage_hComMulWordProtocolOfHCom2OT_compSim_le` holds without the string-OT term and for every
environment. -/
theorem advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) C Z κ z ≤ hComMulOfHCom2Err cap κ :=
  (advantage_compSim_le_of_slotSim cap A C Z κ z
    (advantage_hComMulWordProtocolOfHCom2OT_slotSim_eq_zero cap hC _ κ z).le).trans_eq (add_zero _)

/-! ### Source profiles -/

/-- Source profile of `hComMulWordProtocolOfHCom2OT` over the control port `control`. Adversaries
are `SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT, except
that at `C = {1}` the interaction with the adversary makes polynomially many calls (`#10521`). -/
@[expose] def hComMulOfHCom2OTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R where
  network := hComMulOfHCom2OTRealNetPort
  adversary A := SteadyAdversaryAdmissible hComMulOfHCom2OTRealNetPort control A
  tester A C Z := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∃ pZ, (absorbAdversary C A Z).PolyBounded pZ

/-- `hComMulOfHCom2OTSource control` indexed by the number of calls that the environment and the
adversary make together at `C = {1}`. -/
@[expose] def hComMulOfHCom2OTCallSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R ℕ where
  adversary := (hComMulOfHCom2OTSource control).Eligible control
  tester κ q A C Z draw := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- `hComMulTarget Q R` over the control port `control`, with a trivial call index. -/
@[expose] def hComMulCallTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      Q R ℕ where
  adversary := (hComMulTarget Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- `dummyAdversary` is eligible in `hComMulOfHCom2OTSource` over the real-network port. -/
theorem hComMulOfHCom2OTSource_eligible_dummy :
    (hComMulOfHCom2OTSource hComMulOfHCom2OTRealNetPort).Eligible hComMulOfHCom2OTRealNetPort
      (dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hComMulOfHCom2OTRealNetPort,
    steadyAdversaryAdmissible_dummy 2 hComMulOfHCom2OTRealNetPort⟩

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.ConcreteWitness` pairing every eligible adversary `A` with
`compSim (hComMulWordSimOfHCom2OT cap) A`. The error at `q` calls is
`hComMulOfHCom2Err cap κ + hComMulOTErr κ q`. No polynomial bound on `cap` is needed. -/
theorem hComMulWordOfHCom2OT_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTSource control).Eligible control A) :
    Computational.ConcreteWitness (hComMulOfHCom2OTCallSource control) (hComMulCallTarget control)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) (fun _ q => q)
      (fun κ q => hComMulOfHCom2Err cap κ + hComMulOTErr κ q) where
  eligible := ⟨isPPT_compSim_hComMulWordSimOfHCom2OT hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact cap A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_hComMulWordProtocolOfHCom2OT_compSim_le cap A C Z κ q z (hq z hz)

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.ConcreteEmulates` of `fHComMulWord cap` by
`hComMulWordProtocolOfHCom2OT cap` over ideal `fHCom2Word` and `fot Bool`, with an error that is
uniform in the adversary. -/
theorem hComMulWordOfHCom2OT_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulOfHCom2OTCallSource control) (hComMulCallTarget control)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol (fun _ q => q)
      (fun κ q => hComMulOfHCom2Err cap κ + hComMulOTErr κ q) :=
  fun _ hA => ⟨_, hComMulWordOfHCom2OT_concreteWitness hcap control hA⟩

/-- The error of `hComMulWordOfHCom2OT_concreteEmulates` is negligible for polynomially bounded
capacity and call schedules. -/
theorem negligible_hComMulOfHCom2OTErr {cap q : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap)
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => hComMulOfHCom2Err cap κ + hComMulOTErr κ (q κ)) := by
  have := negligible_hComMulOfHCom2Err hcapPoly
  unfold hComMulOTErr hComMulOTCalls ucAbsorbBound
  negligible

private theorem hComMulWordOfHCom2OTWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control (hComMulOfHCom2OTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfHCom2OT cap) A) := by
  have w := hComMulWordOfHCom2OT_concreteWitness hcap control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_hComMulOfHCom2OTErr hcapPoly (.const 0)) fun κ =>
      w.bound κ 0 C Z draw (.inl hC)
  · exact negligible_of_le (negligible_hComMulOfHCom2OTErr hcapPoly (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate step of `#1212` (uncapped target, `#10521`): against `dummyAdversary`,
`hComMulWordSimOfHCom2OT cap` itself is an asymptotic `Computational.Witness` for polynomially
bounded `cap`. -/
theorem hComMulWordOfHCom2OTDummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hComMulOfHCom2OTRealNetPort
      (hComMulOfHCom2OTSource hComMulOfHCom2OTRealNetPort)
      (hComMulTarget HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR)
      (hComMulWordSimOfHCom2OT cap) :=
  have w := hComMulWordOfHCom2OTWitness hcap hcapPoly hComMulOfHCom2OTSource_eligible_dummy
  ⟨⟨hComMulWordSimOfHCom2OT_isPPT hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ =>
    (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step of `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target,
`#10521`): `Computational.EmulatesOn` of `fHComMulWord cap` by `hComMulWordProtocolOfHCom2OT cap`
over ideal `fHCom2Word` and `fot Bool`, for polynomially bounded `cap`. -/
theorem hComMulWordOfHCom2OT_emulatesOn_fHComMulWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2OTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol :=
  fun _ hA => ⟨_, hComMulWordOfHCom2OTWitness hcap hcapPoly hA⟩

/-- `hComMulWordOfHCom2OT_emulatesOn_fHComMulWord_admissible`, with the same model boundary, for the
abstract functionality `fHComMul cap` through `eval_exec_fHComMulWord_eq`. -/
theorem hComMulWordOfHCom2OT_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfHCom2OTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfHCom2OT cap) (fHComMul cap).toProtocol :=
  fun A hA =>
    let ⟨S, w⟩ := hComMulWordOfHCom2OT_emulatesOn_fHComMulWord_admissible hcap hcapPoly control A hA
    ⟨S, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq (eval_exec_fHComMulWord_eq cap S C Z))⟩

end Cslib.Crypto.Protocols.UC

end

end
