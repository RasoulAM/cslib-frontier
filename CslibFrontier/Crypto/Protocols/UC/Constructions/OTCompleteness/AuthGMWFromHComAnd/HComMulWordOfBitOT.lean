/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.BitOTWordRealize

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Party Committed Multiplication over Bit OT Alone

Intermediate step toward `#1212`: `hComMulWordProtocolOfBitOT` replaces the ideal homomorphic
commitment subroutine `fHCom2Word` inside session `0` (`comAndWordProtocol`) of
`hComMulWordProtocolOfHCom2OT` with the bidirectional bit-OT commitment protocol
`hCom2BitOTWordProtocol`, while keeping the dynamic multi-session string-OT protocol
`dynStringOTWordProtocol` on session `1`. The resulting strict-PPT protocol realizes
`fHComMulWord` (and the abstract functionality `fHComMul`) with ideal 1-out-of-2 bit OT
`fot Bool` as its sole ideal subroutine (including the party-swapped direction
`(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT inside `hCom2BitOTWordProtocol`; no OT reversal).

The security proof plugs `hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap)))` into session `0`
via `singleSlotSim` (`hComMulWordSlotSimOfBitOT cap`) and composes it on top of
`hComMulWordSimOfHCom2OT cap`. Replacing `fHCom2Word` adds the unconditional pointwise error
`2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` (and `0` when both parties share the same corruption status),
while the string-OT session on slot `1` contributes `hComMulOTErr` only when `C = {1}`.

## Call budgets

When `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C` (i.e., `C ∈ {∅, {0}, {0, 1}}`), string OT is simulated
exactly and no call bound is needed. When `C = {1}`, absorbing `hComMulWordSlotSimOfBitOT cap`
(whose call budget is `hComMulBitOTSlotSimBudget κ = 288 * κ + 289`) maps `q` combined
environment-and-adversary calls to `ucAbsorbBound q (288 * κ + 289)` calls entering
`hComMulWordProtocolOfHCom2OT`. Because `Environment.IsPPT` does not bound that count in an
untruncated execution (`#10521`), `C = {1}` carries an explicit polynomial call-bound condition.

## Model boundary and scope

All results live in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model, with no computational hardness assumption. They are
intermediate steps toward `#1212`, not unrestricted `Computational.Realizes`:

* **Hybrid functionalities:** the only remaining ideal subroutine is `fot Bool` (across nested
  dynamic-SID sessions in `hComBitOTWordProtocol` and `dynStringOTWordProtocol`, plus the
  party-swapped `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT in session `1` of
  `hCom2BitOTWordProtocol`). Authenticated channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modelled inline, and the challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists (`#1212`).
* **Adversaries:** `hComMulOfBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`); `dummyAdversary` satisfies the restriction unconditionally.
  The pointwise advantage bounds hold for arbitrary, possibly unbounded, adversaries and
  environments.
* **Environments:** unrestricted beyond strict PPT for every corruption set except `{1}`, where the
  interaction `absorbAdversary C A Z` must make polynomially many calls (`#10521`).
* **Uncapped target:** the target profile is `hComMulTarget`, without a `Computational.ExecCap`
  bound (`#10521`).
* **Capacity:** the strict-PPT and emulation theorems assume `cap` is computable in polynomial time
  from unary `κ` to unary `cap κ`, matching `hCom2BitOTWordProtocol_isPPT` (which exchanges strings
  of length `extCap (mulExtCap cap) κ + κ`).
* **Auxiliary input:** `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice.
* No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndBitOTWordProtocol`: `comAndHybridWord` composed over
  `hCom2BitOTWordProtocol`.
* `Cslib.Crypto.Protocols.UC.hComMulOfBitOTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.hComMulOfBitOTRealNetPort`: composed and routed network ports.
* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfBitOT`: the composed bit-OT-hybrid protocol.
* `Cslib.Crypto.Protocols.UC.hComMulWordSlotSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.hComMulWordSimOfBitOT`: the session-`0` simulator, and its
  composition with `hComMulWordSimOfHCom2OT`.
* `Cslib.Crypto.Protocols.UC.hComMulOfBitOTErr`,
  `Cslib.Crypto.Protocols.UC.hComMulBitOTOTErr`,
  `Cslib.Crypto.Protocols.UC.hComMulOfBitOTTotalErr`: unconditional commitment/multiplication,
  call-indexed string-OT, and combined statistical errors.
* `Cslib.Crypto.Protocols.UC.hComMulOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.hComMulOfBitOTCallSource`: asymptotic and call-indexed source
  profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulWordProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hComMulWordSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.hComMulWordSimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hComMulWordSimOfBitOT`: strict-PPT and steadiness
  certificates.
* `Cslib.Crypto.Protocols.UC.hComMulWordSlotSimOfBitOT_isBounded`: call budget of the
  session-`0` simulator.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfBitOT_slotSim_le`: replacing
  `fHCom2Word` inside session `0`, for every corruption set and environment.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWordProtocolOfBitOT_dummy_le`: pointwise
  advantage bounds.
* `Cslib.Crypto.Protocols.UC.negligible_hComMulOfBitOTTotalErr`: negligibility of the combined
  error for polynomially bounded capacity and call schedules.
* `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOTDummyWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOTWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_emulatesOn_fHComMulWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComMulWordOfBitOT_emulatesOn_admissible`: concrete and asymptotic
  emulation of `fHComMulWord` and `fHComMul`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability HCom HComMulProtoWordInternal HComMulSimWord
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Interfaces, composed protocol, and simulators -/

/-- Unrouted network queries of `comAndBitOTWordProtocol`. -/
abbrev ComAndBitOTFullNetQ : Type := ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2BitOTCompNetQ

/-- Unrouted network replies of `comAndBitOTWordProtocol`. -/
abbrev ComAndBitOTFullNetR : Type := ComAndNetR ⊕ RoutedNetR HComOutput HCom2BitOTCompNetR

/-- Unrouted network port of `comAndBitOTWordProtocol`. -/
@[expose] def comAndBitOTFullNetPort : WordPort ComAndBitOTFullNetQ ComAndBitOTFullNetR :=
  WordPort.sum comAndNetPort hCom2BitOTRoutedNetPort

/-- Word-state committed-AND protocol composed directly over `hCom2BitOTWordProtocol`. -/
@[expose] def comAndBitOTWordProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComAndInput HComAndOutput ComAndBitOTFullNetQ ComAndBitOTFullNetR :=
  compose (comAndHybridWord cap) (hCom2BitOTWordProtocol (extCap cap))

/-- Session-indexed backdoor queries of `hComMulWordProtocolOfBitOT`: session `0` exposes the
network of `comAndBitOTWordProtocol`, session `1` that of `dynStringOTWordProtocol`. -/
@[expose, reducible] def HComMulOfBitOTNQ : Fin 2 → Type :=
  Fin.cases ComAndBitOTFullNetQ fun _ : Fin 1 => DynStringOTCompNetQ MulOTSID

/-- Session-indexed backdoor replies of `hComMulWordProtocolOfBitOT`. -/
@[expose, reducible] def HComMulOfBitOTNR : Fin 2 → Type :=
  Fin.cases ComAndBitOTFullNetR fun _ : Fin 1 => DynStringOTCompNetR

/-- Composed network queries of `hComMulWordProtocolOfBitOT`. -/
abbrev HComMulOfBitOTCompNetQ : Type :=
  HetMultiNetQ 2 MulNetQ fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulOfBitOTNQ j)

/-- Composed network replies of `hComMulWordProtocolOfBitOT`. -/
abbrev HComMulOfBitOTCompNetR : Type :=
  MulNetR ⊕ ((j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulOfBitOTNR j))

/-- Routed real-network queries of `hComMulWordProtocolOfBitOT`. -/
abbrev HComMulOfBitOTRealQ : Type := RoutedNetQ 2 HComMulInput HComMulOfBitOTCompNetQ

/-- Routed real-network replies of `hComMulWordProtocolOfBitOT`. -/
abbrev HComMulOfBitOTRealR : Type := RoutedNetR HComMulOutput HComMulOfBitOTCompNetR

/-- Composed network port of `hComMulWordProtocolOfBitOT`: `comAndBitOTFullNetPort` on session `0`
and `dynStringOTRealNetPort` on session `1`, each behind its party port. -/
@[expose] def hComMulOfBitOTCompNetPort :
    WordPort HComMulOfBitOTCompNetQ HComMulOfBitOTCompNetR :=
  mulNetPort.hetMultiNet fun j => (hcomMulSubPartyPort j).sum
    (singleSlotPort comAndBitOTFullNetPort
      (fun _ : Fin 1 => dynStringOTRealNetPort mulOTSIDDecoder) j)

/-- Routed real-network port of `hComMulWordProtocolOfBitOT`. -/
@[expose] def hComMulOfBitOTRealNetPort :
    WordPort HComMulOfBitOTRealQ HComMulOfBitOTRealR :=
  hcomMulPartyPort.sum hComMulOfBitOTCompNetPort

/-- `hComMulHybridWord cap` over `comAndBitOTWordProtocol (mulExtCap cap)` and
`dynStringOTWordProtocol MulOTSID mulOTLen`: the two-party committed-multiplication protocol in the
bit-OT-hybrid model (`fot Bool` alone, including `(fot Bool).embedPair 1 0 _`). -/
@[expose] def hComMulWordProtocolOfBitOT (cap : ℕ → ℕ) :
    Protocol 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ HComMulOfBitOTCompNetR :=
  composeHetFamily (hComMulHybridWord cap)
    (twoSlotProto (comAndBitOTWordProtocol (mulExtCap cap))
      (dynStringOTWordProtocol MulOTSID mulOTLen))

/-- `hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap)))` lifted to session `0`: simulates the
network of `hComMulWordProtocolOfBitOT cap` from that of `hComMulWordProtocolOfHCom2OT cap`. -/
@[expose] def hComMulWordSlotSimOfBitOT (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ HComMulOfHCom2OTCompNetR
      HComMulOfBitOTRealQ HComMulOfBitOTRealR :=
  singleSlotSim (m := 1) (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
    (NQ₁₀ := ComAndBitOTFullNetQ) (NR₁₀ := ComAndBitOTFullNetR)
    (NQ₂₀ := ComAndFullNetQ) (NR₂₀ := ComAndFullNetR)
    (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID) (TailNR := fun _ => DynStringOTCompNetR)
    HComMulInput HComMulOutput MulNetQ MulNetR
    (hybridSim (In := HComAndInput) (Out := HComAndOutput) (NetQ := ComAndNetQ) (NetR := ComAndNetR)
      (hCom2BitOTSimWord (extCap (mulExtCap cap))))

/-- Simulator for `hComMulWordProtocolOfBitOT cap` against `fHComMulWord cap`:
`hComMulWordSlotSimOfBitOT cap` run on top of `hComMulWordSimOfHCom2OT cap`. -/
@[expose] def hComMulWordSimOfBitOT (cap : ℕ → ℕ) :
    ExecAdversary 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      HComMulOfBitOTRealQ HComMulOfBitOTRealR :=
  compSim (hComMulWordSimOfHCom2OT cap) (hComMulWordSlotSimOfBitOT cap)

/-- Per-activation call budget of `hComMulWordSlotSimOfBitOT cap`, independent of `cap`. -/
@[expose] def hComMulBitOTSlotSimBudget (κ : ℕ) : ℕ := 288 * κ + 289

/-- Call-independent statistical error of `hComMulWordProtocolOfBitOT cap`: the bidirectional bit-OT
commitment error `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` plus `hComMulOfHCom2Err cap κ`. -/
@[expose] def hComMulOfBitOTErr (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ + hComMulOfHCom2Err cap κ

/-- Statistical error of the string-OT session of `hComMulWordProtocolOfBitOT` when `q` calls enter
the composition, after absorbing `hComMulWordSlotSimOfBitOT`. -/
@[expose] def hComMulBitOTOTErr (κ q : ℕ) : ℝ≥0 :=
  hComMulOTErr κ (ucAbsorbBound q (hComMulBitOTSlotSimBudget κ))

/-- Total statistical error of `hComMulWordProtocolOfBitOT cap` when `q` calls enter the
composition. -/
@[expose] def hComMulOfBitOTTotalErr (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  hComMulOfBitOTErr cap κ + hComMulBitOTOTErr κ q

/-! ### Strict-PPT and steady-admissibility certificates -/

private theorem computable_extCap_mulExtCap_unary {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (extCap (mulExtCap cap)) encUnary encUnary := by
  have hmul : ComputableInPolyTime (mulExtCap cap) encUnary encUnary := by
    have _ := computable_mulOTLen_unary .id'
    realize_ppt [mulExtCap, mulSlotStride, mulCheckReps]
  realize_ppt [extCap]

/-- `hComMulWordProtocolOfBitOT cap` is uniform strict PPT whenever `cap` is computable in
polynomial time from unary `κ` to unary `cap κ`. -/
theorem hComMulWordProtocolOfBitOT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComMulWordProtocolOfBitOT cap).IsPPT hcomMulPartyPort hComMulOfBitOTCompNetPort := by
  have hcapNat : ComputableInPolyTime cap encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨cert, budget, hsteady, hbudget, hsends⟩ := hComMulHybridWord_exists_steady_cert hcapNat
  exact composeHetFamily_isPPT_of_steady (subParty := hcomMulSubPartyPort)
    (fun
      | 0 => WordPort.computable_partyIndex (.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder)
      | 1 => WordPort.computable_partyIndex (subSessionInputPort mulOTSIDDecoder fotBitsIn))
    cert hsteady budget hbudget hsends fun
      | 0 => comAndHybridWord_isPPT_compose (computable_mulExtCap hcapNat)
          (hCom2BitOTWordProtocol_isPPT (computable_extCap_mulExtCap_unary hcap))
      | 1 => dynStringOTWordProtocol_isPPT mulOTSIDDecoder (computable_mulOTLen_unary .id')

/-- The session-`0` simulator `hComMulWordSlotSimOfBitOT cap` is `SteadyAdversaryAdmissible`
against the network of `hComMulWordProtocolOfHCom2OT cap`. -/
theorem steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible hComMulOfHCom2OTRealNetPort hComMulOfBitOTRealNetPort
      (hComMulWordSlotSimOfBitOT cap) :=
  SteadyAdversaryAdmissible.singleSlotSim (m := 1) (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
    hcomMulPartyPort mulNetPort hcomMulSubPartyPort comAndBitOTFullNetPort comAndFullNetPort
    (fun _ : Fin 1 => dynStringOTRealNetPort mulOTSIDDecoder)
    ((steadyAdversaryAdmissible_hCom2BitOTSimWord
      (computable_extCap_mulExtCap_unary hcap)).hybridSim hcomAndPartyPort comAndNetPort)

/-- `hComMulWordSimOfBitOT cap` is itself `SteadyAdversaryAdmissible`, so an outer protocol calling
`fHComMulWord cap` can compose with it directly. -/
theorem steadyAdversaryAdmissible_hComMulWordSimOfBitOT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible hcomMulIdealNetPort hComMulOfBitOTRealNetPort
      (hComMulWordSimOfBitOT cap) :=
  (steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT hcap).compSim
    (steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `hComMulWordSimOfBitOT cap` is uniform strict PPT whenever `cap` is computable in polynomial
time from unary `κ` to unary `cap κ`. -/
theorem hComMulWordSimOfBitOT_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (hComMulWordSimOfBitOT cap).IsPPT hcomMulIdealNetPort hComMulOfBitOTRealNetPort :=
  (steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT hcap).isPPT_compSim
    (hComMulWordSimOfHCom2OT_isPPT (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- Every `SteadyAdversaryAdmissible` adversary `A` on `hComMulWordProtocolOfBitOT cap` yields a
strict-PPT adversary `compSim (hComMulWordSimOfBitOT cap) A` on `fHComMulWord cap`. -/
theorem isPPT_compSim_hComMulWordSimOfBitOT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hComMulOfBitOTRealNetPort control A) :
    (compSim (hComMulWordSimOfBitOT cap) A).IsPPT hcomMulIdealNetPort control :=
  hA.isPPT_compSim (hComMulWordSimOfBitOT_isPPT hcap)

/-! ### Call budget of the session-`0` simulator -/

/-- `hComMulWordSlotSimOfBitOT cap` makes at most `hComMulBitOTSlotSimBudget κ` calls per
activation. -/
theorem hComMulWordSlotSimOfBitOT_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComMulWordSlotSimOfBitOT cap κ C).IsBounded (hComMulBitOTSlotSimBudget κ) := by
  have h2 := hCom2BitOTSimWord_polyBounded (extCap (mulExtCap cap))
  have hhyb := hybridSim_polyBounded (In := HComAndInput) (Out := HComAndOutput)
    (NetQ := ComAndNetQ) (NetR := ComAndNetR) h2
  have hslot : (hComMulWordSlotSimOfBitOT cap κ C).IsBounded _ :=
    singleSlotSim_polyBounded (m := 1) (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
      (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID) (TailNR := fun _ => DynStringOTCompNetR)
      (In := HComMulInput) (Out := HComMulOutput) (NetQ := MulNetQ) (NetR := MulNetR) hhyb κ C
  refine hslot.mono ?_
  simp only [hComMulBitOTSlotSimBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-! ### Pointwise statistical bounds -/

private theorem advantage_slot0_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfBitOT cap) (hComMulWordProtocolOfHCom2OT cap)
        (dummyAdversary 2 _ _) (hComMulWordSlotSimOfBitOT cap) C Z κ z ≤
      advantage (comAndBitOTWordProtocol (mulExtCap cap)) (comAndWordProtocol (mulExtCap cap))
        (dummyAdversary 2 _ _) (hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap)))) C
        (hetSessionHopEnv C (hComMulHybridWord cap)
          (singleSlotProto (m := 1) (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
            (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID)
            (TailNR := fun _ => DynStringOTCompNetR)
            (comAndBitOTWordProtocol (mulExtCap cap))
            fun | 0 => (dynStringOTWordProtocol MulOTSID mulOTLen : Protocol 2
              (HComMulSubIn 1) (HComMulSubOut 1)
              (DynStringOTCompNetQ MulOTSID) DynStringOTCompNetR))
          (singleSlotProto (m := 1) (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
            (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID)
            (TailNR := fun _ => DynStringOTCompNetR)
            (comAndWordProtocol (mulExtCap cap))
            fun | 0 => (dynStringOTWordProtocol MulOTSID mulOTLen : Protocol 2
              (HComMulSubIn 1) (HComMulSubOut 1)
              (DynStringOTCompNetQ MulOTSID) DynStringOTCompNetR))
          (singleSlotSimFamily (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID)
            (TailNR := fun _ => DynStringOTCompNetR)
            (hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap))))) Z 0) κ z :=
  advantage_composeHetFamily_singleSlot_le (m := 1) (SubIn := HComMulSubIn)
    (SubOut := HComMulSubOut) (TailNQ := fun _ => DynStringOTCompNetQ MulOTSID)
    (TailNR := fun _ => DynStringOTCompNetR) (hComMulHybridWord cap)
    (comAndBitOTWordProtocol (mulExtCap cap)) (comAndWordProtocol (mulExtCap cap))
    (fun | 0 => dynStringOTWordProtocol MulOTSID mulOTLen)
    (hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap)))) C Z κ z

private theorem advantage_slot0_eq_hCom2 (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (D : Environment 2 HComAndInput HComAndOutput (RoutedNetQ 2 HComAndInput ComAndBitOTFullNetQ)
      (RoutedNetR HComAndOutput ComAndBitOTFullNetR)) (κ : ℕ) (z : List Bool) :
    advantage (comAndBitOTWordProtocol (mulExtCap cap)) (comAndWordProtocol (mulExtCap cap))
        (dummyAdversary 2 _ _) (hybridSim (hCom2BitOTSimWord (extCap (mulExtCap cap)))) C D κ z =
      advantage (hCom2BitOTWordProtocol (extCap (mulExtCap cap)))
        (fHCom2Word (extCap (mulExtCap cap))).toProtocol (dummyAdversary 2 _ _)
        (hCom2BitOTSimWord (extCap (mulExtCap cap))) C
        (absorbHybrid C (comAndHybridWord (mulExtCap cap)) D) κ z := by
  dsimp only [advantage, comAndBitOTWordProtocol, comAndWordProtocol]
  rw [exec_compose_dummy, eval_exec_compose_hybridSim]

/-- Replacing `fHCom2Word` by `hCom2BitOTWordProtocol` inside session `0` costs at most
`2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`, unconditionally for every capacity and environment. -/
theorem advantage_hComMulWordProtocolOfBitOT_slotSim_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfBitOT cap) (hComMulWordProtocolOfHCom2OT cap)
      (dummyAdversary 2 _ _) (hComMulWordSlotSimOfBitOT cap) C Z κ z ≤
      ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ :=
  ((advantage_slot0_le cap C Z κ z).trans_eq (advantage_slot0_eq_hCom2 cap C _ κ z)).trans
    (advantage_hCom2BitOTWord_dummy_le (extCap (mulExtCap cap)) C _ κ z)

/-- When both parties share the same corruption status (`C = ∅` or `C = {0, 1}`), replacing
`fHCom2Word` by `hCom2BitOTWordProtocol` inside session `0` is exact. -/
private theorem advantage_hComMulWordProtocolOfBitOT_slotSim_eq_zero (cap : ℕ → ℕ)
    {C : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfBitOT cap) (hComMulWordProtocolOfHCom2OT cap)
      (dummyAdversary 2 _ _) (hComMulWordSlotSimOfBitOT cap) C Z κ z = 0 :=
  nonpos_iff_eq_zero.mp (((advantage_slot0_le cap C Z κ z).trans_eq
    (advantage_slot0_eq_hCom2 cap C _ κ z)).trans_eq (Game.advantage_eq_zero_iff.mpr
      (eval_exec_hCom2BitOTWord_dummy_eq (extCap (mulExtCap cap)) hC _ κ z)))

/-- For an arbitrary, possibly unbounded, adversary `A` and an environment that together make at
most `q` calls, the distinguishing advantage between `hComMulWordProtocolOfBitOT cap` with `A` and
`fHComMulWord cap` with `compSim (hComMulWordSimOfBitOT cap) A` is at most
`hComMulOfBitOTTotalErr cap κ q`. -/
theorem advantage_hComMulWordProtocolOfBitOT_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) C Z κ z ≤ hComMulOfBitOTTotalErr cap κ q := by
  rw [advantage_compSim]
  have hq' : OracleComp.IsQueryBounded
      (absorbAdversary C (hComMulWordSlotSimOfBitOT cap) (absorbAdversary C A Z) κ z)
      (ucAbsorbBound q (hComMulBitOTSlotSimBudget κ)) :=
    Machine.isQueryBounded_link (Machine.isBounded_liftRight _
      (hComMulWordSlotSimOfBitOT_isBounded cap κ C)) hq
  refine ((advantage_triangle _ (hComMulWordProtocolOfHCom2OT cap) _ _
    (hComMulWordSlotSimOfBitOT cap) _ C _ κ z).trans (add_le_add
      (advantage_hComMulWordProtocolOfBitOT_slotSim_le cap C _ κ z)
      (advantage_hComMulWordProtocolOfHCom2OT_compSim_le cap (hComMulWordSlotSimOfBitOT cap) C _
        κ _ z hq'))).trans_eq ?_
  dsimp only [hComMulOfBitOTTotalErr, hComMulOfBitOTErr, hComMulBitOTOTErr]
  exact (add_assoc _ _ _).symm

/-- Dummy-adversary specialization of `advantage_hComMulWordProtocolOfBitOT_compSim_le`. -/
theorem advantage_hComMulWordProtocolOfBitOT_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR)
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 _ _) (hComMulWordSimOfBitOT cap) C Z κ z ≤
      hComMulOfBitOTTotalErr cap κ q := by
  rw [← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfBitOT_compSim_le cap (dummyAdversary 2 _ _) C Z κ q z
    (by rwa [absorbAdversary_dummy])

/-- Unless the receiver is the only corrupted party (`C = {1}`), the bound drops the string-OT term
and holds for every environment without a call bound. -/
theorem advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) C Z κ z ≤ hComMulOfBitOTErr cap κ := by
  rw [advantage_compSim]
  exact (advantage_triangle _ (hComMulWordProtocolOfHCom2OT cap) _ _
    (hComMulWordSlotSimOfBitOT cap) _ C _ κ z).trans (add_le_add
      (advantage_hComMulWordProtocolOfBitOT_slotSim_le cap C _ κ z)
      (advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact cap
        (hComMulWordSlotSimOfBitOT cap) hC _ κ z))

/-- When both parties are honest or both are corrupted (`C = ∅` or `C = {0, 1}`), only the
committed-AND soundness term `mulExtCap cap κ * 2⁻¹ ^ κ` remains, without a call bound. -/
theorem advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) C Z κ z ≤
      (mulExtCap cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hC' : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C := by tauto
  rw [advantage_compSim]
  have h1 := Game.advantage_eq_zero_iff.mp
    (advantage_hComMulWordProtocolOfBitOT_slotSim_eq_zero cap hC (absorbAdversary C A Z) κ z)
  have h2 := Game.advantage_eq_zero_iff.mp
    (advantage_hComMulWordProtocolOfHCom2OT_slotSim_eq_zero cap hC'
      (absorbAdversary C (hComMulWordSlotSimOfBitOT cap) (absorbAdversary C A Z)) κ z)
  rw [advantage, h1, exec_eq_exec_dummy (hComMulWordProtocolOfHCom2OT cap), h2,
    hComMulWordSimOfBitOT, exec_compSim, hComMulWordSimOfHCom2OT, exec_compSim,
    exec_eq_exec_dummy (hComMulWordProtocolOfHCom2 cap), ← advantage]
  exact advantage_hComMulWordProtocolOfHCom2_dummy_le_of_iff cap hC _ κ z

/-! ### Source profiles -/

/-- Source profile of `hComMulWordProtocolOfBitOT` over the control port `control`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT, except that
at `C = {1}` the interaction with the adversary makes polynomially many calls (`#10521`). -/
@[expose] def hComMulOfBitOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R where
  network := hComMulOfBitOTRealNetPort
  adversary A := SteadyAdversaryAdmissible hComMulOfBitOTRealNetPort control A
  tester A C Z := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∃ pZ, (absorbAdversary C A Z).PolyBounded pZ

/-- `hComMulOfBitOTSource control` indexed by the number of calls that the environment and the
adversary make together at `C = {1}`. -/
@[expose] def hComMulOfBitOTCallSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R ℕ where
  adversary := (hComMulOfBitOTSource control).Eligible control
  tester κ q A C Z draw := ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- `dummyAdversary` is eligible in `hComMulOfBitOTSource` over the real-network port. -/
theorem hComMulOfBitOTSource_eligible_dummy :
    (hComMulOfBitOTSource hComMulOfBitOTRealNetPort).Eligible hComMulOfBitOTRealNetPort
      (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hComMulOfBitOTRealNetPort,
    steadyAdversaryAdmissible_dummy 2 hComMulOfBitOTRealNetPort⟩

/-! ### Concrete and asymptotic emulation -/

/-- The error of `hComMulWordOfBitOT_concreteEmulates` is negligible for polynomially bounded
capacity and call schedules. -/
theorem negligible_hComMulOfBitOTTotalErr {cap q : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap)
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => hComMulOfBitOTTotalErr cap κ (q κ)) := by
  have hmax : PolynomiallyBounded (fun κ : ℕ => 2 * max (κ + 1) (2 * κ)) :=
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => 4 * κ + 2)).mono
      (Filter.Eventually.of_forall fun κ => by dsimp only; omega)
  have hq' : PolynomiallyBounded (fun κ => ucAbsorbBound (q κ) (hComMulBitOTSlotSimBudget κ)) := by
    unfold ucAbsorbBound hComMulBitOTSlotSimBudget
    fun_prop
  have hrest := negligible_hComMulOfHCom2OTErr hcapPoly hq'
  refine negligible_of_le (show Negligible (fun κ =>
      ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (hComMulOfHCom2Err cap κ + hComMulBitOTOTErr κ (q κ))) from by
    dsimp only [hComMulBitOTOTErr]
    negligible) fun κ => le_of_eq ?_
  dsimp only [hComMulOfBitOTTotalErr, hComMulOfBitOTErr]
  exact add_assoc _ _ _

/-- Intermediate step toward `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target
and call bound at `C = {1}`, `#10521`; not ITM UC [Canetti2020]): `Computational.ConcreteWitness`
pairing every eligible adversary `A` with `compSim (hComMulWordSimOfBitOT cap) A`, with error
`hComMulOfBitOTTotalErr cap κ q`. -/
theorem hComMulWordOfBitOT_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : (hComMulOfBitOTSource control).Eligible control A) :
    Computational.ConcreteWitness (hComMulOfBitOTCallSource control) (hComMulCallTarget control)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) (fun _ q => q)
      (hComMulOfBitOTTotalErr cap) where
  eligible := ⟨isPPT_compSim_hComMulWordSimOfBitOT hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact cap A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_hComMulWordProtocolOfBitOT_compSim_le cap A C Z κ q z (hq z hz)

/-- Intermediate step toward `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target
and call bound at `C = {1}`, `#10521`; not ITM UC [Canetti2020]): `Computational.ConcreteEmulates`
of `fHComMulWord cap` by `hComMulWordProtocolOfBitOT cap` over `fot Bool` alone, with error
uniform in the adversary. -/
theorem hComMulWordOfBitOT_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulOfBitOTCallSource control) (hComMulCallTarget control)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol (fun _ q => q)
      (hComMulOfBitOTTotalErr cap) :=
  fun _ hA => ⟨_, hComMulWordOfBitOT_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target
and polynomial call bound at `C = {1}`, `#10521`; not ITM UC [Canetti2020]): asymptotic
`Computational.Witness` pairing every eligible adversary `A` with
`compSim (hComMulWordSimOfBitOT cap) A`. -/
theorem hComMulWordOfBitOTWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ
      HComMulOfBitOTCompNetR Q R}
    (hA : (hComMulOfBitOTSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control (hComMulOfBitOTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulWordSimOfBitOT cap) A) := by
  have w := hComMulWordOfBitOT_concreteWitness hcap control hA
  have hcapPoly : PolynomiallyBounded cap := hcap.polynomiallyBounded
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_hComMulOfBitOTTotalErr hcapPoly (.const 0)) fun κ =>
      w.bound κ 0 C Z draw (.inl hC)
  · exact negligible_of_le (negligible_hComMulOfBitOTTotalErr hcapPoly (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate step toward `#1212` (uncapped target and polynomial call bound at `C = {1}`,
`#10521`; not ITM UC [Canetti2020]): against `dummyAdversary`, `hComMulWordSimOfBitOT cap` itself
is an asymptotic `Computational.Witness`. -/
theorem hComMulWordOfBitOTDummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomMulPartyPort hComMulOfBitOTRealNetPort
      (hComMulOfBitOTSource hComMulOfBitOTRealNetPort)
      (hComMulTarget HComMulOfBitOTRealQ HComMulOfBitOTRealR)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR)
      (hComMulWordSimOfBitOT cap) :=
  have w := hComMulWordOfBitOTWitness hcap hComMulOfBitOTRealNetPort
    hComMulOfBitOTSource_eligible_dummy
  ⟨⟨hComMulWordSimOfBitOT_isPPT hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ =>
    (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step toward `#1212` (`SteadyAdversaryAdmissible` source, `#5293`; uncapped target
and polynomial call bound at `C = {1}`, `#10521`; not unrestricted `Computational.Realizes` and not
ITM UC [Canetti2020]): `Computational.EmulatesOn` of `fHComMulWord cap` by
`hComMulWordProtocolOfBitOT cap` over ideal `fot Bool` alone. -/
theorem hComMulWordOfBitOT_emulatesOn_fHComMulWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfBitOTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol :=
  fun _ hA => ⟨_, hComMulWordOfBitOTWitness hcap control hA⟩

/-- `hComMulWordOfBitOT_emulatesOn_fHComMulWord_admissible`, with the same model boundary, for the
abstract functionality `fHComMul cap` through `eval_exec_fHComMulWord_eq`. -/
theorem hComMulWordOfBitOT_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulOfBitOTSource control)
      (hComMulTarget Q R) (hComMulWordProtocolOfBitOT cap) (fHComMul cap).toProtocol :=
  fun A hA =>
    let ⟨S, w⟩ := hComMulWordOfBitOT_emulatesOn_fHComMulWord_admissible hcap control A hA
    ⟨S, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq (eval_exec_fHComMulWord_eq cap S C Z))⟩

end Cslib.Crypto.Protocols.UC

end

end
