/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOT
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Multi-Party Commitment over Broadcast and Bit OT

`multiHComWordProtocolOfBC n cap` (`MultiHComWordOfBC`) emulates `fMultiHComWord n cap` over the
ideal broadcast `fMultiBCWord` and `pairCount n` ideal pairwise commitments `fHCom2Word`. This
module replaces each of those commitments by a pairwise-embedded copy of `hCom2BitOTWordProtocol`
(`HCom2.BitOTWordRealize`), at capacity `multiHComPairCap n cap`. The resulting protocol
`multiHComWordProtocolOfBCBitOT n cap` has only `fMultiBCWord` and `fot Bool` as ideal subroutines:
it uses neither a commitment functionality nor the shared broadcast transcript
`MultiHComHybridWordState.pub` of `multiHComWordProtocolOfBitOT` (#1212). Emulation holds for every
static corruption set, without a threshold.

## Proof outline

* **Pairwise slots.** `multiHComPairSlotSimOfBitOT n cap NQ₀ NR₀` runs `dummyAdversary` on slot `0`
  and the embedded simulators `multiHComPairSimOfBitOT n cap` on the slots `e.succ`. By
  `advantage_composeHetFamily_le_sum` the replacement costs at most the sum of the per-slot
  advantages. Slot `0` contributes `0`, and so does every pair whose endpoints have the same
  corruption status. Each of the `C.card * (n - C.card)` remaining pairs contributes at most
  `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. This step does not depend on the protocol in slot `0`:
  `MultiHComWordOfDolevStrongBitOT` applies it to the Dolev–Strong protocol.
* **Remaining hop.** `advantage_multiHComWordOfBC_compSim_le` applies to the slot simulator as an
  adversary and contributes `multiHComErr n cap C κ`.
* **Strict PPT.** Both simulators are `SteadyAdversaryAdmissible`, hence so is their composition
  `multiHComWordSimOfBCBitOT n cap`. It is therefore strict PPT and `AdversaryRequestCostBounded`,
  and an outer protocol calling `fMultiHComWord n cap` can compose its own simulator with it.

The error is bounded uniformly in `C` by `multiHComWordOfBitOTErr n cap κ`, the bound of
`MultiHComWordOfBitOT`.

## Model boundary

Every result is an intermediate step toward #1212 in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. None of them proves `Computational.Realizes` or `Computational.BoundedEmulation`, and no
equivalence with interactive Turing machine UC [Canetti2020] is claimed. The suffix `_of_syncAbort`
marks the first restriction below.

* **Synchronous abort (#1212).** `MultiHComNetQ.abort` aborts the sender for all honest parties at
  once through `MultiHComHybridWordState.setAbortAll` when some party is corrupted. This matches
  the abort of `fMultiHComWord`, but it is a step of the protocol model and is not derived from
  `fMultiBCWord`.
* **Local hybrids (#1212).** `fMultiBCWord` (payloads of at most `multiHComBCMsgCap = 1` bit) and
  `fot Bool` are local ideal functionalities. The broadcast is not realized here from point-to-point
  channels, and `fot Bool` is not realized from an OT protocol. Each unordered pair
  `(pair0 e, pair1 e)` uses bit OT in both directions, without OT reversal, and the authenticated
  point-to-point channels inside `hComBitOTWordProtocol` and `stringOTWordProtocol` are modeled
  inline.
* **Adversaries (#5293).** `multiHComOfBCBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`. The dummy witness has no such premise.
* **Uncapped target (#10521).** `multiHComTarget` puts no `Computational.ExecCap` on the untruncated
  ideal execution. `MultiHComWordOfBCBitOTExecCut` strengthens the target.
* **Party count.** `n` is a constant, not a function of `κ`. The pointwise bounds hold for every
  `n`, including `n = 0`; ports and certificates need `n ≥ 1`.
* **Capacity.** Certificates and emulation theorems assume
  `ComputableInPolyTime cap encUnary encUnary`, since the bit-OT commitment exchanges strings of
  length `multiHComPairCap n cap κ + κ`. This implies `PolynomiallyBounded cap`. The pointwise
  bounds hold for every `cap : ℕ → ℕ` and for unbounded adversaries and environments.
* **Auxiliary input.** Closeness is over uniform strict-PPT samplers, not non-uniform advice.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComPairSlotSimOfBitOT`: simulator for the pairwise slots, for any protocol in slot `0`.
* `multiHComOfBCBitOTSubBackPort`, `multiHComOfBCBitOTCompNetPort`,
  `multiHComOfBCBitOTRealNetPort`: word ports of the slots and of the composed network.
* `multiHComWordProtocolOfBCBitOT`, `multiHComWordSimOfBCBitOT`: the composed protocol and its
  simulator against `fMultiHComWord`.
* `multiHComOfBCBitOTSource`, `multiHComOfBCBitOTRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed source profiles.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `isPPT_composeHetFamily_multiHComPairSubsOfBitOT`,
  `steadyAdversaryAdmissible_multiHComPairSlotSimOfBitOT`,
  `advantage_composeHetFamily_multiHComPairSubsOfBitOT_le`: strict PPT, steadiness, and error of
  replacing the pairwise slots over an arbitrary protocol in slot `0`.
* `multiHComWordProtocolOfBCBitOT_isPPT`, `steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT`,
  `multiHComWordSimOfBCBitOT_isPPT`: strict-PPT and steadiness certificates.
* `advantage_multiHComWordOfBCBitOT_compSim_le`: pointwise bound for every adversary and every
  corruption set.
* `eval_exec_multiHComWordOfBCBitOT_dummy_eq`: exact simulation when no party or every party is
  corrupted.
* `multiHComWordOfBCBitOT_concreteWitness_of_syncAbort`,
  `multiHComWordOfBCBitOT_concreteEmulates_of_syncAbort`: concrete emulation with error
  `multiHComWordOfBitOTErr n cap κ`.
* `multiHComWordOfBCBitOT_dummyWitness_of_syncAbort`,
  `multiHComWordOfBCBitOT_admissibleWitness_of_syncAbort`,
  `multiHComWordOfBCBitOT_emulatesOn_admissible_of_syncAbort`: asymptotic witnesses and emulation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Replacing the pairwise slots over an arbitrary slot-`0` protocol -/

/-- Simulator for replacing every pairwise `fHCom2Word` slot of `multiHComHybridWordOfBC n cap` by
bit OT, whatever protocol with backdoor `(NQ₀, NR₀)` runs in slot `0`: `dummyAdversary` on slot `0`,
and the embedded simulators `multiHComPairSimOfBitOT n cap` on the slots `e.succ`. -/
@[expose] def multiHComPairSlotSimOfBitOT (n : ℕ) (cap : ℕ → ℕ) (NQ₀ NR₀ : Type) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
        RoutedNetQ n (MultiHComBCSubIn n j)
          (Fin.cases (motive := fun _ => Type) NQ₀ (fun _ => HCom2Backdoor) j))
      (MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (MultiHComBCSubOut n j)
        (Fin.cases (motive := fun _ => Type) NR₀ (fun _ => Option HComOutput) j)))
      (RoutedNetQ n (MultiHComInput n)
        (HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
          RoutedNetQ n (MultiHComBCSubIn n j)
            (Fin.cases (motive := fun _ => Type) NQ₀ (fun _ => HCom2BitOTCompNetQ) j)))
      (RoutedNetR (MultiHComOutput n)
        (MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (MultiHComBCSubOut n j)
          (Fin.cases (motive := fun _ => Type) NR₀ (fun _ => HCom2BitOTCompNetR) j)))) :=
  hetMultiHybridSim (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
    (NQ₁ := Fin.cases NQ₀ fun _ => HCom2BitOTCompNetQ)
    (NR₁ := Fin.cases NR₀ fun _ => HCom2BitOTCompNetR)
    (NQ₂ := Fin.cases NQ₀ fun _ => HCom2Backdoor)
    (NR₂ := Fin.cases NR₀ fun _ => Option HComOutput)
    (Fin.cases (dummyAdversary n _ _) (multiHComPairSimOfBitOT n cap))

/-- Any uniform strict-PPT protocol `π₀` in slot `0` of `multiHComHybridWordOfBC n cap`, together
with the pairwise bit-OT commitment protocols in the slots `e.succ`, gives a uniform strict-PPT
protocol, for every fixed `n ≥ 1` and `cap` computable in polynomial time from unary `κ` to unary
`cap κ`. -/
theorem isPPT_composeHetFamily_multiHComPairSubsOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {NQ₀ NR₀ : Type} {back₀ : WordPort NQ₀ NR₀}
    {π₀ : Protocol n (MultiBCInput n) (BroadcastOutput (List Bool)) NQ₀ NR₀}
    (hπ₀ : π₀.IsPPT (multiBCPartyPort n) back₀) :
    (composeHetFamily (multiHComHybridWordOfBC n cap)
      (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n) π₀
        (multiHComPairSubsOfBitOT n cap))).IsPPT (multiHComPartyPort n)
      ((multiHComBCNetPort n).hetMultiNet fun j => (multiHComBCSubPartyPort n j).sum
        (singleSlotPort back₀ (fun _ => hCom2CompNetPortOf hComBitOTRealNetPort) j)) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨pairCert⟩ := hCom2BitOTWordProtocol_isPPT
    (show ComputableInPolyTime (multiHComPairCap n cap) encUnary encUnary by
      realize_ppt [multiHComPairCap])
  exact composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n)) fun _ =>
      WordPort.computable_partyIndex hcomIn)
    (multiHComHybridWordOfBCCert n hbin) (multiHComHybridWordOfBCCert_growth_replyBound n hbin)
    (multiHComHybridWordOfBCBudget n) (computable_multiHComHybridWordOfBCBudget n)
    (isCostBounded_multiHComHybridWordOfBC cap)
    (Fin.cases hπ₀ fun e => ⟨pairCert.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

/-- `multiHComPairSlotSimOfBitOT n cap NQ₀ NR₀` is `SteadyAdversaryAdmissible` over every backdoor
port `back₀` of slot `0`, for every fixed `n ≥ 1` and `cap` computable in polynomial time from unary
`κ` to unary `cap κ`. -/
theorem steadyAdversaryAdmissible_multiHComPairSlotSimOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {NQ₀ NR₀ : Type}
    (back₀ : WordPort NQ₀ NR₀) :
    SteadyAdversaryAdmissible
      ((multiHComPartyPort n).sum ((multiHComBCNetPort n).hetMultiNet fun j =>
        (multiHComBCSubPartyPort n j).sum (singleSlotPort back₀ (fun _ => hcom2BackPort) j)))
      ((multiHComPartyPort n).sum ((multiHComBCNetPort n).hetMultiNet fun j =>
        (multiHComBCSubPartyPort n j).sum
          (singleSlotPort back₀ (fun _ => hCom2CompNetPortOf hComBitOTRealNetPort) j)))
      (multiHComPairSlotSimOfBitOT n cap NQ₀ NR₀) := by
  have hpair : ComputableInPolyTime (multiHComPairCap n cap) encUnary encUnary := by
    realize_ppt [multiHComPairCap]
  exact .hetMultiHybridSim (multiHComPartyPort n) (multiHComBCNetPort n)
    (multiHComBCSubPartyPort n)
    (singleSlotPort back₀ fun _ => hCom2CompNetPortOf hComBitOTRealNetPort)
    (singleSlotPort back₀ fun _ => hcom2BackPort)
    (Fin.cases (steadyAdversaryAdmissible_dummy n ((multiBCPartyPort n).sum back₀)) fun e =>
      (steadyAdversaryAdmissible_hCom2BitOTSimWord hpair).embedDummySim
        hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- Replacing the ideal pairwise `fHCom2Word` slots of `multiHComHybridWordOfBC n cap` by
`hCom2BitOTWordProtocol` costs an error only for the `C.card * (n - C.card)` pairs with one
corrupted and one honest endpoint, whatever protocol `π₀` runs in slot `0`. This holds for every `n`
(including `n = 0`), `cap`, static corruption set `C`, unbounded environment, `κ`, and `z`. -/
theorem advantage_composeHetFamily_multiHComPairSubsOfBitOT_le {n : ℕ} (cap : ℕ → ℕ)
    {NQ₀ NR₀ : Type} (π₀ : Protocol n (MultiBCInput n) (BroadcastOutput (List Bool)) NQ₀ NR₀)
    (C : Finset (Fin n)) (Z) (κ : ℕ) (z : List Bool) :
    advantage
        (composeHetFamily (multiHComHybridWordOfBC n cap)
          (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n) π₀
            (multiHComPairSubsOfBitOT n cap)))
        (composeHetFamily (multiHComHybridWordOfBC n cap)
          (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n) π₀
            (multiHComPairSubsWord n cap)))
        (dummyAdversary n _ _) (multiHComPairSlotSimOfBitOT n cap NQ₀ NR₀) C Z κ z ≤
      ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  refine (advantage_composeHetFamily_le_sum (multiHComHybridWordOfBC n cap) _ _ _ C Z κ z).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add (Game.advantage_self _).le
    (Finset.sum_le_sum fun e _ => advantage_multiHComPairOfBitOT_le cap C e _ κ z)).trans_eq ?_
  rw [zero_add, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    card_crossing_pairs_eq, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]

/-! ### Wire types, word ports, composed protocol, and simulator -/

/-- Backdoor query types of the subroutine slots of `multiHComWordProtocolOfBCBitOT`:
`MultiBCBackQ n` at slot `0`, and `HCom2BitOTCompNetQ` at each slot `e.succ`. -/
abbrev MultiHComOfBCBitOTSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiBCBackQ n) fun _ => HCom2BitOTCompNetQ

/-- Backdoor reply types of the subroutine slots of `multiHComWordProtocolOfBCBitOT`. -/
abbrev MultiHComOfBCBitOTSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (BroadcastBackR n (List Bool)) fun _ => HCom2BitOTCompNetR

/-- Unrouted composed network query type of `multiHComWordProtocolOfBCBitOT n cap`. -/
abbrev MultiHComOfBCBitOTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfBCBitOTSubBackQ n j)

/-- Unrouted composed network reply type of `multiHComWordProtocolOfBCBitOT n cap`. -/
abbrev MultiHComOfBCBitOTCompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfBCBitOTSubBackR n j))

/-- Statically routed real-network query type of `multiHComWordProtocolOfBCBitOT n cap`. -/
abbrev MultiHComOfBCBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiHComInput n) (MultiHComOfBCBitOTCompNetQ n)

/-- Statically routed real-network reply type of `multiHComWordProtocolOfBCBitOT n cap`. -/
abbrev MultiHComOfBCBitOTRealR (n : ℕ) : Type :=
  RoutedNetR (MultiHComOutput n) (MultiHComOfBCBitOTCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `multiBCBackPort n` at slot `0`, and the
composed network port of `hCom2BitOTWordProtocol` at each slot `e.succ`. -/
@[expose] noncomputable def multiHComOfBCBitOTSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) →
      WordPort (MultiHComOfBCBitOTSubBackQ n j) (MultiHComOfBCBitOTSubBackR n j) :=
  singleSlotPort (multiBCBackPort n) fun _ => hCom2CompNetPortOf hComBitOTRealNetPort

/-- Word port of the unrouted composed network of `multiHComWordProtocolOfBCBitOT n cap`
(`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfBCBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet fun j =>
    (multiHComBCSubPartyPort n j).sum (multiHComOfBCBitOTSubBackPort n j)

/-- Word port of the statically routed real network of `multiHComWordProtocolOfBCBitOT n cap`
(`n ≥ 1`). -/
noncomputable abbrev multiHComOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComOfBCBitOTCompNetPort n)

/-- Library construction (intermediate step of `#1212`): `multiHComHybridWordOfBC n cap` composed
with `fMultiBCWord` in slot `0` and the pairwise bit-OT commitment protocols
`multiHComPairSubsOfBitOT n cap` in the slots `e.succ`. Its only ideal subroutines are local
`fMultiBCWord` and `fot Bool`. The `C.Nonempty`-gated synchronous abort of `MultiHComNetQ.abort`
remains. -/
@[expose] def multiHComWordProtocolOfBCBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap)
    (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
      (fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
      (multiHComPairSubsOfBitOT n cap))

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`multiHComWordProtocolOfBCBitOT n cap` against `(fMultiHComWord n cap).toProtocol`, fixed before the
corruption set, the environment, and the auxiliary-input sampler. -/
@[expose] def multiHComWordSimOfBCBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n) :=
  compSim (multiHComSimWordOfBC n cap)
    (multiHComPairSlotSimOfBitOT n cap (MultiBCBackQ n) (BroadcastBackR n (List Bool)))

/-! ### Uniform strict-PPT and steadiness certificates -/

/-- For every fixed `n ≥ 1` and `cap` computable in polynomial time from unary `κ` to unary `cap κ`,
`multiHComWordProtocolOfBCBitOT n cap` is uniform strict PPT. -/
theorem multiHComWordProtocolOfBCBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComWordProtocolOfBCBitOT n cap).IsPPT
      (multiHComPartyPort n) (multiHComOfBCBitOTCompNetPort n) :=
  isPPT_composeHetFamily_multiHComPairSubsOfBitOT n hcap
    (multiHComBCSubFamily_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap) 0)

/-- `multiHComWordSimOfBCBitOT n cap` is `SteadyAdversaryAdmissible` for every fixed `n ≥ 1` and
`cap` computable in polynomial time from unary `κ` to unary `cap κ`. An outer protocol calling
`fMultiHComWord n cap` can therefore compose its simulator with it (`#1212`, `#5293`). -/
theorem steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (multiHComIdealNetPort n) (multiHComOfBCBitOTRealNetPort n)
      (multiHComWordSimOfBCBitOT n cap) :=
  (steadyAdversaryAdmissible_multiHComPairSlotSimOfBitOT n hcap (multiBCBackPort n)).compSim
    (steadyAdversaryAdmissible_multiHComSimWordOfBC n
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `multiHComWordSimOfBCBitOT n cap` is uniform strict PPT for every fixed `n ≥ 1` and `cap`
computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComWordSimOfBCBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComWordSimOfBCBitOT n cap).IsPPT
      (multiHComIdealNetPort n) (multiHComOfBCBitOTRealNetPort n) :=
  (steadyAdversaryAdmissible_multiHComPairSlotSimOfBitOT n hcap
    (multiBCBackPort n)).isPPT_compSim
      (multiHComSimWordOfBC_isPPT n (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- Composing `multiHComWordSimOfBCBitOT n cap` with any `SteadyAdversaryAdmissible` real-world
adversary (`#5293`) yields a uniform strict-PPT ideal-world adversary against
`fMultiHComWord n cap`. -/
theorem isPPT_compSim_multiHComWordSimOfBCBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (multiHComOfBCBitOTRealNetPort n) control A) :
    (compSim (multiHComWordSimOfBCBitOT n cap) A).IsPPT (multiHComIdealNetPort n) control :=
  hA.isPPT_compSim (multiHComWordSimOfBCBitOT_isPPT n hcap)

/-! ### Source profiles -/

/-- Library construction (intermediate step of `#1212`): real-world computational UC profile for
`multiHComWordProtocolOfBCBitOT n cap`. Adversaries are restricted to `SteadyAdversaryAdmissible`
(`#5293`). Static corruption sets and strict-PPT environments are not restricted further. -/
@[expose] noncomputable def multiHComOfBCBitOTSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R where
  network := multiHComOfBCBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComOfBCBitOTRealNetPort n) control A
  tester _ _ _ := True

/-- `Computational.RuntimeBudget`-indexed form of `multiHComOfBCBitOTSource` with reply-cap floor
`0`. -/
@[expose] noncomputable def multiHComOfBCBitOTRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfBCBitOTSource n control) (fun _ => 0)

/-- The dummy adversary is eligible for `multiHComOfBCBitOTSource` over
`multiHComOfBCBitOTRealNetPort n`. -/
theorem multiHComOfBCBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiHComOfBCBitOTSource n (multiHComOfBCBitOTRealNetPort n)).Eligible
      (multiHComOfBCBitOTRealNetPort n)
      (dummyAdversary n (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComOfBCBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComOfBCBitOTRealNetPort n)⟩

/-! ### Concrete statistical simulation -/

private theorem advantage_dummy_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n)) (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
        (dummyAdversary n _ _) (multiHComWordSimOfBCBitOT n cap) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [add_comm (multiHComErr n cap C κ)]
  exact (advantage_triangle _ (multiHComWordProtocolOfBC n cap) _ _ _ _ C _ κ z).trans (add_le_add
    (advantage_composeHetFamily_multiHComPairSubsOfBitOT_le cap _ C _ κ z)
    (advantage_multiHComWordOfBC_compSim_le cap _ C _ κ z))

/-- Intermediate step of `#1212` (synchronous abort `MultiHComHybridWordState.setAbortAll`, local
ideal `fMultiBCWord` and `fot Bool`; pull-based word-port model, not ITM UC [Canetti2020], and
neither `Computational.Realizes` nor `Computational.BoundedEmulation`): for every `n` (including
`n = 0`), `cap`, adversary `A`, static corruption set `C`, environment `Z`, `κ`, and `z`,
`multiHComWordProtocolOfBCBitOT n cap` under `A` is within `multiHComErr n cap C κ` plus the error
of the `C.card * (n - C.card)` crossing pairs of `(fMultiHComWord n cap).toProtocol` under
`compSim (multiHComWordSimOfBCBitOT n cap) A`. No runtime or hardness premise is needed. -/
theorem advantage_multiHComWordOfBCBitOT_compSim_le {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol A
        (compSim (multiHComWordSimOfBCBitOT n cap) A) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim]
  exact advantage_dummy_le cap C (absorbAdversary C A Z) κ z

/-- Intermediate step of `#1212` (same model boundary as
`advantage_multiHComWordOfBCBitOT_compSim_le`): exact execution equality between
`multiHComWordProtocolOfBCBitOT n cap` with `dummyAdversary` and `(fMultiHComWord n cap).toProtocol`
with `multiHComWordSimOfBCBitOT n cap` when no party or every party is corrupted, for every `n`,
`cap`, `Z`, `κ`, and `z`. -/
theorem eval_exec_multiHComWordOfBCBitOT_dummy_eq {n : ℕ} (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C = ∅ ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n)) (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfBCBitOT n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiHComWord n cap).toProtocol (multiHComWordSimOfBCBitOT n cap) C Z κ z).eval := by
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  refine (advantage_dummy_le cap C Z κ z).trans_eq ?_
  rcases hC with rfl | rfl <;> simp

/-! ### Concrete and asymptotic emulation steps -/

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring, including `SteadyAdversaryAdmissible` `#5293` and the uncapped target
`#10521`; not ITM UC [Canetti2020]): concrete witness that
`compSim (multiHComWordSimOfBCBitOT n cap) A` simulates every eligible `A`, with the same runtime
budget and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBCBitOT_concreteWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : (multiHComOfBCBitOTSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfBCBitOTRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfBCBitOT n cap) A) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfBCBitOT n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_multiHComWordOfBCBitOT_compSim_le cap A C Z κ z).trans
      (multiHComErr_add_crossing_le_global n cap C κ)

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
`multiHComWordOfBCBitOT_concreteWitness_of_syncAbort`; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): concrete emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfBCBitOT n cap` over any control port, with the same runtime budget and error
`multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfBCBitOT_concreteEmulates_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfBCBitOTRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      (fun _ b => b) (fun κ _ => multiHComWordOfBitOTErr n cap κ) :=
  fun _ hA => ⟨_, multiHComWordOfBCBitOT_concreteWitness_of_syncAbort n hcap control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
the module docstring, including the uncapped target `#10521`; not ITM UC [Canetti2020]):
`multiHComWordSimOfBCBitOT n cap` simulates `dummyAdversary` with negligible error, for every static
corruption set. No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComWordOfBCBitOT_dummyWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfBCBitOTRealNetPort n)
      (multiHComOfBCBitOTSource n (multiHComOfBCBitOTRealNetPort n))
      (multiHComTarget n (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n))
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n))
      (multiHComWordSimOfBCBitOT n cap) where
  eligible := ⟨multiHComWordSimOfBCBitOT_isPPT n hcap, trivial⟩
  carry _ _ h := h
  close C Z _ draw _ :=
    negligible_of_le (negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        (advantage_dummy_le cap C Z κ z).trans (multiHComErr_add_crossing_le_global n cap C κ)

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
`multiHComWordOfBCBitOT_concreteWitness_of_syncAbort`; not ITM UC [Canetti2020]):
`compSim (multiHComWordSimOfBCBitOT n cap) A` simulates every eligible adversary `A` with negligible
error, for every static corruption set. -/
theorem multiHComWordOfBCBitOT_admissibleWitness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTCompNetQ n) (MultiHComOfBCBitOTCompNetR n) Q R}
    (hA : (multiHComOfBCBitOTSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfBCBitOTSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfBCBitOT n cap) A) :=
  (multiHComWordOfBCBitOT_concreteWitness_of_syncAbort n hcap control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Synchronous-abort step of `#1212` over ideal `fMultiBCWord` and `fot Bool` (restrictions as in
`multiHComWordOfBCBitOT_concreteWitness_of_syncAbort`; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfBCBitOT n cap`, for every constant `n ≥ 1`, every static corruption set, and
every `cap` computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComWordOfBCBitOT_emulatesOn_admissible_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfBCBitOTSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfBCBitOT n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA => ⟨_, multiHComWordOfBCBitOT_admissibleWitness_of_syncAbort n hcap control hA⟩

end Cslib.Crypto.Protocols.UC

end
