/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrong
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Multi-Party Commitment over Dolev–Strong and Bit OT

`multiHComWordProtocolOfDolevStrong n t cap` (`MultiHComWordOfDolevStrong`) emulates
`fMultiHComWord n cap` over the synchronous signature functionality `DolevStrong.fMultiSyncSigWord`
and `pairCount n` ideal pairwise commitments `fHCom2Word`. This module replaces each of those
commitments by a pairwise-embedded copy of `hCom2BitOTWordProtocol` (`HCom2.BitOTWordRealize`), at
capacity `multiHComPairCap n cap`. The resulting protocol
`multiHComWordProtocolOfDolevStrongBitOT n t cap` has only `DolevStrong.fMultiSyncSigWord` and
`fot Bool` as ideal subroutines: neither a broadcast functionality (`fMultiBCWord`) nor a
commitment functionality (`fHCom2Word`) remains (#1212).

## Proof outline

* **Tail hop.** `multiHComWordTailSimOfDolevStrongBitOT n t cap` runs `dummyAdversary` on slot `0`
  and the embedded simulators `multiHComPairSimOfBitOT n cap` on the slots `e.succ`. By
  `advantage_composeHetFamily_le_sum` the hop to `multiHComWordProtocolOfDolevStrong n t cap` costs
  at most the sum of the per-slot advantages. Slot `0` contributes `0`, and so does every pair whose
  endpoints have the same corruption status. Each of the at most `C.card * (n - C.card)` remaining
  pairs contributes at most `2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ`. This step holds for every `C`.
* **Remaining hop.** `advantage_multiHComWordOfDolevStrong_compSim_le` applies to the tail simulator
  as an adversary. It contributes `multiHComErr n cap C κ` and needs
  `C.card ≤ t ∨ C = Finset.univ`.
* **Strict PPT.** Both simulators are `SteadyAdversaryAdmissible`, hence so is their composition
  `multiHComWordSimOfDolevStrongBitOT n t cap`. It is therefore strict PPT and
  `AdversaryRequestCostBounded`, and an outer protocol calling `fMultiHComWord n cap` can compose
  its own simulator with it.

The error is bounded uniformly in `C` by `multiHComWordOfBitOTErr n cap κ`, the bound of
`MultiHComWordOfBitOT`: the Dolev–Strong slot adds no error.

## Model boundary

Every result is an intermediate step toward #1212 in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. None of them proves `Computational.Realizes` or `Computational.BoundedEmulation`, and no
equivalence with interactive Turing machine UC [Canetti2020] is claimed. The suffix
`_of_syncAbort_of_card_le` marks the first and third restriction below.

* **Synchronous abort (#1212).** `MultiHComNetQ.abort` aborts the sender for all honest parties at
  once through `MultiHComHybridWordState.setAbortAll` when some party is corrupted. This matches
  the abort of `fMultiHComWord`, but it is a step of the protocol model and is not derived
  from the broadcast protocol.
* **Local hybrids (#1212).** `DolevStrong.fMultiSyncSigWord` (`t + 1` synchronous rounds per
  broadcast session, payloads of at most `multiHComBCMsgCap = 1` bit) and `fot Bool` are local ideal
  functionalities. They are not realized here from signatures, a public-key infrastructure, or an OT
  protocol. Each unordered pair `(pair0 e, pair1 e)` uses bit OT in both directions, without OT
  reversal, and the authenticated point-to-point channels inside `hComBitOTWordProtocol` and
  `stringOTWordProtocol` are modeled inline.
* **Corruption threshold.** Closeness needs `C.card ≤ t ∨ C = Finset.univ`. At `t = n - 1` this
  covers every `C` by `DolevStrong.card_le_pred_or_eq_univ`.
* **Constants.** `n` and `t` are constants, not functions of `κ`. The strict-PPT bounds are
  exponential in `n * (t + 2)` through `DolevStrong.dsGrowthConst`, because the protocol omits the
  two-value relay cap of [DolevStrong1983], §4, Theorem 3.
* **Adversaries (#5293).** `multiHComOfDolevStrongBitOTThresholdSource` restricts general
  adversaries to `SteadyAdversaryAdmissible`. The dummy witness has no such premise.
* **Uncapped target (#10521).** `multiHComTarget` puts no `Computational.ExecCap` on the untruncated
  ideal execution. `MultiHComWordOfDolevStrongBitOTExecCut` strengthens the target.
* **Capacity.** Certificates and emulation theorems assume
  `ComputableInPolyTime cap encUnary encUnary`, since the bit-OT commitment exchanges strings of
  length `multiHComPairCap n cap κ + κ`. This implies `PolynomiallyBounded cap`. The pointwise
  bounds hold for every `cap : ℕ → ℕ`, every `n` (including `n = 0`), and unbounded adversaries and
  environments; ports and certificates need `n ≥ 1`.
* **Auxiliary input.** Closeness is over uniform strict-PPT samplers, not non-uniform advice.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComOfDolevStrongBitOTSubBackPort`, `multiHComOfDolevStrongBitOTCompNetPort`,
  `multiHComOfDolevStrongBitOTRealNetPort`: word ports of the slots and of the composed network.
* `multiHComWordProtocolOfDolevStrongBitOT`: the composed protocol.
* `multiHComWordTailSimOfDolevStrongBitOT`, `multiHComWordSimOfDolevStrongBitOT`: simulators against
  `multiHComWordProtocolOfDolevStrong` and `fMultiHComWord`.
* `multiHComOfDolevStrongBitOTThresholdSource`, `multiHComOfDolevStrongBitOTThresholdRuntimeSource`:
  asymptotic and `Computational.RuntimeBudget`-indexed source profiles.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComWordProtocolOfDolevStrongBitOT_isPPT`,
  `steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT`,
  `multiHComWordSimOfDolevStrongBitOT_isPPT`: strict-PPT and steadiness certificates.
* `eval_exec_multiHComWordProtocolOfDolevStrongBitOT_eq_compose`: slot `0` expanded into
  `DolevStrong.multiDSHybrid` over `DolevStrong.fMultiSyncSigWord`.
* `advantage_multiHComWordOfDolevStrongBitOT_tail_le`: the tail hop, for every `C`.
* `advantage_multiHComWordOfDolevStrongBitOT_compSim_le`: pointwise bound for every adversary.
* `eval_exec_multiHComWordOfDolevStrongBitOT_dummy_eq`: exact simulation when no party or every
  party is corrupted.
* `multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_concreteEmulates_of_syncAbort_of_card_le`: concrete emulation
  with error `multiHComWordOfBitOTErr n cap κ`.
* `multiHComWordOfDolevStrongBitOT_dummyWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_admissibleWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncAbort_of_card_le`: asymptotic
  witnesses and emulation.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, word ports, composed protocol, and simulators -/

/-- Backdoor query types of the subroutine slots of `multiHComWordProtocolOfDolevStrongBitOT`:
`DolevStrong.MultiDSFullNetQ n` at slot `0`, and `HCom2BitOTCompNetQ` at each slot `e.succ`. -/
abbrev MultiHComOfDolevStrongBitOTSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiDSFullNetQ n) fun _ => HCom2BitOTCompNetQ

/-- Backdoor reply types of the subroutine slots of `multiHComWordProtocolOfDolevStrongBitOT`. -/
abbrev MultiHComOfDolevStrongBitOTSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (DSFullNetR n (List Bool)) fun _ => HCom2BitOTCompNetR

/-- Unrouted composed network query type of `multiHComWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev MultiHComOfDolevStrongBitOTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfDolevStrongBitOTSubBackQ n j)

/-- Unrouted composed network reply type of `multiHComWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev MultiHComOfDolevStrongBitOTCompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfDolevStrongBitOTSubBackR n j))

/-- Statically routed real-network query type of
`multiHComWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev MultiHComOfDolevStrongBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiHComInput n) (MultiHComOfDolevStrongBitOTCompNetQ n)

/-- Statically routed real-network reply type of
`multiHComWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev MultiHComOfDolevStrongBitOTRealR (n : ℕ) : Type :=
  RoutedNetR (MultiHComOutput n) (MultiHComOfDolevStrongBitOTCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `DolevStrong.multiDSFullNetPort n` at
slot `0`, and the composed network port of `hCom2BitOTWordProtocol` at each slot `e.succ`. -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) → WordPort (MultiHComOfDolevStrongBitOTSubBackQ n j)
      (MultiHComOfDolevStrongBitOTSubBackR n j) :=
  singleSlotPort (multiDSFullNetPort n) fun _ => hCom2CompNetPortOf hComBitOTRealNetPort

/-- Word port of the unrouted composed network of
`multiHComWordProtocolOfDolevStrongBitOT n t cap` (`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet fun j =>
    (multiHComBCSubPartyPort n j).sum (multiHComOfDolevStrongBitOTSubBackPort n j)

/-- Word port of the statically routed real network of
`multiHComWordProtocolOfDolevStrongBitOT n t cap` (`n ≥ 1`). -/
noncomputable abbrev multiHComOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComOfDolevStrongBitOTCompNetPort n)

/-- Library construction (intermediate step of `#1212`): `multiHComHybridWordOfBC n cap` composed
with `DolevStrong.multiDSWordProtocol` in slot `0` and the pairwise bit-OT commitment protocols
`multiHComPairSubsOfBitOT n cap` in the slots `e.succ`. Its only ideal subroutines are local
`DolevStrong.fMultiSyncSigWord` and `fot Bool`. The `C.Nonempty`-gated synchronous abort of
`MultiHComNetQ.abort` remains. -/
@[expose] def multiHComWordProtocolOfDolevStrongBitOT (n t : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap)
    (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
      (multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap)
      (multiHComPairSubsOfBitOT n cap))

/-- Simulator translating `multiHComWordProtocolOfDolevStrongBitOT n t cap` to
`multiHComWordProtocolOfDolevStrong n t cap` (for every `t`): `dummyAdversary` on the Dolev–Strong
slot `0`, and the embedded simulators `multiHComPairSimOfBitOT n cap` on the slots `e.succ`. -/
@[expose] def multiHComWordTailSimOfDolevStrongBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n)
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n) :=
  hetMultiHybridSim (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
    (NQ₁ := MultiHComOfDolevStrongBitOTSubBackQ n) (NR₁ := MultiHComOfDolevStrongBitOTSubBackR n)
    (NQ₂ := MultiHComOfDolevStrongSubBackQ n) (NR₂ := MultiHComOfDolevStrongSubBackR n)
    (Fin.cases (dummyAdversary n _ _) (multiHComPairSimOfBitOT n cap))

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`multiHComWordProtocolOfDolevStrongBitOT n t cap` against `(fMultiHComWord n cap).toProtocol`, fixed
before the corruption set, the environment, and the auxiliary-input sampler. -/
@[expose] def multiHComWordSimOfDolevStrongBitOT (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n) :=
  compSim (multiHComWordSimOfDolevStrong n t cap) (multiHComWordTailSimOfDolevStrongBitOT n cap)

/-! ### Uniform strict-PPT and steadiness certificates -/

/-- For every fixed `n ≥ 1` and `t`, and `cap` computable in polynomial time from unary `κ` to unary
`cap κ`, `multiHComWordProtocolOfDolevStrongBitOT n t cap` is uniform strict PPT (with constants
exponential in `n * (t + 2)`, from `DolevStrong.dsGrowthConst`). -/
theorem multiHComWordProtocolOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComWordProtocolOfDolevStrongBitOT n t cap).IsPPT
      (multiHComPartyPort n) (multiHComOfDolevStrongBitOTCompNetPort n) := by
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
    (Fin.cases
      (multiDSWordProtocol_isPPT n t (computable_multiHComBCCap n hbin)
        (msgCap := multiHComBCMsgCap) (.const 1))
      fun e => ⟨pairCert.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

/-- `multiHComWordTailSimOfDolevStrongBitOT n cap` is `SteadyAdversaryAdmissible` against the
network of `multiHComWordProtocolOfDolevStrong n t cap`, for every fixed `n ≥ 1` and `cap`
computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem steadyAdversaryAdmissible_multiHComWordTailSimOfDolevStrongBitOT (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (multiHComOfDolevStrongRealNetPort n)
      (multiHComOfDolevStrongBitOTRealNetPort n)
      (multiHComWordTailSimOfDolevStrongBitOT n cap) := by
  have hpair : ComputableInPolyTime (multiHComPairCap n cap) encUnary encUnary := by
    realize_ppt [multiHComPairCap]
  exact .hetMultiHybridSim (multiHComPartyPort n) (multiHComBCNetPort n)
    (multiHComBCSubPartyPort n) (multiHComOfDolevStrongBitOTSubBackPort n)
    (multiHComOfDolevStrongSubBackPort n)
    (Fin.cases (steadyAdversaryAdmissible_dummy n (multiDSRoutedNetPort n)) fun e =>
      (steadyAdversaryAdmissible_hCom2BitOTSimWord hpair).embedDummySim
        hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- `multiHComWordSimOfDolevStrongBitOT n t cap` is `SteadyAdversaryAdmissible` for every fixed
`n ≥ 1` and `t`, and `cap` computable in polynomial time from unary `κ` to unary `cap κ`. An outer
protocol calling `fMultiHComWord n cap` can therefore compose its simulator with it (`#1212`,
`#5293`). -/
theorem steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (multiHComIdealNetPort n) (multiHComOfDolevStrongBitOTRealNetPort n)
      (multiHComWordSimOfDolevStrongBitOT n t cap) :=
  (steadyAdversaryAdmissible_multiHComWordTailSimOfDolevStrongBitOT n hcap).compSim
    (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `multiHComWordSimOfDolevStrongBitOT n t cap` is uniform strict PPT for every fixed `n ≥ 1` and
`t`, and `cap` computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComWordSimOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (multiHComWordSimOfDolevStrongBitOT n t cap).IsPPT
      (multiHComIdealNetPort n) (multiHComOfDolevStrongBitOTRealNetPort n) :=
  (steadyAdversaryAdmissible_multiHComWordTailSimOfDolevStrongBitOT n hcap).isPPT_compSim
    (multiHComWordSimOfDolevStrong_isPPT n t (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- Composing `multiHComWordSimOfDolevStrongBitOT n t cap` with any `SteadyAdversaryAdmissible`
real-world adversary (`#5293`) yields a uniform strict-PPT ideal-world adversary against
`fMultiHComWord n cap`. -/
theorem isPPT_compSim_multiHComWordSimOfDolevStrongBitOT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (multiHComOfDolevStrongBitOTRealNetPort n) control A) :
    (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A).IsPPT
      (multiHComIdealNetPort n) control :=
  hA.isPPT_compSim (multiHComWordSimOfDolevStrongBitOT_isPPT n t hcap)

/-! ### Threshold source profiles -/

/-- Library construction (intermediate step of `#1212`): threshold-`t` real-world computational UC
profile for `multiHComWordProtocolOfDolevStrongBitOT n t cap`. Adversaries are restricted to
`SteadyAdversaryAdmissible` (`#5293`) and static corruption sets to `C.card ≤ t ∨ C = Finset.univ`;
strict-PPT environments are not restricted further. -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R where
  network := multiHComOfDolevStrongBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComOfDolevStrongBitOTRealNetPort n) control A
  tester _ C _ := C.card ≤ t ∨ C = Finset.univ

/-- `Computational.RuntimeBudget`-indexed form of `multiHComOfDolevStrongBitOTThresholdSource` with
reply-cap floor `0`. -/
@[expose] noncomputable def multiHComOfDolevStrongBitOTThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfDolevStrongBitOTThresholdSource n t control) (fun _ => 0)

/-- The dummy adversary is eligible for `multiHComOfDolevStrongBitOTThresholdSource` over
`multiHComOfDolevStrongBitOTRealNetPort n`. -/
theorem multiHComOfDolevStrongBitOTThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (multiHComOfDolevStrongBitOTThresholdSource n t
      (multiHComOfDolevStrongBitOTRealNetPort n)).Eligible
      (multiHComOfDolevStrongBitOTRealNetPort n)
      (dummyAdversary n (MultiHComOfDolevStrongBitOTRealQ n)
        (MultiHComOfDolevStrongBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComOfDolevStrongBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComOfDolevStrongBitOTRealNetPort n)⟩

/-! ### Exact execution equality and concrete statistical simulation -/

/-- Exact execution-law equality expanding slot `0` of
`multiHComWordProtocolOfDolevStrongBitOT n t cap` into `DolevStrong.multiDSHybrid` composed with the
local ideal `DolevStrong.fMultiSyncSigWord`. Together with `hCom2BitOTWordProtocol`, which is a
composition over `fot Bool`, this shows that `DolevStrong.fMultiSyncSigWord` and `fot Bool` are the
only ideal subroutines. Holds for every `n` (including `n = 0`), `t`, `cap`, adversary, static
corruption set, environment, `κ`, and `z`. -/
theorem eval_exec_multiHComWordProtocolOfDolevStrongBitOT_eq_compose {n : ℕ} (t : ℕ)
    (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfDolevStrongBitOT n t cap) A C Z κ z).eval =
      (exec (composeHetFamily (multiHComHybridWordOfBC n cap)
        (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
          (compose (multiDSHybrid n t (multiHComBCCap n cap) multiHComBCMsgCap)
            (fMultiSyncSigWord n (t + 1) (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol)
          (multiHComPairSubsOfBitOT n cap))) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (multiHComHybridWordOfBC n cap)
    (Fin.cases
      (fun D => congrArg ProbComp.eval
        (exec_multiDSWordProtocol_eq_compose t (multiHComBCCap n cap) multiHComBCMsgCap
          (dummyAdversary n _ _) C D κ []))
      fun _ _ => rfl) A Z z

/-- At most `C.card * (n - C.card)` unordered pairs have one corrupted and one honest endpoint. -/
private theorem card_crossing_le {n : ℕ} (C : Finset (Fin n)) :
    (Finset.univ.filter fun e : Fin (pairCount n) => ¬(pair0 e ∈ C ↔ pair1 e ∈ C)).card ≤
      C.card * (n - C.card) := by
  have hprod : (C ×ˢ Cᶜ).card = C.card * (n - C.card) := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
  rw [← hprod]
  refine Finset.card_le_card_of_injOn
    (fun e => if pair0 e ∈ C then (pair0 e, pair1 e) else (pair1 e, pair0 e))
    (fun e he => ?_) fun e₁ _ e₂ _ h => ?_
  · have he' := (Finset.mem_filter.mp he).2
    by_cases h0 : pair0 e ∈ C <;> simp_all
  · have h₁ := pair0_lt_pair1 e₁
    have h₂ := pair0_lt_pair1 e₂
    refine pairAt_injective (Prod.ext (show pair0 e₁ = pair0 e₂ from ?_)
      (show pair1 e₁ = pair1 e₂ from ?_)) <;>
    · dsimp only at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- One pairwise session costs nothing when its endpoints have the same corruption status, and at
most the `hCom2BitOTWordProtocol` error otherwise. -/
private theorem advantage_pairOfBitOT_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n))
    (D : Environment n HComInput HComOutput (RoutedNetQ n HComInput HCom2BitOTCompNetQ)
      (RoutedNetR HComOutput HCom2BitOTCompNetR)) (κ : ℕ) (z : List Bool) :
    advantage (multiHComPairSubsOfBitOT n cap e) (multiHComPairSubsWord n cap e)
        (dummyAdversary n _ _) (multiHComPairSimOfBitOT n cap e) C D κ z ≤
      if ¬(pair0 e ∈ C ↔ pair1 e ∈ C) then
        ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0 := by
  rw [advantage, multiHComPairSubsOfBitOT, multiHComPairSubsWord, multiHComPairSimOfBitOT,
    exec_embedPair_dummy, exec_embedPair_sim]
  split_ifs with hsame
  · refine (Game.advantage_eq_zero_iff.mpr
      (eval_exec_hCom2BitOTWord_dummy_eq (multiHComPairCap n cap) ?_ _ κ z)).le
    simpa only [mem_pairCorrupt, pairEmb_zero, pairEmb_one] using hsame
  · exact advantage_hCom2BitOTWord_dummy_le (multiHComPairCap n cap) _ _ κ z

/-- Tail hop: replacing the ideal pairwise `fHCom2Word` sessions of
`multiHComWordProtocolOfDolevStrong n t cap` by `hCom2BitOTWordProtocol` costs an error only for the
at most `C.card * (n - C.card)` pairs with one corrupted and one honest endpoint. This holds for
every `n` (including `n = 0`), `t`, `cap`, static corruption set `C` (with no threshold condition),
unbounded environment, `κ`, and `z`. -/
theorem advantage_multiHComWordOfDolevStrongBitOT_tail_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfDolevStrongBitOT n t cap)
        (multiHComWordProtocolOfDolevStrong n t cap) (dummyAdversary n _ _)
        (multiHComWordTailSimOfDolevStrongBitOT n cap) C Z κ z ≤
      ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  refine (advantage_composeHetFamily_le_sum (multiHComHybridWordOfBC n cap) _
    (multiHComOfDolevStrongSubFamily n t cap) _ C Z κ z).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add (Game.advantage_self _).le
    (Finset.sum_le_sum fun e _ => advantage_pairOfBitOT_le cap C e _ κ z)).trans ?_
  rw [zero_add, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
    ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (card_crossing_le C))) zero_le

private theorem advantage_dummy_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
        (dummyAdversary n _ _) (multiHComWordSimOfDolevStrongBitOT n t cap) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [add_comm (multiHComErr n cap C κ)]
  exact (advantage_triangle _ (multiHComWordProtocolOfDolevStrong n t cap) _ _
    (multiHComWordTailSimOfDolevStrongBitOT n cap) _ C _ κ z).trans (add_le_add
      (advantage_multiHComWordOfDolevStrongBitOT_tail_le t cap C _ κ z)
      (advantage_multiHComWordOfDolevStrong_compSim_le t cap
        (multiHComWordTailSimOfDolevStrongBitOT n cap) hC _ κ z))

/-- Intermediate step of `#1212` (synchronous abort `MultiHComHybridWordState.setAbortAll`, local
ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`; pull-based word-port model, not ITM UC
[Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`): for every
`n` (including `n = 0`), `t`, `cap`, adversary `A`, static corruption set with
`C.card ≤ t ∨ C = Finset.univ`, environment `Z`, `κ`, and `z`,
`multiHComWordProtocolOfDolevStrongBitOT n t cap` under `A` is within `multiHComErr n cap C κ` plus
the error of the crossing pairs of `(fMultiHComWord n cap).toProtocol` under
`compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A`. No runtime or hardness premise is
needed. -/
theorem advantage_multiHComWordOfDolevStrongBitOT_compSim_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol A
        (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) C Z κ z ≤
      multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim]
  exact advantage_dummy_le t cap hC (absorbAdversary C A Z) κ z

/-- Intermediate step of `#1212` (same model boundary as
`advantage_multiHComWordOfDolevStrongBitOT_compSim_le`): exact execution equality between
`multiHComWordProtocolOfDolevStrongBitOT n t cap` with `dummyAdversary` and
`(fMultiHComWord n cap).toProtocol` with `multiHComWordSimOfDolevStrongBitOT n t cap` when no party
or every party is corrupted, for every `n`, `t`, `cap`, `Z`, `κ`, and `z`. -/
theorem eval_exec_multiHComWordOfDolevStrongBitOT_dummy_eq {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C = ∅ ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfDolevStrongBitOT n t cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiHComWord n cap).toProtocol (multiHComWordSimOfDolevStrongBitOT n t cap)
        C Z κ z).eval := by
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  refine (advantage_dummy_le t cap (hC.imp_left fun h => by simp [h]) Z κ z).trans_eq ?_
  rcases hC with rfl | rfl <;> simp

private theorem sampled_advantage_le_global {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, advantage (multiHComWordProtocolOfDolevStrongBitOT n t cap)
      (fMultiHComWord n cap).toProtocol A S C Z κ z ≤ multiHComErr n cap C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :
    Game.advantage
      (Computational.sampled (exec (multiHComWordProtocolOfDolevStrongBitOT n t cap) A C Z) draw κ)
      (Computational.sampled (exec (fMultiHComWord n cap).toProtocol S C Z) draw κ) ≤
      multiHComWordOfBitOTErr n cap κ :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => (h z).trans
    (add_le_add (multiHComErr_le_global n cap C κ) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (card_mul_sub_le_pairCount C))) zero_le))

/-! ### Concrete and asymptotic emulation steps -/

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`,
`SteadyAdversaryAdmissible` `#5293`, and the uncapped target `#10521`; not ITM UC [Canetti2020]):
concrete witness that `compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A` simulates every
eligible `A`, with the same runtime budget and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongBitOTThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfDolevStrongBitOTThresholdRuntimeSource n t control)
      (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) (fun _ b => b)
      (fun κ _ => multiHComWordOfBitOTErr n cap κ) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfDolevStrongBitOT n t hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ C Z draw h := sampled_advantage_le_global t cap C Z draw κ
    (advantage_multiHComWordOfDolevStrongBitOT_compSim_le t cap A h.1 Z κ)

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in `multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le`;
neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): concrete emulation of
`fMultiHComWord n cap` by `multiHComWordProtocolOfDolevStrongBitOT n t cap` over any control port,
with the same runtime budget and error `multiHComWordOfBitOTErr n cap κ`. -/
theorem multiHComWordOfDolevStrongBitOT_concreteEmulates_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfDolevStrongBitOTThresholdRuntimeSource n t control)
      (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      (fun _ b => b) (fun κ _ => multiHComWordOfBitOTErr n cap κ) :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le n t hcap control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and the uncapped
target `#10521`; not ITM UC [Canetti2020]): `multiHComWordSimOfDolevStrongBitOT n t cap` simulates
`dummyAdversary` with negligible error. No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComWordOfDolevStrongBitOT_dummyWitness_of_syncAbort_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfDolevStrongBitOTRealNetPort n)
      (multiHComOfDolevStrongBitOTThresholdSource n t (multiHComOfDolevStrongBitOTRealNetPort n))
      (multiHComTarget n (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n))
      (multiHComWordSimOfDolevStrongBitOT n t cap) where
  eligible := ⟨multiHComWordSimOfDolevStrongBitOT_isPPT n t hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z hZ draw _ :=
    negligible_of_le (negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded) fun κ =>
      sampled_advantage_le_global t cap C Z draw κ (advantage_dummy_le t cap hZ.2 Z κ)

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in `multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le`; not
ITM UC [Canetti2020]): `compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A` simulates every
eligible adversary `A` with negligible error. -/
theorem multiHComWordOfDolevStrongBitOT_admissibleWitness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTCompNetQ n) (MultiHComOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongBitOTThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfDolevStrongBitOTThresholdSource n t control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfDolevStrongBitOT n t cap) A) :=
  (multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_multiHComWordOfBitOTErr n hcap.polynomiallyBounded

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and `fot Bool`
(restrictions as in `multiHComWordOfDolevStrongBitOT_concreteWitness_of_syncAbort_of_card_le`;
neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fMultiHComWord n cap` by `multiHComWordProtocolOfDolevStrongBitOT n t cap`, for all constants
`n ≥ 1` and `t`, corruption sets with `C.card ≤ t ∨ C = Finset.univ`, and every `cap` computable in
polynomial time from unary `κ` to unary `cap κ`. -/
theorem multiHComWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfDolevStrongBitOTThresholdSource n t control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfDolevStrongBitOT n t cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrongBitOT_admissibleWitness_of_syncAbort_of_card_le n t hcap control
      hA⟩

end Cslib.Crypto.Protocols.UC

end
