/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrong
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordExecCutBridge
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW over Dolev–Strong

Original library hardening module (intermediate step toward `#1212` and `#10521`; not a registered
textbook endpoint). `AuthGMWMultiParty.AuthGMWWordOfDolevStrong` emulates
`(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfDolevStrong n t cap`, whose only ideal
subroutines (via `eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose`) are local
`DolevStrong.fMultiSyncSigWord` (inside slot `0`), `fMultiHComWord` (slot `1`), and pairwise
`fHComMulWord` sessions (slots `e + 2`), with no ideal broadcast functionality and no shared
broadcast transcript. Its targets `authGMWWordTarget` and `authGMWWordRuntimeTarget` impose no
`Computational.ExecCap` on the untruncated ideal execution (`#10521`). This module restates both
the concrete `Computational.RuntimeBudget`-indexed and asymptotic emulation steps into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget` (publicly re-exported from
`AuthGMWMultiParty.AuthGMWExecCut`), establishes a capacity-independent real-side
`Computational.ExecCap`, and proves that both untruncated closed executions have uniform strict-PPT
output laws without `SteadyAdversaryAdmissible` (`#1212`, `#5293`, `#10521`).

Because `AuthGMWMultiParty.AuthGMWExecCut` defines `authGMWExecCutTarget` without a separate
`Computational.RuntimeBudget`-indexed alias, the concrete theorems target
`Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control (authGMWExecCutTarget n cap
control) (fun _ => 0)` directly, avoiding duplicate target aliases and edits to existing library
files (matching `AuthGMWMultiParty.MaliciousGMWWordExecCut`). Protocol, simulators, and statistical
error `authGMWWordErr` are unchanged: only the admitted environments and the obligations on the
ideal side differ.

## Where the caps and output laws come from

* **Ideal `ProtocolCap` and `ExecCap`.** Every routed reply of `fAuthGMWWord n cap` encodes in at
  most `authGMWDummyReplyBound n` bits, so `protocolCap_fAuthGMWWord`,
  `tests_authGMWExecCutTarget_iff`, `execCap_fAuthGMWWord_of_cost`, and
  `execCap_fAuthGMWWord_compSim_of_cost` (all re-exported from `AuthGMWMultiParty.AuthGMWExecCut`)
  apply directly without adding wrapper theorems.
* **Environment restriction.** A strict-PPT certificate bounds a reply only relative to the incoming
  request and stored state, so an environment feeding replies back as requests can double their
  length each round. `authGMWOfDolevStrongExecCutThresholdSource` therefore uses
  `Computational.Profile.andTester` to require a polynomial-time computable unary-encoded bound on
  the environment's total `WordInterface.requestCost` over
  `WordInterface.exec (authGMWPartyPort n) control` (definitionally equal to `HasPolyRequestCost`,
  written out inline so `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import,
  matching `AuthGMWExecCut`, `AuthGMWWordOfBCExecCut`, and `AuthGMWWordOfHCom2ExecCut`). The added
  predicate depends on the environment alone.
* **Real `ExecCap` (arbitrary `cap`).** `execCap_authGMWWordProtocolOfDolevStrong_of_cost` holds for
  every `cap : ℕ → ℕ` (with no `ComputableInPolyTime` or `PolynomiallyBounded` premise), every
  threshold `t`, every static corruption set `C`, and every strict-PPT `AdversaryRequestCostBounded`
  adversary `A` (without `SteadyAdversaryAdmissible` or `Environment.IsPPT`). It transports the
  environment's request-cost bound `B` through `A` via `hasPolyRequestCost_absorbAdversary`. Along
  any run of total request cost at most `B₀`, the capacity-independent state-growth bounds
  `length_authGMWBCPartyStep_le` and `length_authGMWBCNetHandle_le` keep the encoded outer state
  `encAuthGMWBCWordState` within a polynomial `S` of `B₀` (with `B₀ ≤ S`). Every queried wire index
  and every operand of a `List.lookup` entry in `AuthGMWWordState.WireState.wireCmd` (via
  `length_le_encList_of_lookup_some` and `length_encAuthGMWWireOp_gate_le`) is therefore below
  `2 ^ S`, so `authGMWBCNetHandle` agrees identically with capacity `min (cap κ) (2 ^ S)` and
  `isCostBounded_authGMWBCNetHandle` bounds its subroutine request cost by a polynomial in `κ` and
  `S`. Slot `0` is tracked with the capacity-independent linear potential
  `DolevStrong.multiDSWordStep_exists_pot_le`, slot `1` (`fMultiHComWord`) with
  `length_reply_multiHComPartyPort_le` and `length_reply_multiHComBackPort_le`, and each pairwise
  slot `e + 2` (opaque `fHComMulWord`) with a minimal-budget continuation-passing potential lifted
  from `repliesFitOn_of_fHComMulWord_empty`, combined across outer activations via
  `Machine.runFrom_cost_bounds` and `routeCorrupt_step_bounds`.
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMWWordOfDolevStrong_of_cost` calls
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost` delegates
  to `isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost` (re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`), which absorbs `A` into `Z` along `exec_compSim` so
  `compSim (authGMWWordSimOfDolevStrong n t cap) A` itself need not be strict PPT. Neither theorem
  requires `SteadyAdversaryAdmissible`, `PolynomiallyBounded cap`, or
  `C.card ≤ t ∨ C = Finset.univ`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, monolithic-state, uniform strict-PPT word-port UC model, with zero
computational hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020]
is claimed. The `_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers
and the corruption-threshold restriction; `#1212`, `#5293`, and `#10521` remain open.

* **No broadcast stand-in; synchronous barriers remain (`#1212`).** Neither
  `AuthGMWWordState.HybridState.pub` nor `fMultiBCWord` remains, but `AuthGMWNetQ.finalizeWire`
  still checks all honest parties in one activation (branching directly on `i ∈ C` and implicitly
  relaying the input owner's `mpGMWPairLinIn` check) and sets every honest party's `ready` flag via
  `AuthGMWWordState.HybridState.setReadyAll`, and `AuthGMWNetQ.abort` remains a
  `Finset.Nonempty`-gated synchronous abort via `AuthGMWWordState.HybridState.setAbortAll` (a no-op
  when `C = ∅`), not derived from Dolev–Strong broadcast.
* **Remaining ideal hybrids (`#1212`).** Slot `0` runs `DolevStrong.multiDSWordProtocol`
  (execution-equal to `DolevStrong.multiDSHybrid` over local ideal
  `DolevStrong.fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap`), slot `1` remains
  local ideal `fMultiHComWord n (authGMWMultiCap n cap)`, and slots `e + 2` remain local ideal
  pairwise-embedded `fHComMulWord (authGMWPairCap cap)` sessions. Realizing them from cryptographic
  signatures, PKI, bit OT, or point-to-point channels is outside this module.
* **Corruption threshold and fixed `(n, t)`.** `n ≥ 1` (`[NeZero n]`) and `t` are fixed constants,
  not functions of `κ` (at `n = 0`, the party port and `AuthGMWOfDolevStrongSubBackQ 0 0` are empty,
  so no total `WordPort` exists; at `n = 1`, `pairCount 1 = 0`, every `C : Finset (Fin 1)` satisfies
  `C.card ≤ t ∨ C = Finset.univ`, and `authGMWWordErr 1 cap κ = 0`). Closeness requires
  `C.card ≤ t ∨ C = Finset.univ` (at `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers all
  `C`). The real-side execution cap and both closed output laws hold for every `t` and every `C`.
  Because `DolevStrong.dsHybrid` omits the two-value relay cap and per-round deduplication of
  [DolevStrong1983], §4, Theorem 3, the implicit constants from `DolevStrong.dsGrowthConst` are
  exponential in `n * (t + 2)`, and Theorem 3's `O(n²)` communication bound is not claimed.
* **Adversaries (`#5293`).** `authGMWOfDolevStrongExecCutThresholdSource` inherits
  `SteadyAdversaryAdmissible` from `authGMWOfDolevStrongThresholdSource` (so
  `authGMWOfDolevStrongThresholdSource_eligible_dummy` applies definitionally). The dummy witness
  requires no `SteadyAdversaryAdmissible` premise; the real-side `Computational.ExecCap` and both
  closed output laws require only `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Environments and `RuntimeBudget` scope (`#10521`).** The unary `WordInterface.requestCost` bound
  holds on every sequence of oracle replies, not only reachable ones, excluding reply-feedback
  strict-PPT environments admitted by `authGMWOfDolevStrongThresholdSource`.
  `Computational.ConcreteProfile.ofRuntime` uses reply-cap floor `0` and bounds only `(Z, draw)` at
  `κ`, not the adversary or simulator.
* **Capacity, auxiliary input, and computability.**
  `execCap_authGMWWordProtocolOfDolevStrong_of_cost` holds for arbitrary `cap : ℕ → ℕ`. The concrete
  witness/emulation theorems and both closed output laws require
  `ComputableInPolyTime cap encUnary encNat` (admitting e.g. `cap κ = 2 ^ κ`, without
  `PolynomiallyBounded cap`). Only the three asymptotic witness and emulation theorems also require
  `PolynomiallyBounded cap` (via `negligible_authGMWWordErr`), and `Computational.Close` quantifies
  over uniform strict-PPT samplers rather than non-uniform advice. Both source profiles are
  `noncomputable` (inheriting from `authGMWOfDolevStrongThresholdSource`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `authGMWOfDolevStrongExecCutThresholdSource`: `authGMWOfDolevStrongThresholdSource` restricted to
  environments with a polynomial-time computable unary `WordInterface.requestCost` bound (paired
  with `authGMWExecCutTarget` from `AuthGMWMultiParty.AuthGMWExecCut`).
* `authGMWOfDolevStrongExecCutThresholdRuntimeSource`: `Computational.RuntimeBudget`-indexed form of
  `authGMWOfDolevStrongExecCutThresholdSource` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `execCap_authGMWWordProtocolOfDolevStrong_of_cost`: steadiness-free real-side
  `Computational.ExecCap` for arbitrary `cap : ℕ → ℕ` (the ideal side reuses
  `execCap_fAuthGMWWord_of_cost` and `execCap_fAuthGMWWord_compSim_of_cost` from
  `AuthGMWMultiParty.AuthGMWExecCut`).
* `authGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le`: concrete
  `Computational.RuntimeBudget`-indexed witness and emulation into
  `Computational.ConcreteProfile.ofRuntime` of `authGMWExecCutTarget`, with error
  `authGMWWordErr n cap κ`.
* `authGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le`: asymptotic
  witnesses and `Computational.EmulatesOn` into `authGMWExecCutTarget`.
* `isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost`,
  `isPPT_real_exec_authGMWWordOfDolevStrong_of_cost`: steadiness-free uniform closed strict-PPT
  output laws of the untruncated ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's static-corruption
  pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 (pp. 708–728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead authenticates shares via
  committed homomorphic correlations).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ProbOracleComp (lowerWith_map mem_support_of_mem support_lowerWith_subset runWith)
open OracleComp (supportWith_mono supportWith_interpret mem_supportWith_map_iff)
open WordInterface (eq_of_mem_lowerWith_pure)
open Nat (le_add_left le_add_right le_of_succ_le succ_le_succ succ_pos le_mul_of_pos_left
  le_mul_of_pos_right le_of_mul_le_mul_right)

/-! ### Execution-capped threshold source profiles -/

/-- Library definition (no cited definition): `authGMWOfDolevStrongThresholdSource n t control`
restricted to environments whose total `WordInterface.requestCost` on
`WordInterface.exec (authGMWPartyPort n) control` is at most a polynomial-time computable
unary-encoded function of `(1^κ, z)`, whatever replies they receive (`#10521`, `#5293`). The added
condition mentions neither the adversary, simulator, protocol, capacity schedule, nor corruption
set; `authGMWOfDolevStrongThresholdSource_eligible_dummy` gives `dummyAdversary` eligibility
definitionally. -/
@[expose] noncomputable def authGMWOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R :=
  (authGMWOfDolevStrongThresholdSource n t control).andTester fun _ _ Z =>
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of
`authGMWOfDolevStrongExecCutThresholdSource` with reply-cap floor `0` (`#10521`). -/
@[expose] noncomputable def authGMWOfDolevStrongExecCutThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWOfDolevStrongExecCutThresholdSource n t control) (fun _ => 0)

/-! ### Capacity-independent real-side execution cap -/

section RealExecCap

open AuthGMWWordState

private theorem lt_min_iff_of_len {w c S : ℕ} (h : (encNat w).length ≤ S) :
    w < min c (2 ^ S) ↔ w < c := by
  rw [encNat_apply, Nat.size_eq_bits_len] at h
  have := Nat.size_le.mp h
  omega

private theorem len_encNat_mul_two_pow {x a S : ℕ} (hx : x ≤ a * 2 ^ S) :
    (encNat x).length ≤ a + S := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, pow_add]
  exact hx.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos S))

private def netQWire {n : ℕ} : AuthGMWNetQ n → ℕ
  | .initZero _ | .abort => 0
  | .startWire _ w _ | .finishInputShare _ w | .finishAndShare _ w
  | .sacStart _ w _ | .sacFinishProd _ w _ | .sacCommitCoin _ w _ | .sacOpenCoin _ w _
  | .sacOpenD _ w _ | .sacOpenV _ w _ | .sacVerify _ w _
  | .finalizeWire w _ | .startOpen _ w _ | .sendOpen _ w _ | .finalizeOpen w _ => w
  | .syncCommitMask sk | .syncChallenge sk _ | .syncRespond sk _ | .syncVerify sk => sk.wire

private theorem bcKey_valid_min {n κ c S : ℕ} {key : AuthGMWBCKey n}
    (hk : (encAuthGMWBCKey n key).length ≤ S) :
    key.valid κ (min c (2 ^ S)) = key.valid κ c := by
  have hw : (encNat key.wire).length ≤ (encAuthGMWBCKey n key).length := by
    change _ ≤ (encAuthGMWBCKeyPayload n (authGMWBCKeyEquiv n key)).length
    cases key <;> enc_len [AuthGMWBCKey.wire, authGMWBCKeyEquiv, Equiv.coe_fn_mk,
      encAuthGMWOpenReady, encAuthGMWSyncKey_apply, encAuthGMWSyncKeyFields]
  have hd := lt_min_iff_of_len (c := c) (hw.trans hk)
  cases key <;>
    dsimp only [AuthGMWBCKey.valid, AuthGMWSyncKey.valid, AuthGMWBCKey.wire] at hd ⊢ <;>
    simp only [hd]

private theorem wireCmdAt_eq_min {n c S : ℕ} {st : AuthGMWBCWordState n}
    (hst : (encAuthGMWBCWordState n st).length ≤ S) (i : Fin n) (w : ℕ) :
    (st.party i).wireCmdAt (min c (2 ^ S)) w = (st.party i).wireCmdAt c w := by
  dsimp only [PartyState.wireCmdAt]
  cases hlk : (st.party i).wire.wireCmd.lookup w with
  | none => rfl
  | some op =>
    have h1 := length_le_encList_of_lookup_some encNat (encAuthGMWWireOp n) hlk
    have h2 := length_encWire (st.party i).wire
    have h3 := length_encParty (st.party i)
    have h4 : 2 * (encPartyState n (st.party i)).length + 1 ≤
        (encFinFn n (encPartyState n) st.party).length := by
      rw [length_encFinFn]
      exact Finset.single_le_sum (f := fun j => 2 * (encPartyState n (st.party j)).length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h5 : (encFinFn n (encPartyState n) st.party).length ≤
        (encAuthGMWBCWordState n st).length := by
      enc_len [encAuthGMWBCWordState_apply, encAuthGMWBCWordStateFields]
    have hop : (encAuthGMWWireOp n op).length ≤ S := by omega
    have heq : op.inBounds (min c (2 ^ S)) = op.inBounds c := by
      rcases op with _ | (_ | w₁ | ⟨w₁, w₂⟩ | ⟨w₁, w₂⟩)
      · rfl
      · rfl
      · have h := (length_encAuthGMWWireOp_gate_le n w₁ 0).1.trans hop
        simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, lt_min_iff_of_len h]
      · have h := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.1.trans hop
        simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds,
          lt_min_iff_of_len (by omega : (encNat w₁).length ≤ S),
          lt_min_iff_of_len (by omega : (encNat w₂).length ≤ S)]
      · have h := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.2.trans hop
        simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds,
          lt_min_iff_of_len (by omega : (encNat w₁).length ≤ S),
          lt_min_iff_of_len (by omega : (encNat w₂).length ≤ S)]
    simp only [heq]

private theorem netHandleWord_eq_min {n κ c S : ℕ} (C : Finset (Fin n)) {q : AuthGMWNetQ n}
    {st : AuthGMWBCWordState n} (i? : Option (Fin n)) (hq : (encAuthGMWNetQ n q).length ≤ S)
    (hst : (encAuthGMWBCWordState n st).length ≤ S) :
    netHandleWord κ (min c (2 ^ S)) C q (st.localState i?) =
      netHandleWord κ c C q (st.localState i?) := by
  have hwc := wireCmdAt_eq_min (c := c) hst
  have hsr (i w k) : syncSlotReady (min c (2 ^ S)) (st.party i) w k =
      syncSlotReady c (st.party i) w k := by cases k <;> simp only [syncSlotReady, hwc]
  have hw : (encNat (netQWire q)).length ≤ (encAuthGMWNetQ n q).length := by
    change _ ≤ (encAuthGMWNetQPayload n (authGMWNetQEquiv n q)).length
    cases q <;> first
      | exact Nat.zero_le _
      | enc_len [netQWire, authGMWNetQEquiv, Equiv.coe_fn_mk, encAuthGMWSyncKey_apply,
          encAuthGMWSyncKeyFields]
  have hd := lt_min_iff_of_len (c := c) (hw.trans hq)
  cases q <;>
    dsimp only [netQWire, netHandleWord, netInitZero, netStartWire, netFinishInput, netFinishAnd,
      netSacStart, netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV,
      netSacVerify, netSyncCommitMask, netSyncChallenge, netSyncRespond, netSyncVerify,
      netFinalizeWire, partyCanFinalize, netStartOpen, netSendOpen, netFinalizeOpen,
      AuthGMWSyncKey.valid, AuthGMWBCWordState.localState] at hd ⊢ <;>
    simp only [hwc, hsr, hd]
  all_goals congr

open AuthGMWBCWordState (recordAt) in
open PubState (record) in
private theorem bcNetHandle_eq_min {n κ c S : ℕ} (C : Finset (Fin n)) {nq : AuthGMWBCNetQ n}
    {st : AuthGMWBCWordState n} (hnq : (encAuthGMWBCNetQ n nq).length ≤ S)
    (hst : (encAuthGMWBCWordState n st).length ≤ S) :
    authGMWBCNetHandle κ (min c (2 ^ S)) C nq st = authGMWBCNetHandle κ c C nq st := by
  rcases nq with q | ⟨i, key⟩
  · have hq : (encAuthGMWNetQ n q).length ≤ S := le_of_succ_le hnq
    cases hbk : q.bcKey with
    | none => simp only [authGMWBCNetHandle, hbk, netHandleWord_eq_min (c := c) C q.actor? hq hst]
    | some key => simp only [authGMWBCNetHandle, hbk, netHandleWord_eq_min (c := c) C _ hq hst,
        recordAt, record, bcKey_valid_min (c := c) ((length_authGMWNetQ_bcKey_le hbk).trans hq)]
  · simp only [authGMWBCNetHandle, recordAt, record, bcKey_valid_min (c := c) (key := key) ((show
      _ ≤ (encAuthGMWBCNetQPayload n (.inr (i, key))).length by enc_len).trans hnq)]

private def bcCostPoly (n κ S : ℕ) : ℕ :=
  authGMWHybridBudget n *
      ((2 * n + 16) * (mpGMWMultiStride n κ + mpGMWPairStride κ + 2 * S + 2) + 8 * n + 32) +
    (4 * (3 * n * (mpGMWPairStride κ + 1) + S) + 4 * n + 18)

private theorem bcNetCostBound_le_poly {n κ c S : ℕ} (hc : c ≤ 2 ^ S) :
    authGMWBCNetCostBound n κ c ≤ bcCostPoly n κ S := by
  have hp : 1 + mpGMWPairStride κ * c ≤ (mpGMWPairStride κ + 1) * 2 ^ S :=
    (Nat.add_le_add (Nat.one_le_two_pow (n := S)) (Nat.mul_le_mul_left _ hc)).trans_eq (by ring)
  have hm := len_encNat_mul_two_pow (Nat.mul_le_mul_left (mpGMWMultiStride n κ) hc)
  have hb := len_encNat_mul_two_pow (a := 3 * n * (mpGMWPairStride κ + 1)) (S := S)
    ((Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right n hp)).trans_eq (by ring))
  dsimp only [authGMWBCNetCostBound, netCostBound, singleQueryCostBound, slotLenBound,
    authGMWBCCallCostBound, authGMWBCCap, authGMWPairCap, bcCostPoly]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith [len_encNat_mul_two_pow hp])) (by omega)

private abbrev iHM := WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort

private abbrev HComMulQ := (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulBackdoor

private abbrev HComMulSpec :=
  protocolSpec 2 HComMulInput HComMulOutput
    (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR)

private def HComMulReach (cap' : ℕ → ℕ) (κ : ℕ) (C₂ : Finset (Fin 2)) (M : ℕ)
    (s : (corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).State) : Prop :=
  ∀ (k : ℕ) (prog : ProbOracleComp HComMulSpec Unit),
    OracleComp.IsCostBounded iHM.requestCost prog k →
    RepliesFitOn (corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)) WordInterface.empty
      iHM 0 (64 * (k + M) + 258)
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) prog s PUnit.unit

open Classical in
private noncomputable def hmPot (cap' : ℕ → ℕ) (κ Top : ℕ) (C₂ : Finset (Fin 2))
    (s : (corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).State) : ℕ :=
  if h : ∃ M, HComMulReach cap' κ C₂ M s then Nat.find h else Top

private theorem hmPot_le {cap' : ℕ → ℕ} {κ Top M : ℕ} {C₂ : Finset (Fin 2)}
    {s : (corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).State}
    (h : HComMulReach cap' κ C₂ M s) : hmPot cap' κ Top C₂ s ≤ M := by
  classical
  have hex : ∃ k, HComMulReach cap' κ C₂ k s := ⟨M, h⟩
  simp only [hmPot, dite_eq_left hex]
  exact Nat.find_min' hex h

private theorem hmPot_step {cap' : ℕ → ℕ} {κ lim Top L : ℕ} {C₂ : Finset (Fin 2)}
    {s s' : (corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).State}
    (hlt : hmPot cap' κ Top C₂ s < Top) (q : HComMulQ) {r : HComMulSpec q}
    (hl : (iHM.request q).length ≤ L + 3)
    (hy : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).handle q).run s))) :
    (iHM.reply q r).length ≤ 64 * hmPot cap' κ Top C₂ s + 514 * (L + 1) ∧
      64 * hmPot cap' κ Top C₂ s' ≤ 64 * hmPot cap' κ Top C₂ s + 514 * (L + 1) := by
  classical
  have hex : ∃ M, HComMulReach cap' κ C₂ M s := by
    by_contra h
    simp only [hmPot, dite_eq_right h, lt_self_iff_false] at hlt
  have hs : HComMulReach cap' κ C₂ (hmPot cap' κ Top C₂ s) s := by
    simpa only [hmPot, dite_eq_left hex] using Nat.find_spec hex
  have hmem : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (((corruptRouter C₂ ((fHComMulWord cap').toProtocol κ C₂)).handle q).run s))
      PUnit.unit).support := by
    rw [runWith_lowerWith_empty, PMF.mem_support_map_iff]
    exact ⟨(r, s'), mem_closeEval_of_mem_lowerWith_empty hy, rfl⟩
  have hinv (k : ℕ) (prog : ProbOracleComp HComMulSpec Unit)
      (hp : OracleComp.IsCostBounded iHM.requestCost prog k) :=
    hs _ (PFunctor.FreeM.liftBind (Sum.inr q) fun _ => prog)
      (OracleComp.IsCostBounded.liftBind (Sum.inr q) (fun _ => prog) k fun _ => hp)
  have hcost : iHM.requestCost (.inr q) = (iHM.request q).length + 1 := rfl
  set M := hmPot cap' κ Top C₂ s
  refine ⟨?_, ?_⟩
  · cases hinv 0 (pure ()) (.pure () 0) with
    | query fits _ => exact (fits _ hmem).trans (by omega)
  · have hs' : HComMulReach cap' κ C₂ (M + ((iHM.request q).length + 1)) s' := by
      intro k prog hp
      cases hinv k prog hp with
      | query _ next => exact (next _ hmem).mono_cap (by omega)
    have hp := hmPot_le (Top := Top) hs'
    omega

private theorem mem_lowerWith_stateMap {σ α β : Type} {lim : ℕ} (f : α → β)
    {m : StateT σ (ProbOracleComp OracleSpec.empty) α} {s s' : σ} {r : α}
    (h : (r, s') ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty lim (m.run s))) :
    (f r, s') ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty lim ((f <$> m).run s)) := by
  rw [StateT.run_map, lowerWith_map]
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨(r, s'), h, rfl⟩

private theorem embedPair_hcomMul_step {n : ℕ} [NeZero n] {cap' : ℕ → ℕ} {κ lim Top : ℕ}
    {C : Finset (Fin n)} (e : Fin (pairCount n))
    (sq : (Fin n × HComMulInput) ⊕ RoutedNetQ n HComMulInput HComMulBackdoor)
    {s s' : (corruptRouter (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C)
      ((fHComMulWord cap').toProtocol κ
        (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C))).State}
    {r : protocolSpec n HComMulInput HComMulOutput
      (RoutedNetQ n HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR) sq}
    (hlt : hmPot cap' κ Top (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C) s < Top)
    (hz : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C ((fHComMulWord cap').toProtocol.embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e) κ C)).handle sq).run s))) :
    let C₂ := pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C
    let iN := WordInterface.protocol (authGMWPairPartyPort n)
      (WordPort.sum (authGMWPairPartyPort n) hcomMulBackPort)
    (iN.reply sq r).length ≤ 64 * hmPot cap' κ Top C₂ s + 514 * ((iN.request sq).length + 1) ∧
      64 * hmPot cap' κ Top C₂ s' ≤
        64 * hmPot cap' κ Top C₂ s + 514 * ((iN.request sq).length + 1) := by
  let C₂ := pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C
  let P₂ := (fHComMulWord cap').toProtocol κ C₂
  refine routeCorrupt_step_bounds
    ((fHComMulWord cap').toProtocol.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e) κ C)
    C WordInterface.empty lim (authGMWPairPartyPort n) hcomMulBackPort
    (fun st => 64 * hmPot cap' κ Top C₂ st) (fun L => 514 * (L + 1))
    (fun _ => by omega) (Nat.zero_le _) hz (fun i x hq r₀ s₀ h0 => ?_)
    (fun bq _ r₀ s₀ h0 => ?_)
  · dsimp only [Protocol.embedPair] at h0
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | none =>
      simp only [hpi] at h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    | some role =>
      simp only [hpi] at h0
      have hql : (hcomMulPartyPort.query (role, x)).length ≤
          ((authGMWPairPartyPort n).query (i, x)).length + 2 := by
        have : (encFinEnum (Fin 2) role).length ≤ 1 := by fin_cases role <;> decide
        change (encProd (encFinEnum (Fin 2)) encHComMulInput (role, x)).length ≤
          (encProd (encFinEnum (Fin n)) encHComMulInput (i, x)).length + 2
        enc_len
      have hmem : role ∈ C₂ ↔ i ∈ C := by
        simp only [C₂, mem_pairCorrupt, pairEmb_of_pairIndex_eq_some hpi]
      rcases hq with ⟨_, hi⟩ | ⟨_, hi⟩
      · exact hmPot_step hlt (.inl (role, x)) (Nat.le_succ_of_le hql) (by
          rw [corruptRouter_handle_inl_of_notMem C₂ P₂ (mt hmem.mp hi)]
          exact h0)
      · have h := hmPot_step hlt (.inr (.inl (role, x))) (r := .inl r₀) (s' := s₀)
          (Nat.succ_le_succ hql) (by
            rw [corruptRouter_handle_inr_inl_of_mem C₂ P₂ (hmem.mpr hi)]
            exact mem_lowerWith_stateMap (m := P₂.handle (.inl (role, x))) Sum.inl h0)
        exact ⟨Nat.le_of_succ_le h.1, h.2⟩
  · have h := hmPot_step hlt (.inr (.inr bq)) (r := .inr r₀) (s' := s₀)
      (Nat.succ_le_succ (Nat.le_add_right _ 2)) (by
        rw [corruptRouter_handle_inr_inr C₂ P₂ bq]
        exact mem_lowerWith_stateMap (m := P₂.handle (.inr bq)) Sum.inr h0)
    exact ⟨Nat.le_of_succ_le h.1, h.2⟩

private abbrev DSStepPot (n t G : ℕ) [NeZero n]
    (pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ) : Prop :=
  ∀ (cap msgCap : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ DolevStrong.MultiDSFullNetQ n)
    (tbl : DolevStrong.MultiDSWordState n),
    let iE := WordInterface.protocol (multiBCPartyPort n) (DolevStrong.multiDSFullNetPort n)
    (iE.reply q (DolevStrong.multiDSWordStep t cap msgCap C q tbl).1).length ≤
        pot C tbl + G * ((iE.request q).length + 1) ∧
      pot C (DolevStrong.multiDSWordStep t cap msgCap C q tbl).2 ≤
        pot C tbl + G * ((iE.request q).length + 1)

private abbrev ofDSRouter (n t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  SSP.parFinDep fun j => corruptRouter C (authGMWOfDolevStrongSubFamily n t cap j κ C)

private noncomputable def subPot {n t : ℕ}
    (pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ)
    (cap : ℕ → ℕ) (κ Top : ℕ) (C : Finset (Fin n))
    (s : (ofDSRouter n t cap κ C).State) : ℕ :=
  pot C (s 0) + Finset.univ.sup fun e : Fin (pairCount n) =>
    64 * hmPot (authGMWPairCap cap) κ Top
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C) (s e.succ.succ)

private abbrev dsSub (n t : ℕ) (cap : ℕ → ℕ) := authGMWOfDolevStrongSubFamily n t cap

private abbrev dsHyb (n : ℕ) (cap : ℕ → ℕ) := authGMWHybridWordOfBC n cap

private abbrev dsPkg (n : ℕ) :=
  hetReplyPkg (pairCount n + 2) (AuthGMWBCSubOut n) (AuthGMWOfDolevStrongSubBackR n)

private abbrev dsProto (n t : ℕ) (cap : ℕ → ℕ) := authGMWWordProtocolOfDolevStrong n t cap

private noncomputable abbrev dsCompNet (n : ℕ) [NeZero n] := authGMWOfDolevStrongCompNetPort n

private noncomputable abbrev dsSubNet (n : ℕ) [NeZero n] (j : Fin (pairCount n + 2)) :=
  authGMWOfDolevStrongSubNetPort n j

private noncomputable abbrev dsSubI (n : ℕ) [NeZero n] :=
  SSP.depSessionInterface fun j => WordInterface.exec (authGMWBCSubPartyPort n j) (dsSubNet n j)

private theorem subStep {n t G κ lim T K : ℕ} [NeZero n]
    {pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ}
    (hG : 1 ≤ G) (hpot : DSStepPot n t G pot) {cap : ℕ → ℕ} {C : Finset (Fin n)}
    (j : Fin (pairCount n + 2))
    (sq : (Fin n × AuthGMWBCSubIn n j) ⊕
      RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j))
    {s : (ofDSRouter n t cap κ C).State}
    {r : protocolSpec n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j))
      (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongSubBackR n j)) sq}
    {sj' : (corruptRouter C (dsSub n t cap j κ C)).State}
    (hst : subPot pot cap κ (T + 1) C s ≤ T)
    (hq : ((WordInterface.exec (authGMWBCSubPartyPort n j) (dsSubNet n j)).request sq).length + 1 ≤
      K)
    (hz : (r, sj') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C (dsSub n t cap j κ C)).handle sq).run (s j)))) :
    ((WordInterface.exec (authGMWBCSubPartyPort n j) (dsSubNet n j)).reply sq r).length ≤
        subPot pot cap κ (T + 1) C s + (G + 514) * K ∧
      subPot pot cap κ (T + 1) C (Function.update s j sj') ≤
        subPot pot cap κ (T + 1) C s + (G + 514) * K := by
  cases j using Fin.cases with
  | zero =>
    have h := routeCorrupt_step_bounds
      (DolevStrong.multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap κ C) C
      WordInterface.empty lim (multiBCPartyPort n) (DolevStrong.multiDSFullNetPort n) (pot C)
      (fun L => G * (L + 1)) (fun _ => by nlinarith) (Nat.zero_le _) hz
      (fun i x _ _ _ h0 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_lowerWith_pure h0)
        exact hpot _ _ C (.inl (i, x)) (s 0))
      (fun nq _ _ _ h0 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_lowerWith_pure h0)
        exact hpot _ _ C (.inr nq) (s 0))
    have hm := Nat.mul_le_mul (Nat.le_add_right G 514) hq
    simp only [subPot, Function.update, Fin.succ_ne_zero, ↓reduceDIte]
    exact ⟨h.1.trans (Nat.add_le_add (Nat.le_add_right _ _) hm),
      (Nat.add_le_add_right (h.2.trans (Nat.add_le_add_left hm _)) _).trans_eq
        (Nat.add_right_comm _ _ _)⟩
  | succ j' =>
    cases j' using Fin.cases with
    | zero =>
      let s1 : MultiHComWordState := s (0 : Fin (pairCount n + 1)).succ
      have h := routeCorrupt_step_bounds
        ((fMultiHComWord n (authGMWMultiCap n cap)).toProtocol κ C) C WordInterface.empty lim
        (multiHComPartyPort n) (multiHComBackPort n) (fun _ => 0) (fun L => 4 * (L + 1))
        (fun _ => by omega) (Nat.zero_le _) hz
        (fun i x _ _ _ h0 => ⟨?_, Nat.zero_le _⟩) (fun bq _ _ _ h0 => ⟨?_, Nat.zero_le _⟩)
      · simp only [subPot, Function.update, Fin.succ_inj, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm, ↓reduceDIte]
        exact ⟨h.1.trans (Nat.add_le_add (Nat.zero_le _)
          (Nat.mul_le_mul (show 4 ≤ G + 514 by omega) hq)), Nat.le_add_right _ _⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        exact (congrArg (fun o => ((multiHComPartyPort n).reply o).length)
          (congrArg Prod.fst (s1.stepInput_toMultiHComState i x))).le.trans
          ((length_reply_multiHComPartyPort_le i x _).trans (by omega))
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        exact (congrArg (fun o => ((multiHComBackPort n).reply o).length)
          (congrArg Prod.fst (s1.stepBackdoor_toMultiHComState bq))).le.trans
          ((length_reply_multiHComBackPort_le bq _).trans (by omega))
    | succ e =>
      let f (e' : Fin (pairCount n)) := 64 * hmPot (authGMWPairCap cap) κ (T + 1)
        (pairCorrupt (pair0 e') (pair1 e') (pair0_ne_pair1 e') C) (s e'.succ.succ)
      have hfe : f e ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ e)
      have hlt' := Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans
        (hfe.trans ((Nat.le_add_left _ _).trans hst)))
      obtain ⟨hr, hs'⟩ := embedPair_hcomMul_step e sq hlt' hz
      have hm := Nat.mul_le_mul (Nat.le_add_left 514 G) hq
      refine ⟨hr.trans (Nat.add_le_add (hfe.trans (Nat.le_add_left _ _)) hm), ?_⟩
      simp only [subPot, Function.update, (Fin.succ_ne_zero _).symm, ↓reduceDIte, Nat.add_assoc]
      refine Nat.add_le_add_left (Finset.sup_le fun e' _ => ?_) _
      by_cases he : e' = e
      · subst he
        simp only [↓reduceDIte]
        exact hs'.trans (Nat.add_le_add hfe hm)
      · simp only [Fin.succ_inj, he, ↓reduceDIte]
        exact (Finset.le_sup (f := f) (Finset.mem_univ e')).trans (Nat.le_add_right _ _)

private def dsGrow (n B₀ : ℕ) : ℕ := authGMWBCGrowthSlope n * B₀ + authGMWBCGrowthConst n

private def dsSCap (n B₀ : ℕ) : ℕ :=
  (encAuthGMWBCWordState n {}).length + dsGrow n B₀ * B₀ + B₀ * B₀ + B₀

private def dsK (n κ B₀ : ℕ) : ℕ := bcCostPoly n κ (dsSCap n B₀) + (B₀ + 1)

private def dsM (n G κ B₀ : ℕ) : ℕ :=
  (G + 514) * dsK n κ B₀ * dsK n κ B₀ + (G + 514) * dsK n κ B₀ +
    2 * (pairCount n + 2) + authGMWDummyReplyBound n + 5

private def dsStep (n G κ B₀ : ℕ) : ℕ := dsGrow n B₀ * dsM n G κ B₀ + B₀

private def dsCap (n G κ B₀ : ℕ) : ℕ := dsSCap n B₀ * dsM n G κ B₀

private noncomputable abbrev dsExecI (n : ℕ) [NeZero n] :=
  WordInterface.exec (authGMWPartyPort n) (authGMWOfDolevStrongRealNetPort n)

private abbrev dsRouted (n t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  corruptRouter C (authGMWWordProtocolOfDolevStrong n t cap κ C)

private noncomputable def dsPot {n t : ℕ}
    (pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ)
    (cap : ℕ → ℕ) (G κ B₀ : ℕ) (C : Finset (Fin n))
    (st : (authGMWWordProtocolOfDolevStrong n t cap κ C).State) : ℕ :=
  max ((encAuthGMWBCWordState n st.1).length * dsM n G κ B₀)
    (subPot pot cap κ (dsCap n G κ B₀ + 1) C st.2 * dsGrow n B₀)

private theorem one_le_dsGrow (n B₀ : ℕ) : 1 ≤ dsGrow n B₀ :=
  le_trans (by decide : 1 ≤ 32) ((Nat.le_add_left 32 _).trans (Nat.le_add_left _ _))

private theorem length_subTag {m : ℕ} (j : Fin m) (w : List Bool) :
    (true :: encProd (encFinite (Fin m)) encBits (j, w)).length =
      2 * (encFinite (Fin m) j).length + w.length + 2 := by
  enc_len

private theorem dsPot_step {n t G κ B₀ r l L : ℕ}
    {pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ} {cap : ℕ → ℕ} {C : Finset (Fin n)}
    {s1 s1' : AuthGMWBCWordState n} {s2 s2' : (ofDSRouter n t cap κ C).State}
    (hl : l ≤ B₀) (hr : r ≤ subPot pot cap κ (dsCap n G κ B₀ + 1) C s2 + dsM n G κ B₀)
    (ha : (encAuthGMWBCWordState n s1').length ≤ (encAuthGMWBCWordState n s1).length +
      (authGMWBCGrowthSlope n * l + authGMWBCGrowthConst n))
    (hb : subPot pot cap κ (dsCap n G κ B₀ + 1) C s2' ≤
      subPot pot cap κ (dsCap n G κ B₀ + 1) C s2 + dsM n G κ B₀) :
    r ≤ dsPot pot cap G κ B₀ C (s1, s2) + (dsGrow n B₀ * dsM n G κ B₀ + L) ∧
      dsPot pot cap G κ B₀ C (s1', s2') ≤
        dsPot pot cap G κ B₀ C (s1, s2) + (dsGrow n B₀ * dsM n G κ B₀ + L) := by
  have hg := one_le_dsGrow n B₀
  have ha' : (encAuthGMWBCWordState n s1').length ≤
      (encAuthGMWBCWordState n s1).length + dsGrow n B₀ :=
    ha.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _) _)
  dsimp only [dsPot]
  generalize (encAuthGMWBCWordState n s1).length = a at ha' ⊢
  generalize (encAuthGMWBCWordState n s1').length = a' at ha' ⊢
  generalize subPot pot cap κ (dsCap n G κ B₀ + 1) C s2 = b at hr hb ⊢
  generalize subPot pot cap κ (dsCap n G κ B₀ + 1) C s2' = b' at hb ⊢
  generalize dsGrow n B₀ = g at hg ha' ⊢
  generalize dsM n G κ B₀ = M at hr hb ⊢
  have h1 : a * M ≤ max (a * M) (b * g) := le_max_left _ _
  have h2 : b * g ≤ max (a * M) (b * g) := le_max_right _ _
  exact ⟨by nlinarith, max_le (by nlinarith) (by nlinarith)⟩

private abbrev dsSubInit (n t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 2)) :=
  (corruptRouter C (authGMWOfDolevStrongSubFamily n t cap j κ C)).init

private abbrev dsInit (n t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  OracleComp.pi (dsSubInit n t cap κ C)

private abbrev dsInv {n t : ℕ}
    (pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ)
    (cap : ℕ → ℕ) (G κ B₀ : ℕ) (C : Finset (Fin n)) (k : ℕ)
    (s : (dsRouted n t cap κ C).State) : Prop :=
  dsPot pot cap G κ B₀ C s + dsStep n G κ B₀ * k ≤ dsCap n G κ B₀

private abbrev dsNil (n : ℕ) : DolevStrong.MultiDSWordState n := []

private abbrev dsFits (n t : ℕ) [NeZero n] (cap : ℕ → ℕ) (G κ B₀ lim : ℕ) (C : Finset (Fin n))
    {σ : Type} (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) :=
  RepliesFitOn (α := Bool) (dsRouted n t cap κ C) WordInterface.empty (dsExecI n) lim
    (dsCap n G κ B₀) o

private theorem mem_lowerWith_of_eq_map {α β γ : Type} {lim : ℕ} {f : α → β × γ}
    {p : ProbOracleComp OracleSpec.empty (β × γ)} {q : ProbOracleComp OracleSpec.empty α}
    (heq : p = f <$> q) {b : β} {c : γ}
    (hx : (b, c) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim p)) :
    ∃ a ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim q),
      (f a).1 = b ∧ (f a).2 = c := by
  rw [heq, lowerWith_map] at hx
  obtain ⟨a, ha, hfa⟩ := mem_supportWith_map_iff.mp hx
  exact ⟨a, ha, Prod.mk.inj hfa⟩

private theorem ofDS_step {n t G κ lim B₀ : ℕ} [NeZero n]
    {pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ}
    (hG : 1 ≤ G) (hpot : DSStepPot n t G pot) {cap : ℕ → ℕ} {C : Finset (Fin n)}
    {q : (Fin n × AuthGMWInput n) ⊕ AuthGMWOfDolevStrongRealQ n}
    {s1 : AuthGMWBCWordState n} {s2 : (ofDSRouter n t cap κ C).State}
    {y : protocolSpec n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n) q ×
      (authGMWWordProtocolOfDolevStrong n t cap κ C).State}
    (hq : ((dsExecI n).request q).length ≤ B₀)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((dsRouted n t cap κ C).handle q).run (s1, s2))))
    (hsz : dsPot pot cap G κ B₀ C (s1, s2) + dsStep n G κ B₀ ≤ dsCap n G κ B₀) :
    ((dsExecI n).reply q y.1).length ≤ dsPot pot cap G κ B₀ C (s1, s2) + dsStep n G κ B₀ ∧
      dsPot pot cap G κ B₀ C y.2 ≤ dsPot pot cap G κ B₀ C (s1, s2) + dsStep n G κ B₀ := by
  have hM0 := dsM.eq_1 n G κ B₀
  have hg := one_le_dsGrow n B₀
  have hsub : subPot pot cap κ (dsCap n G κ B₀ + 1) C s2 + dsM n G κ B₀ ≤ dsCap n G κ B₀ :=
    (Nat.add_le_add (le_mul_of_pos_right _ hg) (le_mul_of_pos_left _ hg)).trans
      ((Nat.add_le_add (le_max_right _ _) (le_add_right _ B₀)).trans hsz)
  have hrc := routeCorrupt_step_bounds (dsProto n t cap κ C) C _ lim (authGMWPartyPort n)
    (dsCompNet n) (dsPot pot cap G κ B₀ C) (dsGrow n B₀ * dsM n G κ B₀ + ·)
    (fun L => (Nat.add_assoc _ L 1).le) (Nat.zero_le _) hy (fun i x hqi _ _ hr => ?_) ?_
  · have hle := Nat.add_le_add_left hq (dsGrow n B₀ * dsM n G κ B₀)
    exact ⟨hrc.1.trans (Nat.add_le_add_left hle _), hrc.2.trans (Nat.add_le_add_left hle _)⟩
  · dsimp only [dsProto, authGMWWordProtocolOfDolevStrong, composeHetFamily, pkgComposeHetFamily,
      pkgMultiHybridWrap, authGMWHybridWordOfBC, liftHetMultiParty, Machine.comp, StateT.run] at hr
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hr <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_lowerWith_pure hr)
    · exact ⟨Nat.zero_le _, le_add_right _ _⟩
    · exact dsPot_step (hqi.elim (fun h => by rwa [h.1] at hq) (fun h => absurd h.2 hi))
        ((le_of_succ_le (length_authGMWIdealNetPort_reply_le n (.inl _))).trans (by omega))
        (length_authGMWBCPartyStep_le (cap κ) i x s1) (le_add_right _ _)
  · rintro (nq | ⟨j, sq⟩) rfl _ _ hr
    · obtain ⟨⟨⟨r0, s1'⟩, s2'⟩, hs2, rfl, rfl⟩ := mem_lowerWith_of_eq_map
        (pkgComposeHetFamily_handle_outer_run (dsPkg n) (dsHyb n cap) (dsSub n t cap) ..) hr
      have hnq : (encAuthGMWBCNetQ n nq).length ≤ B₀ := le_of_succ_le (le_of_succ_le hq)
      have hs1 : (encAuthGMWBCWordState n s1).length ≤ dsSCap n B₀ := le_of_mul_le_mul_right
        (c := dsM n G κ B₀) ((le_max_left _ _).trans ((le_add_right _ _).trans hsz)) (by omega)
      have hcost := (isCostBounded_authGMWBCNetHandle κ (min (cap κ) (2 ^ dsSCap n B₀)) C nq
        s1).mono ((bcNetCostBound_le_poly (Nat.min_le_right _ _)).trans (le_add_right _ (B₀ + 1)))
      rw [bcNetHandle_eq_min (S := dsSCap n B₀) C (hnq.trans (le_add_left B₀ _)) hs1] at hcost
      obtain ⟨hout, hp⟩ := Machine.runFrom_cost_bounds (iJ := dsSubI n) (B₀ := dsK n κ B₀)
        (m := ofDSRouter n t cap κ C) (M := dsCap n G κ B₀) (G := (G + 514) * dsK n κ B₀)
        (L := dsCap n G κ B₀ + (G + 514) * dsK n κ B₀) (subPot pot cap κ (dsCap n G κ B₀ + 1) C)
        (fun ⟨j, sq⟩ _ ⟨_, _⟩ hs h1 h2 => by
          obtain ⟨⟨_, _⟩, hz, rfl, rfl⟩ := mem_lowerWith_of_eq_map (SSP.parFinDep_handle ..) h2
          exact (subStep hG hpot j sq hs h1 hz).imp_left (le_trans · (Nat.add_le_add_right hs _)))
        _ le_rfl (isCostBounded_liftHetMultiParty _ (dsSubNet n) hcost) s2 (by omega) _ hs2
      have hsup := supportWith_mono (fun _ => Set.subset_univ _) _
        ((supportWith_interpret _ _ _).le (support_lowerWith_subset _ _ _ hout))
      exact dsPot_step hnq ((succ_le_succ (length_authGMWNetPort_reply_le n r0)).trans (by omega))
        (length_authGMWBCNetHandle_le κ (cap κ) C nq s1 (r0, s1') hsup) (hp.trans (by omega))
    · obtain ⟨⟨r1, sj'⟩, hr1, rfl, rfl⟩ := mem_lowerWith_of_eq_map
        (pkgComposeHetFamily_handle_sub_run (dsPkg n) (dsHyb n cap) (dsSub n t cap) ..) hr
      have h1 := (length_subTag j ((dsSubNet n j).query sq)).symm.le.trans (le_of_succ_le hq)
      have hq' : ((dsSubNet n j).query sq).length + 1 ≤ dsK n κ B₀ :=
        (show _ ≤ B₀ + 1 by omega).trans (le_add_left _ _)
      obtain ⟨hr0, hp0⟩ := subStep hG hpot j (.inr sq) ((le_add_right _ _).trans hsub) hq' hr1
      have hj := (length_encFinite_lt j).trans_eq (Nat.card_fin _)
      exact dsPot_step (Nat.zero_le B₀) (((length_subTag j _).le.trans (Nat.add_le_add_right
        (Nat.add_le_add_left hr0 _) 2)).trans (by omega)) (le_add_right _ _) (by omega)

end RealExecCap

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment `Z` with a
polynomial-time computable unary total `WordInterface.requestCost` bound, the untruncated real
execution of `authGMWWordProtocolOfDolevStrong n t cap` carries the full `Computational.ExecCap`
(`#10521`), for every fixed `n ≥ 1`, every threshold `t`, every `cap : ℕ → ℕ` (no
`ComputableInPolyTime` or `PolynomiallyBounded` premise on `cap`), and every static corruption set
`C`. Neither `SteadyAdversaryAdmissible` nor `Environment.IsPPT` is required. -/
theorem execCap_authGMWWordProtocolOfDolevStrong_of_cost (n t : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongCompNetPort n) control
      (authGMWWordProtocolOfDolevStrong n t cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary _ _ control hcostA C Z hcost
  obtain ⟨G, pot, hG, hpot0, hpot⟩ := DolevStrong.multiDSWordStep_exists_pot_le n t
  refine ⟨fun e => dsCap n G e.secParam (B (e.secParam, e.aux)), by realize_ppt [dsCap, dsM, dsK,
    dsSCap, dsGrow, bcCostPoly, mpGMWMultiStride, mpGMWPairStride], ?_⟩
  rintro ⟨κ, lim, z⟩ _ o sO s₀ hs₀
  change s₀ ∈ (ProbComp.eval (dsInit n t cap κ C >>= fun s2 => pure ({}, s2))).support at hs₀
  rw [ProbComp.eval_bind] at hs₀
  supp_cases hs₀ with ⟨s2, hs2, rfl⟩
  have hpi := (ProbComp.mem_support_pi_iff (dsSubInit n t cap κ C) s2).mp hs2
  have hs0 : s2 0 = dsNil n := (PMF.mem_support_pure_iff _ _).mp
    (ProbComp.eval_pure (dsNil n) ▸ (hpi 0 : s2 0 ∈ (ProbComp.eval (pure (dsNil n))).support))
  set B₀ := B (κ, z)
  have hinit : subPot pot cap κ (dsCap n G κ B₀ + 1) C s2 = 0 := Nat.add_eq_zero_iff.mpr
    ⟨by rw [hs0, hpot0], Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => Nat.mul_le_mul_left 64
      (hmPot_le (M := 0) fun _ p h => repliesFitOn_of_fHComMulWord_empty p (hpi i.succ.succ) h _))⟩
  suffices ∀ {k} {p : ProbOracleComp _ Bool}, p.IsCostBounded (dsExecI n).requestCost k →
      ∀ {s sO}, k ≤ B₀ → dsInv pot cap G κ B₀ C k s → dsFits n t cap G κ B₀ lim C o p s sO from
    this (k := B₀) (hZ κ z) le_rfl (by
      simp only [dsInv, dsPot, hinit, Nat.zero_mul, Nat.max_zero]
      simp only [dsStep, dsCap, dsSCap, Nat.add_mul, Nat.mul_right_comm _ _ B₀, ← Nat.add_assoc]
      exact (le_add_right _ _).trans' (Nat.add_le_add_left (le_mul_of_pos_right _ (succ_pos _)) _))
  intro k p hk
  induction hk with
  | pure a _ => exact fun _ _ => .pure a _ _
  | liftBind op _ k _ ih =>
    rintro ⟨s1, s2⟩ sO hkB hsz
    rcases op with _ | q
    · exact .coin fun a => ih a hkB hsz
    · have hq : ((dsExecI n).request q).length ≤ B₀ := le_of_succ_le ((le_add_left _ k).trans hkB)
      have h1 : _ + (dsStep n G κ B₀ * k + dsStep n G κ B₀) ≤ _ := LE.le.trans' hsz
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (le_add_left 1 _) k)) _)
      have hst {x} (hx : x ∈ (runWith o _ sO).support) := ofDS_step (lim := lim) hG hpot hq
        (mem_support_of_mem o hx) ((Nat.add_le_add_left (le_add_left _ _) _).trans h1)
      exact .query (fun _ hx => (hst hx).1.trans (by omega)) fun _ hx =>
        ih _ ((le_add_right _ _).trans hkB) ((Nat.add_le_add_right (hst hx).2 _).trans (by omega))

/-! ### Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts
general adversaries to `SteadyAdversaryAdmissible` `#5293`, and restricts environments to a
polynomial-time computable unary `WordInterface.requestCost` bound `#10521`; `#1212` remains open):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any eligible `A` with
`compSim (authGMWWordSimOfDolevStrong n t cap) A` into `Computational.ConcreteProfile.ofRuntime` of
`authGMWExecCutTarget`, with identity budget map, reply-cap floor `0`, and error
`authGMWWordErr n cap κ`. `PolynomiallyBounded cap` is not required. -/
theorem authGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
        (authGMWExecCutTarget n cap control) (fun _ => 0))
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfDolevStrong n t cap) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) :=
  let w := authGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t hcap control hA
  { eligible := w.eligible
    carry := fun _ _ C Z _ h =>
      ⟨execCap_fAuthGMWWord_of_cost n cap w.eligible.1 C Z h.1.2, h.2⟩
    bound := fun κ b C Z draw h => w.bound κ b C Z draw ⟨h.1.1, h.2⟩ }

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: restrictions as in the module docstring,
including retained synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers, local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` hybrids, `C.card ≤ t ∨ C = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, and unary environment `WordInterface.requestCost` bound `#10521`; `#1212` remains open):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` into
`Computational.ConcreteProfile.ofRuntime` of `authGMWExecCutTarget`, with identity budget map,
reply-cap floor `0`, and error `authGMWWordErr n cap κ`. `PolynomiallyBounded cap` is not
required. -/
theorem authGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
        (authGMWExecCutTarget n cap control) (fun _ => 0))
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t hcap
      control hA⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: restrictions as in the module docstring,
including retained synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers, local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` hybrids, `C.card ≤ t ∨ C = Finset.univ`, and unary environment
`WordInterface.requestCost` bound `#10521`; uniform strict-PPT auxiliary-input samplers; `#1212`
remains open): asymptotic `Computational.Witness` pairing `dummyAdversary` directly with
`authGMWWordSimOfDolevStrong n t cap` into `authGMWExecCutTarget`. No `SteadyAdversaryAdmissible`
premise is required. -/
theorem authGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfDolevStrongRealNetPort n)
      (authGMWOfDolevStrongExecCutThresholdSource n t (authGMWOfDolevStrongRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfDolevStrongRealNetPort n))
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
      (authGMWWordSimOfDolevStrong n t cap) :=
  let w := authGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le n t hcap hpoly
  { eligible := w.eligible
    carry := fun C Z hZ =>
      ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap w.eligible.1 C Z hZ.2.2⟩
    close := fun C Z hZ => w.close C Z ⟨hZ.1, hZ.2.1⟩ }

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: restrictions as in the module docstring,
including retained synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers, local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` hybrids, `C.card ≤ t ∨ C = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, and unary environment `WordInterface.requestCost` bound `#10521`; uniform strict-PPT
auxiliary-input samplers; `#1212` remains open): asymptotic `Computational.Witness` pairing any
`authGMWOfDolevStrongExecCutThresholdSource`-eligible adversary `A` with
`compSim (authGMWWordSimOfDolevStrong n t cap) A` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfDolevStrongExecCutThresholdSource n t control)
      (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfDolevStrong n t cap) A) :=
  (authGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_authGMWWordErr n hpoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: restrictions as in the module docstring,
including retained synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers, local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` hybrids, `C.card ≤ t ∨ C = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, and unary environment `WordInterface.requestCost` bound `#10521`; uniform strict-PPT
auxiliary-input samplers; `#1212` remains open): asymptotic uniform strict-PPT
`Computational.EmulatesOn` of `(fAuthGMWWord n cap).toProtocol` by
`authGMWWordProtocolOfDolevStrong n t cap` into `authGMWExecCutTarget`. Unlike
`authGMWWordOfDolevStrong_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier_of_card_le`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem authGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfDolevStrongExecCutThresholdSource n t control)
      (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le n t hcap
      hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment `Z`
with a polynomial-time computable unary total `WordInterface.requestCost` bound, one uniform closed
strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWWordSimOfDolevStrong n t cap) A` (`#1212`,
`#5293`, `#10521`), for every fixed `n ≥ 1`, threshold `t`, and static corruption set `C`. Neither
`SteadyAdversaryAdmissible` nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_ideal_exec_authGMWWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
      (compSim (authGMWWordSimOfDolevStrong n t cap) A) C Z κ z) :=
  isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost n hcap
    (authGMWWordSimOfDolevStrong_isPPT n t hcap) hA hcostA C hZ hcost

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment `Z`
with a polynomial-time computable unary total `WordInterface.requestCost` bound, one uniform closed
strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMWWordProtocolOfDolevStrong n t cap` with `A` (`#1212`, `#5293`, `#10521`), for every fixed
`n ≥ 1`, threshold `t`, and static corruption set `C`. Neither `SteadyAdversaryAdmissible` nor
`PolynomiallyBounded cap` is required. -/
theorem isPPT_real_exec_authGMWWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfDolevStrong n t cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfDolevStrong_of_cost n t cap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfDolevStrong_isPPT n t hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
