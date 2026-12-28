/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Explicit Broadcast

`AuthGMWMultiParty.MultiHComWordOfBC` emulates `Cslib.Crypto.Protocols.UC.fMultiHComWord` by
`Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBC` over an explicit ideal broadcast slot
(`Cslib.Crypto.Protocols.UC.fMultiBCWord` at slot `0`) and ideal pairwise
`Cslib.Crypto.Protocols.UC.fHCom2Word` sessions (at slots `Fin.succ`), into the uncapped target
`Cslib.Crypto.Protocols.UC.multiHComTarget`, which imposes no
`Cslib.Crypto.Protocols.UC.Computational.ExecCap` on the untruncated ideal execution (`#10521`).
This module restates the emulation into the existing `Computational.Profile.execCut` target
`Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` (publicly re-exported from
`AuthGMWMultiParty.MultiHComExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Simulator request cost.** `multiHComSimWordOfBC n cap` composes `multiHComSimWord n cap` with
  `multiHComBCRelay n cap`. Because the transition-growth bounds produced by
  `fMultiBCWord_exists_computable_steps` hold for every `MultiBCState n` independently of the
  capacity schedule, pairing `MultiHComBCRelay.exists_relay_bounds` with
  `adversaryRequestCostBounded_multiHComSimWord` and `AdversaryRequestCostBounded.compSim` proves
  `adversaryRequestCostBounded_multiHComSimWordOfBC` for every fixed `n ≥ 1` and every
  `cap : ℕ → ℕ`, with no computability or growth assumption on `cap`.
* **Broadcast-slot replies and capacity independence.** Slot `0` initializes `fMultiBCWord` with
  one-bit payload cap `multiHComBCMsgCap` (`1`), so `MultiBCState.PayloadsBounded` (via
  `MultiBCState.PayloadsBounded.init`, `MultiBCState.PayloadsBounded.onInput`,
  `MultiBCState.PayloadsBounded.onBackdoor`, and `MultiBCState.PayloadsBounded.routedPure`) bounds
  every reachable reply of slot `0` in `3 * n + 13` bits independently of `cap` and `κ` (and
  `3 * n + 14` bits after static-corruption routing). The same invariant holds for the internal
  `MultiBCState n` maintained by `multiHComBCRelay n cap`.
* **Ideal `ExecCap`.** `fMultiHComWord n cap` echoes queried slot indices and index lists, so
  `Computational.ProtocolCap` is discharged via `protocolCap_fMultiHComWord_of_cost` after
  transporting the environment's request-cost bound with `hasPolyRequestCost_absorbAdversary`.
  Combining the reachable slot-`0` bound with `length_multiHComSimWord_reply_le` (for pairwise
  slots) and `Computational.ReplyCap.liftAdversary_of_linearReply_inv` (for forwarded party queries
  and invariant-carrying cost induction) yields
  `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost` for every `cap : ℕ → ℕ`. For a composed
  simulator `compSim (multiHComSimWordOfBC n cap) A` with `SteadyAdversaryAdmissible` `A` and
  polynomial-time computable `cap`, the re-exported `execCap_fMultiHComWord_of_cost` applies
  directly via `isPPT_compSim_multiHComSimWordOfBC` and `AdversaryRequestCostBounded.compSim`.
* **Real `ExecCap`.** `execCap_multiHComWordProtocolOfBC_of_cost` transports the environment's
  request-cost bound through any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring
  neither `SteadyAdversaryAdmissible` nor a call-count bound) and bounds every reachable routed
  reply of `multiHComWordProtocolOfBC n cap` linearly in the request length using
  `repliesFitOn_of_cost_inv`, `hetSessionRouter_runFrom_preserves_slot`, the reachable slot-`0`
  bound, `multiHComPairSubsWord_reply_le`, and `multiHComWordProtocol_party_reply_le`, for every
  `cap : ℕ → ℕ`.
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  request and stored state, an environment feeding replies back as requests can double their length
  each round. The simulator-independent source profile `multiHComWordOfBCExecCutSource` therefore
  restricts environments to those with a polynomial-time computable unary bound on their total
  `WordInterface.requestCost` (definitionally equal to `HasPolyRequestCost`, written out directly so
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import).
* **Closed strict-PPT output laws.** `isPPT_ideal_exec_multiHComWordOfBC_of_cost` and
  `isPPT_real_exec_multiHComWordOfBC_of_cost` apply `isPPT_exec_of_reachable` under
  `ComputableInPolyTime cap encUnary encNat` (without `PolynomiallyBounded cap`) and require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A` (without `SteadyAdversaryAdmissible`).
  On the ideal side, `exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable` absorb `A`
  into `Z` so `compSim (multiHComSimWordOfBC n cap) A` itself need not be strict PPT.

The protocol, relay, and simulators are unchanged from `AuthGMWMultiParty.MultiHComWordOfBC`, so the
unconditional pointwise distinguishing advantage bound remains `multiHComErr n cap C κ`
(`advantage_multiHComWordOfBC_compSim_le`), which vanishes when `C = ∅`, `C = Finset.univ`,
`(Finset.univ \ C).card ≤ 1`, or `n ≤ 2`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`, in this library's constant-party,
single-session, static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port
UC model, with zero computational hardness assumptions. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed. The `_of_syncAbort` suffix marks the witness and emulation
theorems that retain the embedded synchronous-abort step (`#1212`, `#5293`, and `#10521` remain
open):

* **Synchronous abort remains (`#1212`).** Only the shared broadcast transcript
  `MultiHComHybridWordState.pub` is replaced by explicit `fMultiBCWord` slot `0`.
  `MultiHComNetQ.abort` still marks the sender aborted for all honest parties simultaneously via
  `MultiHComHybridWordState.setAbortAll` when `C.Nonempty` (no-op when `C = ∅`), matching
  `fMultiHCom`; abort is not derived from `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0`
  (`fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap`) and slots `Fin.succ e` (pairwise
  `fHCom2Word (multiHComPairCap n cap)`) remain ideal functionalities, including their
  sender-identity guards (authenticated broadcast and authenticated pairwise links), not
  realizations from point-to-point channels or bit OT.
* **Adversaries (`#5293`).** `multiHComWordOfBCExecCutSource` inherits `SteadyAdversaryAdmissible`
  from `multiHComOfBCSource` (so `multiHComOfBCSource_eligible_dummy` applies definitionally, and
  `multiHComWordOfBC_execCut_dummy_witness_of_syncAbort` takes no `SteadyAdversaryAdmissible`
  premise). Note that `multiHComSimWordOfBC` has a linear reply bound only on reachable
  `MultiBCState` values, not on arbitrary unreachable states storing oversized payloads, so
  `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply` does not eliminate steadiness for
  `compSim` target eligibility. By contrast, `execCap_multiHComWordProtocolOfBC_of_cost`,
  `isPPT_ideal_exec_multiHComWordOfBC_of_cost`, and `isPPT_real_exec_multiHComWordOfBC_of_cost`
  drop `SteadyAdversaryAdmissible` and require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (`#10521`).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding some strict-PPT
  environments accepted by `multiHComOfBCSource` (such as iterated echo-feedback environments).
* **Party count and capacity schedule.** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, `MultiHComBCCompNetQ 0` is empty so no total `WordPort` exists, while
  `advantage_multiHComWordOfBC_compSim_le` still holds; at `n = 1`, `pairCount 1 = 0` and slot `0`
  remains present). `adversaryRequestCostBounded_multiHComSimWordOfBC`,
  `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost`, and
  `execCap_multiHComWordProtocolOfBC_of_cost` hold for arbitrary `cap : ℕ → ℕ` (no computability or
  growth assumption). The closed strict-PPT output laws require
  `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary `encNat`, covering e.g.
  `cap κ = 2 ^ κ`, without `PolynomiallyBounded cap`). The asymptotic witness and emulation
  theorems additionally inherit `PolynomiallyBounded cap` from
  `multiHComOfBCDummyWitness_of_syncAbort` and `multiHComOfBCWitness_of_syncAbort` (used to make
  the `multiHComErr` global bound negligible).
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `multiHComWordOfBCExecCutSource` is
  `noncomputable` (inheriting from `multiHComBCRealNetPort`), while `multiHComWordProtocolOfBC`,
  `multiHComBCRelay`, and `multiHComSimWordOfBC` remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComWordOfBCExecCutSource`: `multiHComOfBCSource` extended with a
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (pairing
  with `Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` re-exported from
  `AuthGMWMultiParty.MultiHComExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `adversaryRequestCostBounded_multiHComSimWordOfBC`: simulator ideal-network request-cost bound for
  arbitrary `cap : ℕ → ℕ`.
* `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost`: ideal-side `Computational.ExecCap` for
  `multiHComSimWordOfBC n cap` and arbitrary `cap : ℕ → ℕ` (complementing the re-exported
  `execCap_fMultiHComWord_of_cost` for general strict-PPT simulators).
* `execCap_multiHComWordProtocolOfBC_of_cost`: real-side `Computational.ExecCap` for arbitrary
  `cap : ℕ → ℕ` and any strict-PPT `AdversaryRequestCostBounded` adversary.
* `multiHComWordOfBC_execCut_dummy_witness_of_syncAbort`,
  `multiHComWordOfBC_execCut_admissible_witness_of_syncAbort`, and
  `multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort`:
  `Computational.Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `(fMultiHComWord n cap).toProtocol` over explicit `fMultiBCWord` and pairwise `fHCom2Word`.
* `isPPT_ideal_exec_multiHComWordOfBC_of_cost`, `isPPT_real_exec_multiHComWordOfBC_of_cost`:
  uniform closed strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `Cslib.Crypto.Protocols.UC.fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `multiHComOfBCSource n control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (multiHComPartyPort n) control` is at most a polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(`#10521`). The condition mentions neither the adversary, simulator, protocol, capacity schedule,
nor corruption set; `multiHComOfBCSource_eligible_dummy` establishes `dummyAdversary` eligibility
definitionally. -/
@[expose] noncomputable def multiHComWordOfBCExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R :=
  { multiHComOfBCSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Simulator request-cost bound -/

/-- `multiHComSimWordOfBC n cap` satisfies `AdversaryRequestCostBounded` over
`(multiHComIdealNetPort n, multiHComBCRealNetPort n)` for every fixed `n ≥ 1` (including `n = 1`
where `pairCount 1 = 0`) and every capacity schedule `cap : ℕ → ℕ` (no computability or growth
assumption on `cap` is required). -/
theorem adversaryRequestCostBounded_multiHComSimWordOfBC (n : ℕ) [NeZero n] (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded (multiHComIdealNetPort n) (multiHComBCRealNetPort n)
      (multiHComSimWordOfBC n cap) := by
  obtain ⟨_, _, _, _, _, _, hg, hInLen, hBackLen⟩ :=
    fMultiBCWord_exists_computable_steps n (cap := fun _ => 0) (msgCap := fun _ => 0)
      (.const 0) (.const 0)
  obtain ⟨c, e, hbound⟩ := MultiHComBCRelay.exists_relay_bounds (n := n) cap hg hInLen hBackLen
  let rPort := multiHComBCRealNetPort n
  have hsec : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => x.1.secParam) :=
    (show ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary by realize_ppt).polyBounded
  have hl := (rPort.queryDecoder.computableInPolyTime.comp
    (.snd (encPPTParam n) encBits)).polyBounded_length
  have hrelay : AdversaryRequestCostBounded (multiHComRealNetPort n) rPort
      (multiHComBCRelay n cap) :=
    ⟨fun p w => c * (p.secParam + (rPort.query (rPort.queryDecoder.decode w)).length + 1) ^ e,
      by growth_poly, fun p w s =>
        (hbound p.secParam p.corrupted (rPort.queryDecoder.decode w) s).2⟩
  exact (adversaryRequestCostBounded_multiHComSimWord n cap).compSim hrelay

/-! ### 3. Capacity-independent ideal and real execution caps -/

private theorem eq_of_mem_support_of_eq_pure {ι α : Type} {spec : ι → Type}
    {p : ProbOracleComp spec α} {x y : α} (hp : p = pure y)
    (hx : x ∈ OracleComp.support p) : x = y :=
  OracleComp.eq_of_mem_supportWith_pure (hp ▸ hx)

private theorem mem_support_of_eq_map {ι α β : Type} {spec : ι → Type}
    {p : ProbOracleComp spec β} {q : ProbOracleComp spec α} {f : α → β}
    (hp : p = f <$> q) {y : β} (hy : y ∈ OracleComp.support p) :
    ∃ x ∈ OracleComp.support q, f x = y :=
  OracleComp.mem_supportWith_map_iff.mp (hp ▸ hy)

private theorem mem_support_lowerWith_map_iff {ι α β : Type} {spec : ι → Type}
    (I : WordInterface spec) (lim : ℕ) {p : ProbOracleComp spec β}
    {q : ProbOracleComp spec α} {f : α → β} (hp : p = f <$> q) {y : β} :
    y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim p) ↔
      ∃ x ∈ OracleComp.support (ProbOracleComp.lowerWith I lim q), f x = y := by
  rw [hp, ProbOracleComp.lowerWith_map]
  exact OracleComp.mem_supportWith_map_iff

private abbrev bcReplyConst (n : ℕ) : ℕ := 3 * n + 6 * pairCount n + 28

private theorem length_bcCompNet_outer_reply_le {n : ℕ} [NeZero n] (r : MultiHComNetR) :
    ((multiHComBCCompNetPort n).reply (.inl r)).length + 1 ≤ bcReplyConst n := by
  have h : ((multiHComBCCompNetPort n).reply (.inl r)).length ≤ 6 := by
    change (false :: encMultiHComNetR r).length ≤ 6
    rcases r with _ | (_ | (_ | _)) <;> decide
  dsimp only [bcReplyConst]
  omega

private theorem length_bcCompNet_sub_reply_le {n : ℕ} [NeZero n] (j : Fin (pairCount n + 1))
    (r : RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j)) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨j, r⟩)).length ≤
      ((multiHComBCSubNetPort n j).reply r).length + 2 * (pairCount n + 1) + 2 := by
  have hj : (encFinite (Fin (pairCount n + 1)) j).length < pairCount n + 1 := by
    simpa only [Nat.card_fin] using length_encFinite_lt j
  change (encProd (encFinite (Fin (pairCount n + 1))) encBits
    (j, (multiHComBCSubNetPort n j).reply r)).length + 1 ≤ _
  rw [length_encProd]
  enc_len

private theorem length_bcCompNet_sub_zero_le {n : ℕ} [NeZero n]
    (r : RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))
    (hr : ((multiBCNetPort n).reply r).length ≤ 4 * 1 + 3 * n + 10) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨0, r⟩)).length + 1 ≤ bcReplyConst n := by
  have htag : ((multiHComBCCompNetPort n).reply (.inr ⟨0, r⟩)).length ≤
      ((multiBCNetPort n).reply r).length + 2 * (pairCount n + 1) + 2 :=
    length_bcCompNet_sub_reply_le (n := n) 0 r
  dsimp only [bcReplyConst]
  omega

private theorem length_bcCompNet_sub_succ_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) (r : RoutedNetR HComOutput (Option HComOutput))
    (hr : ((multiHComSubNetPort n).reply r).length ≤
      2 * ((multiHComSubNetPort n).query q).length + 4 * pairCount n + 23) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨e.succ, r⟩)).length + 1 ≤
      2 * ((multiHComBCCompNetPort n).query (.sub e.succ q)).length + bcReplyConst n := by
  have htag : ((multiHComBCCompNetPort n).reply (.inr ⟨e.succ, r⟩)).length ≤
      ((multiHComSubNetPort n).reply r).length + 2 * (pairCount n + 1) + 2 :=
    length_bcCompNet_sub_reply_le e.succ r
  have hqge : ((multiHComSubNetPort n).query q).length ≤
      ((multiHComBCCompNetPort n).query (.sub e.succ q)).length := by
    change ((multiHComBCSubNetPort n e.succ).query q).length ≤
      (encProd (encFinite (Fin (pairCount n + 1))) encBits
        (e.succ, (multiHComBCSubNetPort n e.succ).query q)).length + 1
    rw [length_encProd]
    enc_len
  dsimp only [bcReplyConst]
  omega

private theorem relayOuter_preserves_bc {n : ℕ} [NeZero n] {κ c : ℕ} {C : Finset (Fin n)}
    {q : MultiHComBCNetQ n} {s s' : MultiHComBCRelayState n} (hs : s.bc.PayloadsBounded 1)
    (hs' : s' ∈ OracleComp.support (MultiHComBCRelay.relayOuter κ c C q s)) :
    s'.bc.PayloadsBounded 1 := by
  cases q with
  | step nq =>
    cases hkey : nq.bcKey with
    | none =>
      simp only [MultiHComBCRelay.relayOuter, hkey] at hs'
      split_ifs at hs' <;> supp_cases hs' <;> exact hs
    | some key =>
      simp only [MultiHComBCRelay.relayOuter, hkey] at hs'
      split_ifs at hs'
      · exact OracleComp.eq_of_mem_supportWith_pure hs' ▸ hs
      · obtain ⟨o, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs'
        exact o.casesOn hs fun b => (hs.onInput key.sender (key.bcSid κ, .broadcast [b])).2
  | recv i key =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs'
    split_ifs
    · exact (hs.onInput i (key.bcSid κ, .poll)).2
    · exact hs

private theorem simWord_relayCall_replySub_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor)
    (sS : (multiHComSimWord n cap κ C).State)
    {r : MultiHComCompNetR} {sS' : (multiHComSimWord n cap κ C).State}
    (hr : (r, sS') ∈ OracleComp.support
      ((multiHComSimWord n cap κ C).runFrom (MultiHComBCRelay.relayCall (.sub e q)) sS)) :
    ((multiHComSubNetPort n).reply (MultiHComBCRelay.replySub r)).length ≤
      2 * ((multiHComSubNetPort n).query q).length + 4 * pairCount n + 23 := by
  dsimp only [MultiHComBCRelay.relayCall, queryNet] at hr
  rw [Machine.runFrom_map, Machine.runFrom_query] at hr
  obtain ⟨⟨r₀, s₁⟩, hr₀, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hsim := length_multiHComSimWord_reply_le n cap κ C (.inr (.sub e q)) sS (r₀, s₁) hr₀
  have hq : ((multiHComRealNetPort n).query (.inr (.sub e q))).length ≤
      ((multiHComSubNetPort n).query q).length + 2 * pairCount n + 3 := by
    have he : e.val < pairCount n := e.isLt
    change (encMultiHComCompNetQPayload n (.inr (e, q))).length + 1 ≤
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor q).length +
        2 * pairCount n + 3
    enc_len [encFinEnum_fin_apply]
  have hsub : ((multiHComSubNetPort n).reply (MultiHComBCRelay.replySub r)).length ≤
      ((multiHComRealNetPort n).reply r₀).length + 1 := by
    rw [← (Prod.mk.inj heq).1]
    rcases r₀ with _ | (_ | rs)
    · exact Nat.le_add_left 1 _
    · exact Nat.le_add_left 1 _
    · exact Nat.le_add_right ((multiHComSubNetPort n).reply rs).length 3
  dsimp only at hsim
  omega

private theorem simWordOfBC_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComBCRealQ n) (sR : MultiHComBCRelayState n)
    (sS : (multiHComSimWord n cap κ C).State) (hs : sR.bc.PayloadsBounded 1)
    {r : MultiHComBCRealR n} {sR' : MultiHComBCRelayState n}
    {sS' : (multiHComSimWord n cap κ C).State}
    (hy : (r, (sR', sS')) ∈ OracleComp.support
      (((multiHComSimWordOfBC n cap κ C).handle q).run (sR, sS))) :
    ((multiHComBCRealNetPort n).reply r).length ≤
        2 * ((multiHComBCRealNetPort n).query q).length + bcReplyConst n ∧
      sR'.bc.PayloadsBounded 1 := by
  let S := multiHComSimWord n cap κ C
  obtain ⟨⟨⟨r₁, sR₁⟩, sS₁⟩, hz, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  cases heq
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hz)).1
    exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 28)), hs⟩
  · obtain ⟨s₂, hs₂, hmk⟩ :=
      OracleComp.mem_supportWith_map_iff.mp (S.mem_support_runFrom_fst _ sS hz)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    exact ⟨(length_bcCompNet_outer_reply_le (n := n) .ack).trans (Nat.le_add_left _ _),
      relayOuter_preserves_bc hs hs₂⟩
  · cases j using Fin.cases with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hz)).1
      obtain ⟨hbc, hs'⟩ := hs.routedPure C subQ
      exact ⟨(length_bcCompNet_sub_zero_le _ hbc).trans (Nat.le_add_left _ _), hs'⟩
    | succ e =>
      obtain ⟨⟨⟨rp, sR₂⟩, _⟩, hp, hmk⟩ := mem_support_of_eq_map
        (S.runFrom_map
          (fun res => ((Sum.inr (Sum.inr ⟨e.succ, res.1⟩) : MultiHComBCRealR n), res.2))
          (MultiHComBCRelay.relayPair e subQ sR) sS) hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hmk).1
      have hpair : ((multiHComSubNetPort n).reply rp).length ≤
          2 * ((multiHComSubNetPort n).query subQ).length + 4 * pairCount n + 23 ∧
          sR₂.bc = sR.bc := by
        rcases subQ with p | bq
        · obtain ⟨⟨rc, _⟩, hrc, hpeq⟩ := mem_support_of_eq_map
            (S.runFrom_map (fun rc => (MultiHComBCRelay.replySub rc, sR))
              (MultiHComBCRelay.relayCall (.sub e (.inl p))) sS) hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hpeq).1
          exact ⟨simWord_relayCall_replySub_le cap κ C e (.inl p) sS hrc, rfl⟩
        · obtain ⟨⟨_, sMid⟩, _, hp₁⟩ := S.mem_support_runFrom_bind.mp hp
          obtain ⟨⟨rc, _⟩, hrc, hp₂⟩ := S.mem_support_runFrom_bind.mp hp₁
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hp₂)).1
          exact ⟨simWord_relayCall_replySub_le cap κ C e (.inr bq) sMid hrc, by split_ifs <;> rfl⟩
      exact ⟨(length_bcCompNet_sub_succ_le e subQ rp hpair.1).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _),
        hpair.2.symm ▸ hs⟩

/-- Ideal-side `Computational.ExecCap` for `multiHComSimWordOfBC n cap` against
`(fMultiHComWord n cap).toProtocol` for every environment with a polynomial-time computable unary
`WordInterface.requestCost` bound and every capacity schedule `cap : ℕ → ℕ` (no computability or
growth assumption on `cap` and no strict-PPT assumption on `Z` are required; `#10521`, `#1212`).
Unlike applying `execCap_fMultiHComWord_of_cost` to `multiHComSimWordOfBC_isPPT`, this avoids
requiring `ComputableInPolyTime cap encUnary encNat` by bounding reachable simulator replies
directly via `MultiBCState.PayloadsBounded`, `length_multiHComSimWord_reply_le`, and
`Computational.ReplyCap.liftAdversary_of_linearReply_inv`. -/
theorem execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCRealQ n) (MultiHComBCRealR n))
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).requestCost
        (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) (multiHComBCRealNetPort n)
      (fMultiHComWord n cap).toProtocol (multiHComSimWordOfBC n cap) C Z := by
  refine ⟨?_, protocolCap_fMultiHComWord_of_cost n cap C Z
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComIdealNetPort n)
      (multiHComBCRealNetPort n) (adversaryRequestCostBounded_multiHComSimWordOfBC n cap)
      C Z hcost)⟩
  obtain ⟨B, hB, hZ⟩ := hcost
  refine Computational.ReplyCap.liftAdversary_of_linearReply_inv
    (multiHComPartyPort n) (multiHComIdealNetPort n) (multiHComBCRealNetPort n)
    (multiHComSimWordOfBC n cap) C (fun _ s => s.1.bc.PayloadsBounded 1) 2 (bcReplyConst n)
    (fun κ ⟨sR₀, sS₀⟩ hs₀ => ?_)
    (fun κ _ q ⟨sR, sS⟩ ⟨r, sR', sS'⟩ hs hy =>
      simWordOfBC_step_le cap κ C q sR sS hs (ProbOracleComp.support_lowerWith_subset _ _ _ hy))
    Z hB hZ
  supp_cases hs₀ [multiHComSimWordOfBC, compSim, Machine.comp, multiHComBCRelay,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, heq⟩
  exact (Prod.mk.inj heq).1 ▸ MultiBCState.PayloadsBounded.init le_rfl C

private theorem protocolOfBC_net_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (bq : MultiHComBCCompNetQ n)
    (st : (multiHComHybridWordOfBC n cap κ C).State)
    (sl : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State)
    (hsl : (sl 0).PayloadsBounded 1)
    {r : MultiHComBCCompNetR n} {st' : MultiHComBCWordState n}
    {sl' : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State}
    (hr : (r, (st', sl')) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((multiHComWordProtocolOfBC n cap κ C).handle (.inr bq)).run (st, sl)))) :
    ((multiHComBCCompNetPort n).reply r).length + 1 ≤
        2 * ((multiHComBCCompNetPort n).query bq).length + bcReplyConst n ∧
      (sl' 0).PayloadsBounded 1 := by
  let pkg := hetReplyPkg (pairCount n + 1) (MultiHComBCSubOut n) (MultiHComBCSubBackR n)
  rcases bq with nq | ⟨j, subQ⟩
  · obtain ⟨⟨⟨r₀, _⟩, sl₁⟩, hz, hmk⟩ := mem_support_of_eq_map
      (pkgComposeHetFamily_handle_outer_run pkg (multiHComHybridWordOfBC n cap)
        (multiHComBCSubFamily n cap) κ C nq st sl)
      (ProbOracleComp.support_lowerWith_subset _ _ _ hr)
    obtain ⟨rfl, hseq⟩ := Prod.mk.inj hmk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hseq
    refine ⟨(length_bcCompNet_outer_reply_le r₀).trans (Nat.le_add_left _ _),
      hetSessionRouter_runFrom_preserves_slot C (fun i => multiHComBCSubFamily n cap i κ C) 0
        (MultiBCState.PayloadsBounded 1) (fun sq s y hs hy => ?_) _ sl hsl hz⟩
    rcases sq with ⟨i, inp⟩ | bq₀
    · exact (eq_of_mem_support_of_eq_pure (ProbOracleComp.sample_pure _) hy) ▸ (hs.onInput i inp).2
    · exact (eq_of_mem_support_of_eq_pure (ProbOracleComp.sample_pure _) hy) ▸ (hs.onBackdoor bq₀).2
  · obtain ⟨⟨rj, sj'⟩, hrj, hmk⟩ := (mem_support_lowerWith_map_iff WordInterface.empty lim
      (pkgComposeHetFamily_handle_sub_run pkg (multiHComHybridWordOfBC n cap)
        (multiHComBCSubFamily n cap) κ C j subQ st sl)).mp hr
    obtain ⟨rfl, hseq⟩ := Prod.mk.inj hmk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hseq
    let slf : (i : Fin (pairCount n + 1)) →
        (corruptRouter C (multiHComBCSubFamily n cap i κ C)).State := sl
    cases j using Fin.cases with
    | zero =>
      have h0 := eq_of_mem_support_of_eq_pure
        ((fMultiBCWord n (multiHComBCCap n cap)
          multiHComBCMsgCap).corruptRouter_handle_inr_run_pure κ C
          (onIn := MultiBCState.onInput) (onBack := MultiBCState.onBackdoor)
          (fun _ _ _ => rfl) (fun _ _ => rfl) subQ (sl 0))
        (ProbOracleComp.support_lowerWith_subset _ _ _ hrj)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      obtain ⟨hbc, hs'⟩ := hsl.routedPure C subQ
      exact ⟨(length_bcCompNet_sub_zero_le _ hbc).trans (Nat.le_add_left _ _),
        Eq.mpr (congrArg (MultiBCState.PayloadsBounded 1) (Function.update_self 0 _ slf)) hs'⟩
    | succ e =>
      exact ⟨length_bcCompNet_sub_succ_le e subQ rj
          ((multiHComPairSubsWord_reply_le cap κ C lim e subQ (sl e.succ) hrj).trans (by omega)),
        Eq.mpr (congrArg (MultiBCState.PayloadsBounded 1)
          (Function.update_of_ne (Fin.succ_ne_zero e).symm sj' slf)) hsl⟩

private theorem protocolOfBC_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (q : (Fin n × MultiHComInput n) ⊕ MultiHComBCRealQ n)
    (st : MultiHComBCWordState n)
    (sl : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State)
    (hsl : (sl 0).PayloadsBounded 1)
    (y : execSpec n (MultiHComInput n) (MultiHComOutput n)
        (MultiHComBCRealQ n) (MultiHComBCRealR n) q ×
      (multiHComWordProtocolOfBC n cap κ C).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle q).run (st, sl)))) :
    ((WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).reply q y.1).length ≤
        2 * ((WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).request
          q).length + bcReplyConst n ∧
      (y.2.2 0).PayloadsBounded 1 := by
  let P := multiHComWordProtocolOfBC n cap κ C
  have hparty (i : Fin n) (x : MultiHComInput n) :
      (P.handle (.inl (i, x))).run (st, sl) =
        pure (if i ∈ C then (none, (st, sl))
          else (((st.party i).stepInput (cap κ) i x).1,
            (⟨Function.update st.party i ((st.party i).stepInput (cap κ) i x).2, st.view⟩,
              sl))) := by
    dsimp only [P, multiHComWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
      pkgMultiHybridWrap, multiHComHybridWordOfBC, Machine.comp, StateT.run]
    split_ifs <;> rfl
  have hySub := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, hi, ↓reduceIte] at hySub
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hySub
      exact ⟨Nat.zero_le _, hsl⟩
    · obtain rfl := eq_of_mem_support_of_eq_pure
        ((hparty i x).trans (congrArg pure (ite_eq_right hi))) hySub
      exact ⟨(multiHComWordProtocol_party_reply_le (cap κ) i x (st.party i) (.inr rfl)).trans
        (Nat.add_le_add_left (Nat.le_add_left_of_le (by decide : 4 ≤ 28)) _), hsl⟩
  · by_cases hi : i ∈ C <;> simp only [corruptRouter, routeNet, hi, ↓reduceIte] at hySub
    · obtain ⟨z, hz, rfl⟩ := mem_support_of_eq_map
        (StateT.run_map (Sum.inl : Option (MultiHComOutput n) → MultiHComBCRealR n)
          (P.handle (.inl (i, x))) (st, sl)) hySub
      obtain rfl := eq_of_mem_support_of_eq_pure
        ((hparty i x).trans (congrArg pure (ite_eq_left hi))) hz
      exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 28)), hsl⟩
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hySub
      exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 28)), hsl⟩
  · obtain ⟨⟨r₀, st', sl'⟩, hr₀, rfl⟩ := (mem_support_lowerWith_map_iff WordInterface.empty lim
      (StateT.run_map (Sum.inr : MultiHComBCCompNetR n → MultiHComBCRealR n)
        (P.handle (.inr bq)) (st, sl))).mp hy
    obtain ⟨hlen, hs'⟩ := protocolOfBC_net_step_le cap κ C lim bq st sl hsl hr₀
    exact ⟨hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _), hs'⟩

/-- Real-side `Computational.ExecCap` for `multiHComWordProtocolOfBC n cap` (over explicit ideal
`fMultiBCWord` slot `0` and pairwise `fHCom2Word` slots, retaining `C.Nonempty`-gated synchronous
abort (`MultiHComHybridWordState.setAbortAll`): for every strict-PPT `AdversaryRequestCostBounded`
adversary `A` (requiring neither `SteadyAdversaryAdmissible` nor a call-count bound), every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (no
strict-PPT assumption on `Z`), every static corruption set `C`, and every capacity schedule
`cap : ℕ → ℕ` (no computability or growth assumption on `cap`), the untruncated real execution
carries full `Computational.ExecCap` (`#10521`, `#1212`). -/
theorem execCap_multiHComWordProtocolOfBC_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBCCompNetPort n) control
      (multiHComWordProtocolOfBC n cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨B, hB, hZ'⟩ := hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
    (multiHComBCRealNetPort n) control hcostA C Z hcost
  have _ : ComputableInPolyTime (fun _ : EnvParam => bcReplyConst n) encEnvParam encUnary :=
    .const _
  refine ⟨fun e => 2 * B (e.secParam, e.aux) + bcReplyConst n, by realize_ppt,
    fun e _ oracle sO ⟨st₀, sl₀⟩ hs₀ => ?_⟩
  supp_cases hs₀ [corruptRouter, multiHComWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
    pkgMultiHybridWrap, hetSessionRouter, SSP.parFinDep, Machine.comp, multiHComHybridWordOfBC,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨sl', hsl', heq⟩
  have h0 : (sl' 0 : MultiBCState n) ∈ (ProbComp.eval (pure (MultiBCState.init
      (multiHComBCCap n cap e.secParam) 1 C))).support :=
    (ProbComp.mem_support_pi_iff _ sl').mp hsl' 0
  rw [ProbComp.eval_pure] at h0
  have h0eq : (sl' 0 : MultiBCState n) = MultiBCState.init (multiHComBCCap n cap e.secParam) 1 C :=
    (PMF.mem_support_pure_iff _ (sl' 0 : MultiBCState n)).mp h0
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  refine repliesFitOn_of_cost_inv (m := corruptRouter C (multiHComWordProtocolOfBC n cap
      e.secParam C)) (fun s => (s.2 0).PayloadsBounded 1)
    (fun q ⟨st, sl⟩ y hs hq hy => ?_) oracle (absorbAdversary C A Z e.secParam e.aux)
    (hZ' e.secParam e.aux) _
    (Eq.mpr (congrArg (MultiBCState.PayloadsBounded 1) h0eq) (.init le_rfl C)) sO
  obtain ⟨hlen, hs'⟩ := protocolOfBC_step_le cap e.secParam C e.replyBound q st sl hs y hy
  exact ⟨hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hq)) _), hs'⟩

/-! ### 4. Emulation into the execution-capped target -/

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, and polynomial-time unary environment `requestCost` bound
`#10521`; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): `multiHComSimWordOfBC n cap` simulates `dummyAdversary` for every static corruption
set and carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol`
(`#10521`). No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComWordOfBC_execCut_dummy_witness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComBCRealNetPort n)
      (multiHComWordOfBCExecCutSource n (multiHComBCRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComBCRealNetPort n))
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n))
      (multiHComSimWordOfBC n cap) where
  eligible := ⟨multiHComSimWordOfBC_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost n cap C Z hZ.2⟩
  close C Z hZ := (multiHComOfBCDummyWitness_of_syncAbort n hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, `SteadyAdversaryAdmissible` `#5293`, and polynomial-time
unary environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): `compSim (multiHComSimWordOfBC n cap) A`
simulates every `multiHComWordOfBCExecCutSource`-eligible adversary `A` for every static corruption
set and carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol`
(`#10521`). -/
theorem multiHComWordOfBC_execCut_admissible_witness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : (multiHComWordOfBCExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComWordOfBCExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWordOfBC n cap) A) where
  eligible := ⟨isPPT_compSim_multiHComSimWordOfBC n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComSimWordOfBC n hcap hA.2)
    ((adversaryRequestCostBounded_multiHComSimWordOfBC n cap).compSim hA.2.requestCostBounded)
    C Z hZ.2⟩
  close C Z hZ :=
    (multiHComOfBCWitness_of_syncAbort n hcap hcapPoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`, `SteadyAdversaryAdmissible` `#5293`, and polynomial-time
unary environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fMultiHComWord n cap).toProtocol` by `multiHComWordProtocolOfBC n cap` into
`multiHComExecCutTarget`, for every constant `n ≥ 1`, every static corruption set, every control
port, and every polynomially bounded, polynomial-time computable (`encUnary` to binary `encNat`)
`cap`. In contrast to `multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComWordOfBCExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfBC_execCut_admissible_witness_of_syncAbort n hcap hcapPoly control hA⟩

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound, one
uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal
execution of `(fMultiHComWord n cap).toProtocol` with `compSim (multiHComSimWordOfBC n cap) A`
(`#10521`, `#1212`; word-port model, not ITM UC [Canetti2020]). Neither `SteadyAdversaryAdmissible`,
nor a call-count bound, nor `PolynomiallyBounded cap` is required: `A` is absorbed into `Z` via
`exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable`. -/
theorem isPPT_ideal_exec_multiHComWordOfBC_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWordOfBC n cap) A) C Z κ z) := by
  have hcaps := execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost n cap C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComBCRealNetPort n)
      control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (multiHComSimWordOfBC_isPPT n hcap)
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound, one
uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real
execution of `multiHComWordProtocolOfBC n cap` (over explicit ideal `fMultiBCWord` slot `0` and
pairwise `fHCom2Word` slots, retaining `C.Nonempty`-gated synchronous abort
`MultiHComHybridWordState.setAbortAll`) with `A` (`#10521`, `#1212`; word-port model, not ITM UC
[Canetti2020]). Neither `SteadyAdversaryAdmissible`, nor a call-count bound, nor
`PolynomiallyBounded cap` is required. -/
theorem isPPT_real_exec_multiHComWordOfBC_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC n cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfBC_of_cost n cap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfBC_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
