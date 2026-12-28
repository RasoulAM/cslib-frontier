/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Dolev–Strong

`AuthGMWMultiParty.MultiHComWordOfDolevStrong` emulates `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap`, whose only ideal subroutines are the synchronous
signature functionality `DolevStrong.fMultiSyncSigWord` (inside the Dolev–Strong slot `0`) and the
pairwise `fHCom2Word` sessions (slots `e.succ`), with no ideal broadcast. Its target
`multiHComTarget` imposes no `Computational.ExecCap` on the untruncated ideal execution (#10521).
This module restates the emulation into the existing `Computational.Profile.execCut` target
`multiHComExecCutTarget` and shows that both untruncated executions have uniform strict-PPT output
laws (#1212). Protocol, simulators, and statistical error are unchanged: only the environments
accepted by the source and the obligations on the ideal side differ.

## Where the caps come from

* **Environment.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile therefore asks for `HasPolyRequestCost`, a condition on the
  environment alone.
* **Ideal `ExecCap`.** `fMultiHComWord n cap` echoes queried slot indices and index lists, so
  `execCap_fMultiHComWord_of_cost` needs a strict-PPT simulator that is
  `AdversaryRequestCostBounded`. For `multiHComWordSimOfDolevStrong n t cap` both follow from
  `steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong` and
  `multiHComWordSimOfDolevStrong_isPPT`; for `compSim (multiHComWordSimOfDolevStrong n t cap) A`
  the request-cost bound comes from `SteadyAdversaryAdmissible.compSim`.
* **Real `ExecCap`.** `execCap_multiHComWordProtocolOfDolevStrong_of_cost` holds for every
  `cap : ℕ → ℕ` (with no computability or growth assumption) and every strict-PPT
  `AdversaryRequestCostBounded` adversary (without `SteadyAdversaryAdmissible`). It transports the
  request-cost bound through the adversary with `hasPolyRequestCost_absorbAdversary`, bounds party
  replies via `multiHComWordProtocol_reply_le` and pairwise `fHCom2Word` replies via
  `length_encHCom2WordState_reply_stepInput_le` and
  `length_encHCom2WordState_reply_stepBackdoor_le`, bounds outer-handler subroutine request cost
  via `isCostBounded_multiHComBCNetHandle`, `computable_multiHComHybridWordOfBCBudget`, and
  `Machine.runFrom_cost_bounds`, and tracks the Dolev–Strong slot-`0` state via the
  capacity-independent linear potential `DolevStrong.multiDSWordStep_exists_pot_le`.
* **Output laws.** `isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost` and
  `isPPT_real_exec_multiHComWordOfDolevStrong_of_cost` add `ComputableInPolyTime cap encUnary
  encNat` and strict PPT of the environment to the hypotheses of the real `ExecCap`. On the ideal
  side the adversary is absorbed into the environment, so that
  `compSim (multiHComWordSimOfDolevStrong n t cap) A` itself need not be strict PPT.

The caps and output laws hold for every threshold `t` and every static corruption set `C`. The
condition `C.card ≤ t ∨ C = Finset.univ` is used only for closeness.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
remaining restrictions are:

* **Synchronous abort (#1212):** `MultiHComNetQ.abort` aborts all honest parties at once through
  `MultiHComHybridWordState.setAbortAll` when `C.Nonempty` (no-op when `C = ∅`). The suffix
  `_of_syncAbort` marks the witnesses and emulation theorems that depend on it.
* **Hybrid model (#1212):** `DolevStrong.fMultiSyncSigWord` and the pairwise
  `fHCom2Word (multiHComPairCap n cap)` sessions are local ideal functionalities, including their
  sender-identity guards. They are not realized here from signatures, a public-key infrastructure,
  bit OT, or point-to-point channels.
* **Corruption threshold:** closeness needs `C.card ≤ t ∨ C = Finset.univ`, marked by the suffix
  `_of_card_le`. At `t = n - 1` this covers every `C` by `DolevStrong.card_le_pred_or_eq_univ`.
* **Adversaries (#5293):** the emulation theorems require `SteadyAdversaryAdmissible`, as in
  `multiHComOfDolevStrongThresholdSource`.
* **Environments (#10521):** the request-cost bound holds on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments.
* **Parameters:** `n ≥ 1` and `t` are constants, not functions of `κ`, and the strict-PPT bounds are
  exponential in `n * (t + 2)` (`DolevStrong.dsGrowthConst`), because the protocol omits the
  two-value relay cap of [DolevStrong1983], §4, Theorem 3. The real-side execution cap
  `execCap_multiHComWordProtocolOfDolevStrong_of_cost` holds for every `cap : ℕ → ℕ`; the emulation
  theorems and output laws require `cap` to be computable in polynomial time from unary `κ` to
  binary `cap κ`, and only the asymptotic closeness statements also need `PolynomiallyBounded cap`.
* **Auxiliary input:** closeness is over uniform strict-PPT samplers, not non-uniform advice.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComOfDolevStrongExecCutThresholdSource`: `multiHComOfDolevStrongThresholdSource` with a
  polynomial-time bound on the request cost of the environment.
* `multiHComOfDolevStrongExecCutThresholdRuntimeSource`: `Computational.RuntimeBudget`-indexed form
  of the source (pairing with `multiHComExecCutTarget` and `multiHComExecCutRuntimeTarget` from
  `AuthGMWMultiParty.MultiHComExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `execCap_multiHComWordProtocolOfDolevStrong_of_cost`: real-side execution cap for arbitrary
  `cap : ℕ → ℕ` (the ideal side reuses `execCap_fMultiHComWord_of_cost` from
  `AuthGMWMultiParty.MultiHComExecCut`).
* `multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_execCut_concreteEmulates_of_syncAbort_of_card_le`: concrete witness
  and emulation into the execution-capped target, with error
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `multiHComWordOfDolevStrong_execCut_dummy_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le`: asymptotic
  witnesses and emulation into the execution-capped target.
* `isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost`,
  `isPPT_real_exec_multiHComWordOfDolevStrong_of_cost`: strict-PPT output laws of the untruncated
  ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ProbOracleComp (lowerWith_map mem_support_of_mem)
open scoped NNReal

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `multiHComOfDolevStrongThresholdSource n t control`
restricted to environments with `HasPolyRequestCost`, that is, whose total
`WordInterface.requestCost` is at most a polynomial-time computable function of `(1^κ, z)`, whatever
replies they receive (#10521). The added condition mentions neither the adversary, the simulator,
the protocol, nor the corruption set. -/
@[expose] noncomputable def multiHComOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R :=
  (multiHComOfDolevStrongThresholdSource n t control).andTester fun _ _ Z =>
    HasPolyRequestCost (multiHComPartyPort n) control Z

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of
`multiHComOfDolevStrongExecCutThresholdSource` with reply-cap floor `0`. -/
@[expose] noncomputable def multiHComOfDolevStrongExecCutThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfDolevStrongExecCutThresholdSource n t control) (fun _ => 0)

/-! ### Execution caps -/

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
  SSP.parFinDep fun j => corruptRouter C (multiHComOfDolevStrongSubFamily n t cap j κ C)

private abbrev ofDSBound (n G K L : ℕ) : ℕ :=
  (G + 2) * (L + 1) + (G * K * K + 2 * (pairCount n + 1) + 22)

private theorem subRouter_step_le {n t G : ℕ} [NeZero n]
    {pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ}
    (hG : 1 ≤ G) (hpot : DSStepPot n t G pot) (cap : ℕ → ℕ) (κ lim : ℕ) (C : Finset (Fin n))
    (q : (j : Fin (pairCount n + 1)) ×
      ((Fin n × MultiHComBCSubIn n j) ⊕
        RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfDolevStrongSubBackQ n j)))
    (s : (ofDSRouter n t cap κ C).State)
    {y : hetSessionSpec n (MultiHComBCSubIn n) (MultiHComBCSubOut n)
        (fun j => RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfDolevStrongSubBackQ n j))
        (fun j => RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfDolevStrongSubBackR n j)) q ×
      (ofDSRouter n t cap κ C).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((ofDSRouter n t cap κ C).handle q).run s))) :
    let iJ := SSP.depSessionInterface fun j =>
      WordInterface.exec (multiHComBCSubPartyPort n j) (multiHComOfDolevStrongSubNetPort n j)
    (iJ.reply q y.1).length ≤ pot C (s 0) + (G + 2) * ((iJ.request q).length + 1) + 8 ∧
      pot C (y.2 0) ≤ pot C (s 0) + G * ((iJ.request q).length + 1) := by
  rcases q with ⟨j, sq⟩
  rw [SSP.parFinDep_handle, ProbOracleComp.lowerWith_map] at hy
  supp_cases hy with ⟨⟨r, sj'⟩, hz, rfl⟩
  cases j using Fin.cases with
  | zero =>
    have h := routeCorrupt_step_bounds
      (DolevStrong.multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap κ C) C
      WordInterface.empty lim (multiBCPartyPort n) (DolevStrong.multiDSFullNetPort n) (pot C)
      (fun L => G * (L + 1)) (fun _ => by nlinarith) (Nat.zero_le _) hz
      (fun i x _ _ _ h0 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        exact hpot _ _ C (.inl (i, x)) (s 0))
      (fun nq _ _ _ h0 => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        exact hpot _ _ C (.inr nq) (s 0))
    refine ⟨h.1.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right G 2)) _).trans
      (Nat.le_add_right _ 8)), ?_⟩
    simp only [Function.update, ↓reduceDIte]
    exact h.2
  | succ e =>
    have h := routeCorrupt_step_bounds (multiHComPairSubsWord n cap e κ C) C WordInterface.empty
      lim (hcomIn.party (n := n)) hcom2BackPort (fun _ => 0) (fun L => 2 * L + 8)
      (fun _ => by omega) (Nat.zero_le _) hz (fun i x _ _ _ h0 => ⟨?_, Nat.zero_le _⟩)
      (fun bq _ _ _ h0 => ⟨?_, Nat.zero_le _⟩)
    · let L := ((WordInterface.protocol (hcomIn.party (n := n))
        (WordPort.sum (hcomIn.party (n := n)) hcom2BackPort)).request sq).length
      refine ⟨h.1.trans (show 0 + (2 * L + 8) ≤ pot C (s 0) + (G + 2) * (L + 1) + 8 by nlinarith),
        ?_⟩
      simp only [Function.update, (Fin.succ_ne_zero e).symm, ↓reduceDIte]
      exact Nat.le_add_right _ _
    · dsimp only [multiHComPairSubsWord, Protocol.embedPair] at h0
      cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none =>
        simp only [hpi] at h0
        obtain ⟨rfl, _⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        exact Nat.zero_le _
      | some role =>
        simp only [hpi] at h0
        obtain ⟨rfl, _⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
        have hx : (encHComInput x).length ≤
            (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length := by enc_len
        exact (length_encHCom2WordState_reply_stepInput_le role x (s e.succ)).trans (by
          change _ ≤ 0 + (2 * (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length + 8)
          omega)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure h0)
      exact (length_encHCom2WordState_reply_stepBackdoor_le bq (s e.succ)).trans
        (Nat.le_add_left _ _)

private theorem party_step_reply_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ lim : ℕ)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (x : MultiHComInput n)
    (p : Fin n → MultiHComPartyWordState n)
    (s2 : (e : Fin (pairCount n)) → (multiHComPairSubsWord n cap e κ C).State) :
    ((multiHComPartyPort n).reply ((p i).stepInput (cap κ) i x).1).length ≤
      2 * ((multiHComPartyPort n).query (i, x)).length + 2 * (pairCount n + 1) + 20 :=
  multiHComWordProtocol_reply_le cap κ C lim (.inl (i, x)) ({ party := p }, s2)
    (((p i).stepInput (cap κ) i x).1,
      ({ party := Function.update p i ((p i).stepInput (cap κ) i x).2 }, s2)) (by
      dsimp only [corruptRouter, routeCorrupt, multiHComWordProtocol, composeFamily,
        pkgComposeHetFamily, pkgMultiHybridWrap, multiHComHybridWord, liftHetMultiParty,
        Machine.comp, StateT.run, MultiHComHybridWordState.updParty]
      simp only [hi, ↓reduceIte]
      exact Set.mem_singleton _)

private theorem ofDS_step_bounds {n t G K B : ℕ} [NeZero n]
    {pot : Finset (Fin n) → DolevStrong.MultiDSWordState n → ℕ}
    (hG : 1 ≤ G) (hpot : DSStepPot n t G pot) {cap : ℕ → ℕ} {κ lim : ℕ} {C : Finset (Fin n)}
    (hK : ∀ nq : MultiHComBCNetQ n, ((multiHComBCNetPort n).query nq).length ≤ B →
      multiHComBCNetCost κ nq ≤ K)
    {q : (Fin n × MultiHComInput n) ⊕ MultiHComOfDolevStrongRealQ n}
    {s1 : (multiHComHybridWordOfBC n cap κ C).State} {s2 : (ofDSRouter n t cap κ C).State}
    {y : protocolSpec n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n) q ×
      (multiHComWordProtocolOfDolevStrong n t cap κ C).State}
    (hq : ((WordInterface.exec (multiHComPartyPort n)
      (multiHComOfDolevStrongRealNetPort n)).request q).length ≤ B)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C (multiHComWordProtocolOfDolevStrong n t cap κ C)).handle q).run
        (s1, s2)))) :
    let iE := WordInterface.exec (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n)
    (iE.reply q y.1).length ≤ pot C (s2 0) + ofDSBound n G K (iE.request q).length ∧
      pot C (y.2.2 0) ≤ pot C (s2 0) + ofDSBound n G K (iE.request q).length := by
  refine routeCorrupt_step_bounds (multiHComWordProtocolOfDolevStrong n t cap κ C) C _ lim
    (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n) (fun st => pot C (st.2 0))
    (ofDSBound n G K) (fun _ => ?_) (Nat.zero_le _) hy (fun i x _ _ _ hr => ?_)
    (fun bq hqb _ _ hr => ?_) <;> dsimp only [ofDSBound]
  · nlinarith
  · dsimp only [multiHComWordProtocolOfDolevStrong, composeHetFamily, pkgComposeHetFamily,
      pkgMultiHybridWrap, multiHComHybridWordOfBC, liftHetMultiParty, Machine.comp,
      StateT.run] at hr
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hr <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    · exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    · have h2 := Nat.mul_le_mul_right (((multiHComPartyPort n).query (i, x)).length + 1)
        (Nat.le_add_left 2 G)
      exact ⟨(party_step_reply_le cap κ lim hi x s1.party fun e => s2 e.succ).trans (by omega),
        Nat.le_add_right _ _⟩
  · subst hqb
    rcases bq with nq | ⟨j, sq⟩ <;> dsimp only [multiHComWordProtocolOfDolevStrong,
      composeHetFamily, pkgComposeHetFamily, pkgMultiHybridWrap, Machine.comp, hetSessionRouter,
      hetReplyPkg, protocolSpec, Sum.elim_inr] at hr
    · simp only [StateT.run_map, liftHetMultiParty_map] at hr
      dsimp only [StateT.run] at hr
      rw [Machine.runFrom_map, Functor.map_map, lowerWith_map] at hr
      supp_cases hr with ⟨⟨⟨r0, _⟩, s2'⟩, hs2, rfl, rfl⟩
      have hrl : (false :: encMultiHComNetR r0).length ≤ 6 := by
        rcases r0 with _ | (_ | (_ | _)) <;> decide
      have hcost := hK nq (Nat.le_of_succ_le (Nat.le_of_succ_le hq))
      have hGK := Nat.add_le_add_left (Nat.mul_le_mul_left (G * K) hcost) (pot C (s2 0))
      have hp := (Machine.runFrom_cost_bounds (fun st : (ofDSRouter n t cap κ C).State =>
          pot C (st 0)) (fun q' st _ hst hq' hy' =>
          let ⟨h1, h2⟩ := subRouter_step_le hG hpot cap κ lim C q' st hy'
          ⟨h1.trans (Nat.add_le_add_right (Nat.add_le_add hst (Nat.mul_le_mul_left _ hq')) 8),
            h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left G hq') _)⟩)
        _ hcost (isCostBounded_liftHetMultiParty _ _
          (isCostBounded_multiHComBCNetHandle κ _ C nq s1)) s2 hGK _ hs2).2
      exact ⟨hrl.trans (by omega), hp.trans (hGK.trans (by omega))⟩
    · simp only [StateT.run, StateT.lift, bind_pure_comp, Functor.map_map] at hr
      rw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map, lowerWith_map] at hr
      supp_cases hr with ⟨⟨r1, s2'⟩, hr1, rfl, rfl⟩
      obtain ⟨hr0, hp0⟩ := subRouter_step_le hG hpot cap κ lim C ⟨j, .inr sq⟩ s2 hr1
      have hlen (w : List Bool) : (true :: encProd (encFinite _) encBits (j, w)).length =
          2 * (encFinite _ j).length + w.length + 2 := by enc_len
      have hj := (length_encFinite_lt j).trans_eq (Nat.card_fin _)
      have hsq : ((multiHComOfDolevStrongSubNetPort n j).query sq).length + 1 ≤
          ((multiHComOfDolevStrongCompNetPort n).query (.sub j sq)).length + 1 :=
        Nat.succ_le_succ ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ 2).trans (hlen _).ge))
      have h1 := hr0.trans (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 2) hsq) _) 8)
      have h2 := Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_add_right G 2) hsq) (pot C (s2 0))
      exact ⟨((hlen _).le.trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) 2)).trans
        (by omega), hp0.trans (h2.trans (by omega))⟩

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `multiHComWordProtocolOfDolevStrong n t cap`
carries the full `Computational.ExecCap` (#10521), for every threshold `t`, every `cap : ℕ → ℕ` (no
computability or growth assumption on `cap` is required), and every corruption set.
`SteadyAdversaryAdmissible` is not required. -/
theorem execCap_multiHComWordProtocolOfDolevStrong_of_cost (n t : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n) control
      (multiHComWordProtocolOfDolevStrong n t cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary _ _ control hcostA C Z hcost
  obtain ⟨G, pot, hG, hpot0, hpot⟩ := DolevStrong.multiDSWordStep_exists_pot_le n t
  obtain ⟨cB, dB, hBud⟩ := (computable_multiHComHybridWordOfBCBudget n).polyBounded_length.exists_le
  let K (e : EnvParam) := cB * (4 * e.secParam + 2 * Nat.card (Finset (Fin n)) +
    B (e.secParam, e.aux) + 6) ^ dB
  let M (e : EnvParam) := ofDSBound n G (K e) (B (e.secParam, e.aux))
  refine ⟨fun e => B (e.secParam, e.aux) * M e, by realize_ppt [M, K, ofDSBound],
    fun e _ oracle sO s₀ hs₀ => ?_⟩
  let B₀ := B (e.secParam, e.aux)
  have hK (nq) (hnq : ((multiHComBCNetPort n).query nq).length ≤ B₀) :
      multiHComBCNetCost e.secParam nq ≤ K e := by
    have hb := hBud (⟨e.secParam, 0, C⟩, (multiHComBCNetPort n).query nq)
    rw [encUnary_apply, List.length_replicate, multiHComHybridWordOfBCBudget,
      Decoder.decode_enc] at hb
    have _ := length_encFinite_lt C
    exact hb.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left
      (by enc_len [encPPTParam_apply, encPPTParamFields]) dB))
  have hs0 : s₀.2 0 = [] := by
    change s₀ ∈ (ProbComp.eval ((pure ([] : DolevStrong.MultiDSWordState n) >>= fun a =>
      Fin.cons a <$> OracleComp.pi _) >>= fun s2 => pure ({}, s2))).support at hs₀
    simp only [pure_bind, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure] at hs₀
    supp_cases hs₀ with ⟨_, _, rfl⟩
    rfl
  let iE := WordInterface.exec (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n)
  let P := corruptRouter C (multiHComWordProtocolOfDolevStrong n t cap e.secParam C)
  suffices ∀ {k prog}, OracleComp.IsCostBounded iE.requestCost prog k → ∀ {s : P.State} {sO},
      k ≤ B₀ → pot C (s.2 0) + k * M e ≤ B₀ * M e →
      RepliesFitOn P _ iE e.replyBound (B₀ * M e) oracle (prog : ProbOracleComp _ Bool) s sO from
    this (hZ e.secParam e.aux) le_rfl (by rw [hs0, hpot0, Nat.zero_add])
  intro k prog hk
  induction hk with
  | pure a _ => exact fun _ _ => .pure a _ _
  | liftBind op cont k _ ih =>
    rintro s sO hkB hsz
    rcases op with _ | q
    · exact .coin fun a => ih a hkB hsz
    · have hq : (iE.request q).length ≤ B₀ := Nat.le_of_succ_le ((Nat.le_add_left _ k).trans hkB)
      have hkm : k * M e + M e ≤ (k + iE.requestCost (.inr q)) * M e := Nat.succ_mul k (M e) ▸
        Nat.mul_le_mul_right (M e) (Nat.add_le_add_left (Nat.le_add_left 1 _) k)
      have hm : ofDSBound n G (K e) (iE.request q).length ≤ M e :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq 1)) _
      have hst {y sO'} (hx : (y, sO') ∈ (ProbOracleComp.runWith oracle _ sO).support) :=
        ofDS_step_bounds hG hpot hK (cap := cap) (lim := e.replyBound) (C := C)
          (s1 := s.1) (s2 := s.2) hq (mem_support_of_mem oracle hx)
      exact .query (fun ⟨_, _⟩ hx => (hst hx).1.trans ((Nat.add_le_add_left hm _).trans (by omega)))
        (fun ⟨_, _⟩ hx => ih _ ((Nat.le_add_right _ _).trans hkB)
          ((Nat.add_le_add_right ((hst hx).2.trans (Nat.add_le_add_left hm _)) _).trans (by omega)))

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]): concrete witness that
`compSim (multiHComWordSimOfDolevStrong n t cap) A` simulates every eligible `A` with the full
`Computational.ExecCap` against `fMultiHComWord n cap` (#10521), the same runtime budget, and error
`((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. `PolynomiallyBounded cap` is not required. -/
theorem multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfDolevStrong n t hcap hA.2, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComWordSimOfDolevStrong n t hcap hA.2)
    (hA.2.compSim
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t hcap)).requestCostBounded
    C Z h.1.2, h.2⟩
  bound κ b C Z draw h :=
    (multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le n t hcap control hA).bound
      κ b C Z draw ⟨h.1.1, h.2⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): concrete emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap` into the execution-capped target (#10521), with the
same runtime budget and error `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
`PolynomiallyBounded cap` is not required. -/
theorem multiHComWordOfDolevStrong_execCut_concreteEmulates_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfDolevStrongExecCutThresholdRuntimeSource n t control)
      (multiHComExecCutRuntimeTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap
      control hA⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`; not
ITM UC [Canetti2020]): `multiHComWordSimOfDolevStrong n t cap` simulates `dummyAdversary` and
carries the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrong_execCut_dummy_witness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n)
      (multiHComOfDolevStrongExecCutThresholdSource n t (multiHComOfDolevStrongRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComOfDolevStrongRealNetPort n))
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
      (multiHComWordSimOfDolevStrong n t cap) where
  eligible := ⟨multiHComWordSimOfDolevStrong_isPPT n t hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1,
    execCap_fMultiHComWord_of_cost n cap (multiHComWordSimOfDolevStrong_isPPT n t hcap)
      (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t hcap).requestCostBounded
      C Z hZ.2.2⟩
  close C Z hZ := (multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le n t hcap
    hcapPoly).close C Z ⟨hZ.1, hZ.2.1⟩

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ` and
`SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComWordSimOfDolevStrong n t cap) A` simulates every eligible adversary `A` and
carries the full `Computational.ExecCap` against `fMultiHComWord n cap` (#10521). -/
theorem multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfDolevStrongExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfDolevStrong n t cap) A) :=
  (multiHComWordOfDolevStrong_execCut_concreteWitness_of_syncAbort_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_multiHCom_global_err n hcapPoly

/-- Synchronous-abort step of `#1212` over ideal `DolevStrong.fMultiSyncSigWord` and pairwise
`fHCom2Word` (restrictions as in the module docstring; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocolOfDolevStrong n t cap` into the execution-capped target, for all constants
`n ≥ 1` and `t`, corruption sets with `C.card ≤ t ∨ C = Finset.univ`, and every polynomially
bounded, polynomial-time computable `cap`. In contrast to
`multiHComWordOfDolevStrong_emulatesOn_fMultiHComWord_admissible_of_syncAbort_of_card_le`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncAbort_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfDolevStrongExecCutThresholdSource n t control)
      (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfDolevStrong_execCut_admissible_witness_of_syncAbort_of_card_le n t hcap
      hcapPoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComWordSimOfDolevStrong n t cap) A` (#10521), for every threshold `t` and every
corruption set. Neither `SteadyAdversaryAdmissible` nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_ideal_exec_multiHComWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fMultiHComWord n cap).toProtocol
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) C Z κ z) := by
  have hcaps := execCap_fMultiHComWord_of_cost n cap
    (multiHComWordSimOfDolevStrong_isPPT n t hcap)
    (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong n t hcap).requestCostBounded C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
      (multiHComOfDolevStrongRealNetPort n) control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (multiHComWordSimOfDolevStrong_isPPT n t hcap)
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and a strict-PPT environment of
polynomially bounded request cost, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocolOfDolevStrong n t cap` with
`A` (#10521), for every threshold `t` and every corruption set. Neither `SteadyAdversaryAdmissible`
nor `PolynomiallyBounded cap` is required. -/
theorem isPPT_real_exec_multiHComWordOfDolevStrong_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : A.IsPPT (multiHComOfDolevStrongRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComOfDolevStrongRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : HasPolyRequestCost (multiHComPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfDolevStrong n t cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfDolevStrong_of_cost n t cap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfDolevStrong_isPPT n t hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
