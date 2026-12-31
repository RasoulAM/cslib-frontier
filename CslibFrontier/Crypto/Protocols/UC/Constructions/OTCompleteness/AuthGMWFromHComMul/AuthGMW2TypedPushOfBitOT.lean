/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOTExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `authGMW2WordProtocolOfBitOT`

Transfers `authGMW2WordProtocolOfBitOT cap` over `fot Bool` (incl. `(fot Bool).embedPair 1 0 _`
in `hCom2BitOTWordProtocol`) and its realization of `fAuthGMWWord 2 cap`
(`AuthGMW2WordOfBitOT.lean`, `AuthGMW2WordOfBitOTExecCut.lean`) into `ucTypedPushSystem`.

## Model and scope

Original intermediate step (not `Computational.Realizes` or
`Computational.BoundedEmulation`), zero hardness assumptions; `_of_syncBarrier` inherits:
* **Pull-bridge only:** wraps pull components in `ucTypedPushSystem`; native
  `PushComponent`/`EnvComponent`, adaptive corruptions, and ITM UC [Canetti2020] are out of scope.
* **Synchronous-barrier stand-ins:** two parties, one session, static `C : Finset (Fin 2)`,
  `fot Bool` alone (no OT reversal), inline authenticated channels, adversary-supplied challenge
  bit lists, monolithic `AGMWNetQ.finalizeWire`, and `Finset.Nonempty`-gated `AGMWNetQ.abort`.
* **External-query budgets and pre-state sharpness:** `authGMW2WordSimOfBitOT` makes `0` external
  queries on every nested subroutine activation (without unfolding `hComMulWordSimOfBitOT`) and at
  most `authGMW2WordSimOfBitOTExtBound C` per activation (`0` univ, `1` empty, `3` singleton),
  independent of `κ`/`cap`. For `0 < cap κ`, `1` and `3` are refuted over arbitrary pre-states
  (`startWire` at `∅`; explicit `sendOpen` pre-state at singleton `C`, reachability from `init`
  not claimed). At `cap κ = 0`, wire guards `decide (w < 0)` fail (`0` at `∅`, `≤ 1` on `.abort`
  at singleton `C`). Sampling-call `Machine.IsBounded` is omitted (no public lower-sim lemma).
* **Pointwise bounds:** arbitrary `A`, `Z` at fuels `ucPullBridgeFuel bZ tA` and
  `ucPullBridgeFuel bZ (tA * authGMW2WordSimOfBitOTExtBound C)`: `authGMW2OfBitOTTotalErr cap κ
  (max tA 1 * bZ)` at `C = {1}` (coins uncharged), `authGMW2OfBitOTErr cap κ` for `C ≠ {1}`, and
  `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ 1 ∈ C`.
* **Profiles and strict PPT:** `callSource`, `source`, and `execCut` transfers require
  `ComputableInPolyTime cap encUnary encUnary`, `SteadyAdversaryAdmissible`, uniform
  strict-PPT samplers, and (for `execCut`) uniform poly-time unary `WordInterface.requestCost`
  bounds over all reply sequences. `{tA}`/`hAq` sit strictly inside `Computational.Close`, never
  gating `Tests`; `ExecCap` is pull-model, and steadiness-free `IsPPT encBool` laws transfer by
  distribution equality.
* **Asymmetric fuel thresholds (timeouts, not attacks):** `C = univ` on `pushProbeEnv q` has
  ideal `2 vs 3 < real 4 vs 5`. `C = {1 - i}` (`0 < cap κ`) on 3-query `authGMW2FinalizeProbeEnv i`
  also finishes ideal before real: ideal `8 vs 9 < real 10 vs 11` (ideal stated against
  `fAuthGMW 2 cap` since `fAuthGMWWord` is not `@[expose]`; `eval_exec_fAuthGMWWord_eq` equates
  pull runs; `finalizeWire` stays a no-op without a peer `hComMul` opening).

## Main definitions and results
Defs: `authGMW2WordSimOfBitOTExtBound`, `authGMW2OfBitOTOuterQ`, `authGMW2FinalizeProbeEnv`.
Budgets/sharpness: `isQueryBounded_authGMW2WordSimOfBitOT_sub_zero`,
`isExtQueryBounded_authGMW2WordSimOfBitOT`, `not_isExtQueryBounded_authGMW2WordSimOfBitOT_*`.
Transfers: `ucTypedPush_authGMW2OfBitOT_{concrete_bound,indist,indist_of_exact}_of_syncBarrier`,
`ucTypedPush_authGMW2OfBitOT_{callSource_bound,source_witness,execCut_witness}_of_syncBarrier`,
`isPPT_{real,ideal}_exec_ucTypedPush_authGMW2OfBitOT_of_cost`.
Thresholds: `eval_run_ucTypedPush_authGMW2OfBitOT_{univ,finalize}_threshold`.
Original to this library; no cited source states them. Ref: [Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### External-query budgets, subroutine-query collapse, and pre-state sharpness -/

/-- Worst-case per-activation external-query budget of `authGMW2WordSimOfBitOT` for static
corruption set `C`: `0` for `C = Finset.univ`, `1` for `C = ∅`, and `3` for singleton `C`.
Independent of `κ` and `cap`. -/
@[expose] def authGMW2WordSimOfBitOTExtBound (C : Finset (Fin 2)) : ℕ :=
  if C = Finset.univ then 0 else if C = ∅ then 1 else 3

/-- Embed an outer `AGMWNetQ` scheduling query into the routed real-network port of
`authGMW2WordProtocolOfBitOT`. -/
@[expose] def authGMW2OfBitOTOuterQ (nq : AGMWNetQ) :
    RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ :=
  .inr (.inl nq)

private def agmwOuterCost {SQ : Type} (C : Finset (Fin 2)) :
    RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SQ) → ℕ
  | .inr (.inl _) => authGMW2WordSimOfBitOTExtBound C
  | _ => 0

private theorem isCostBounded_qAGMWIdealBack (bq : AuthGMWBackQ 2) :
    ProbOracleComp.IsQueryBounded (qAGMWIdealBack bq) 1 :=
  (ProbOracleComp.IsQueryBounded.query (spec := AGMWIdealNetSpec) (.inr bq)).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0

private theorem isCostBounded_qAGMWIdealParty (i : Fin 2) (x : AuthGMWInput 2) :
    ProbOracleComp.IsQueryBounded (qAGMWIdealParty i x) 1 :=
  (ProbOracleComp.IsQueryBounded.query (spec := AGMWIdealNetSpec) (.inl (i, x))).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0

private theorem isCostBounded_agmwSubmitCorruptVoteWord (C : Finset (Fin 2))
    (hm : HComMulWordState) (w : ℕ) (op : AuthGMWWireOp 2) :
    ProbOracleComp.IsQueryBounded (agmwSubmitCorruptVoteWord C hm w op)
      (if C = ∅ then 0 else 1) := by
  dsimp only [agmwSubmitCorruptVoteWord]
  by_cases hE : C = ∅
  · subst hE
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact .pure _ 0
  · simp only [hE, ↓reduceIte]
    split_ifs
    · exact (isCostBounded_qAGMWIdealParty 0 _).bind_pure
    · exact (isCostBounded_qAGMWIdealParty 1 _).bind_pure
    · exact .pure _ 1

private theorem isCostBounded_agmwSimNetWord (c : ℕ) (C : Finset (Fin 2)) (nq : AGMWNetQ)
    (sS : AGMWSimWordState) :
    ProbOracleComp.IsQueryBounded (agmwSimNetWord c C nq sS)
      (authGMW2WordSimOfBitOTExtBound C) := by
  have hB {n : ℕ} (hC : C = Finset.univ → n = 0) (hE : C = ∅ → n ≤ 1) (hS : n ≤ 3) :
      n ≤ authGMW2WordSimOfBitOTExtBound C := by
    dsimp only [authGMW2WordSimOfBitOTExtBound]
    split_ifs with hu he
    exacts [(hC hu).le, hE he, hS]
  have h1 (i : Fin 2) (hi : i ∉ C) : 1 ≤ authGMW2WordSimOfBitOTExtBound C :=
    hB (fun hu => absurd (hu.symm ▸ Finset.mem_univ i) hi) (fun _ => le_rfl) (by decide)
  cases nq with
  | initZero _ | finishAndShare _ _ => exact .pure _ _
  | startWire i _ _ | startOpen i _ _ =>
    dsimp only [agmwSimNetWord, agmwSimStartWireWord, agmwSimStartOpenWord]
    split_ifs with hg
    · exact (isCostBounded_qAGMWIdealBack _).bind_pure.mono (h1 i fun hm => by simp [hm] at hg)
    · exact .pure _ _
  | finalizeWire w op =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeWireWord]
    split_ifs with hg
    · exact ((isCostBounded_agmwSubmitCorruptVoteWord C sS.hm w op).bind fun _ =>
        (isCostBounded_qAGMWIdealBack _).bind_pure).mono
        (hB (fun hu => by simp [agmwSimFinalizeOkWord, hu] at hg)
          (fun he => by simp [he]) (by split_ifs <;> omega))
    · exact .pure _ _
  | sendOpen _ r =>
    dsimp only [agmwSimNetWord, agmwSimSendOpenWord]
    split_ifs with hg hr
    · exact ((isCostBounded_qAGMWIdealParty r _).bind fun _ =>
        (isCostBounded_qAGMWIdealBack _).bind fun _ =>
          (isCostBounded_qAGMWIdealParty r _).bind_pure).mono
        (hB (fun hu => absurd (hu.symm ▸ Finset.mem_univ (1 - r)) (by simp_all))
          (fun he => (Finset.notMem_empty r (he ▸ hr)).elim) le_rfl)
    · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le _)
    · exact .pure _ _
  | finalizeOpen _ r =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord]
    split_ifs with hg hc
    · rw [bind_assoc]
      exact ((isCostBounded_qAGMWIdealParty (1 - r) _).bind fun _ =>
        (isCostBounded_qAGMWIdealBack _).bind_pure).mono
        (hB (fun hu => absurd (hu.symm ▸ Finset.mem_univ r) (by simp_all))
          (fun he => (Finset.notMem_empty _ (he ▸ hc)).elim) (by decide))
    · rw [pure_bind]
      exact (isCostBounded_qAGMWIdealBack _).bind_pure.mono (h1 r fun hm => by simp [hm] at hg)
    · exact .pure _ _
  | abort =>
    dsimp only [agmwSimNetWord, agmwSimAbortWord]
    split_ifs with hor hand
    · exact .pure _ _
    · exact (isCostBounded_qAGMWIdealBack _).bind_pure.mono
        (hB (fun hu => absurd ⟨hu.symm ▸ Finset.mem_univ 0, hu.symm ▸ Finset.mem_univ 1⟩ hand)
          (fun he => by simp [he] at hor) (by decide))
    · exact .pure _ _

private theorem isCostBounded_authGMW2SimWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) (sS : AGMWSimWordState) :
    ProbOracleComp.IsQueryBounded (((authGMW2SimWord cap κ C).handle q).run sS)
      (agmwOuterCost C q) := by
  rcases q with _ | nq | _
  · exact .pure _ 0
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_agmwSimNetWord _ C nq sS)
  · exact .pure _ 0

private theorem isCostBounded_authGMW2WordSimOfBitOT (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
    (s : (authGMW2WordSimOfBitOT cap κ C).State) :
    ProbOracleComp.IsQueryBounded (((authGMW2WordSimOfBitOT cap κ C).handle q).run s)
      (agmwOuterCost C q) := by
  have hhyb : ∀ q' s', OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (agmwOuterCost C))
      (((hybridSim (In := AuthGMWInput 2) (Out := AuthGMWOutput) (NetQ := AGMWNetQ)
        (NetR := AGMWNetR) (hComMulWordSimOfBitOT (authGMW2MulCap cap)) κ C).handle q').run s')
      (agmwOuterCost C q') := by
    rintro (p | nq | sq) s'
    · exact (OracleComp.isCostBounded_run_lift_map s').mpr
        (ProbOracleComp.isCostBounded_query (agmwOuterCost C) (.inl p))
    · exact (OracleComp.isCostBounded_run_lift_map s').mpr
        (ProbOracleComp.isCostBounded_query (agmwOuterCost C) (.inr (.inl nq)))
    · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
        (fun _ => rfl) _).interpret fun
        | Sum.inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | Sum.inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.isCostBounded_query (agmwOuterCost C) (.inr (.inr rq)))
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret (isCostBounded_authGMW2SimWord cap κ C)
      (hhyb q s.1) s.2)

/-- **Subroutine-query collapse:** every nested `hComMulWordProtocolOfBitOT` (and lower commitment
or bit-OT) subroutine activation of `authGMW2WordSimOfBitOT` emits `0` external queries to
`fAuthGMWWord 2 cap`, for every `cap`, `κ`, corruption set, and simulator state, without unfolding
`hComMulWordSimOfBitOT`. -/
theorem isQueryBounded_authGMW2WordSimOfBitOT_sub_zero (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : HComMulOfBitOTRealQ) (s : (authGMW2WordSimOfBitOT cap κ C).State) :
    ProbOracleComp.IsQueryBounded
      (((authGMW2WordSimOfBitOT cap κ C).handle (.inr (.inr sq))).run s) 0 :=
  isCostBounded_authGMW2WordSimOfBitOT cap κ C (.inr (.inr sq)) s

/-- Each activation of `authGMW2WordSimOfBitOT cap` makes at most
`authGMW2WordSimOfBitOTExtBound C` external queries, for every `cap`, `κ`, and static corruption
set `C`. -/
theorem isExtQueryBounded_authGMW2WordSimOfBitOT (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (authGMW2WordSimOfBitOT cap κ C).IsExtQueryBounded (authGMW2WordSimOfBitOTExtBound C) :=
  fun q s => (isCostBounded_authGMW2WordSimOfBitOT cap κ C q s).mono (by
    rcases q with _ | _ | _ <;> simp [agmwOuterCost])

private theorem isExtQueryBounded_compSim_authGMW2OfBitOT (cap : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    {κ tA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsExtQueryBounded tA) :
    ((compSim (authGMW2WordSimOfBitOT cap) A) κ C).IsExtQueryBounded
      (tA * authGMW2WordSimOfBitOTExtBound C) :=
  hA.comp (isExtQueryBounded_authGMW2WordSimOfBitOT cap κ C)

private theorem authGMW2WordSimOfBitOT_handle_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : AGMWNetQ) (sSub : (hComMulWordSimOfBitOT (authGMW2MulCap cap) κ C).State)
    (sAG : AGMWSimWordState) :
    ((authGMW2WordSimOfBitOT cap κ C).handle (authGMW2OfBitOTOuterQ nq)).run (sSub, sAG) =
      (fun sS' => (Sum.inr (Sum.inl AGMWNetR.ack), (sSub, sS'))) <$>
        agmwSimNetWord (cap κ) C nq sAG := by
  let H := hybridSim (In := AuthGMWInput 2) (Out := AuthGMWOutput) (NetQ := AGMWNetQ)
    (NetR := AGMWNetR) (hComMulWordSimOfBitOT (authGMW2MulCap cap)) κ C
  let sH : H.State := sSub
  let sAG₀ : (authGMW2SimWord cap κ C).State := sAG
  have hS1 : (H.handle (.inr (.inl nq))).run sH =
      (fun r => (outerReply r, sH)) <$>
        ProbOracleComp.query (spec := netSpec AGMWRealQ AGMWRealR) (.inr (.inl nq)) :=
    StateT.run_lift_map outerReply _ sH
  have hS2 : ((authGMW2SimWord cap κ C).handle (.inr (.inl nq))).run sAG₀ =
      (fun sS' => (Sum.inr (Sum.inl AGMWNetR.ack), sS')) <$> agmwSimNetWord (cap κ) C nq sAG :=
    rfl
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
    (authGMW2SimWord cap κ C).runFrom p sAG₀) hS1).trans ?_
  let f : AGMWRealR →
      RoutedNetR AuthGMWOutput (AGMWNetR ⊕ HComMulOfBitOTRealR) × H.State :=
    fun r => (outerReply r, sH)
  have hm := Machine.runFrom_map (authGMW2SimWord cap κ C) f
    (ProbOracleComp.query (spec := netSpec AGMWRealQ AGMWRealR) (.inr (.inl nq))) sAG₀
  dsimp only [f] at hm
  rw [hm, Machine.runFrom_query, hS2]
  exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)

/-- **Pre-state sharpness at `C = ∅`:** whenever `0 < cap κ`, the external-query budget `1` of
`isExtQueryBounded_authGMW2WordSimOfBitOT` cannot be lowered to `0`, witnessed on
`startWire 0 0 (.input 0)` from the initial shadow state. -/
theorem not_isExtQueryBounded_authGMW2WordSimOfBitOT_empty_zero {cap : ℕ → ℕ} {κ : ℕ}
    (hpos : 0 < cap κ) :
    ¬ (authGMW2WordSimOfBitOT cap κ ∅).IsExtQueryBounded 0 := fun h => by
  let sSub := Classical.choose
    (PMF.support_nonempty (hComMulWordSimOfBitOT (authGMW2MulCap cap) κ ∅).init.eval)
  have h0 := h (authGMW2OfBitOTOuterQ (.startWire 0 0 (.input 0)))
    (sSub, AGMWSimWordState.init (cap κ) ∅)
  rw [authGMW2WordSimOfBitOT_handle_outer] at h0
  replace h0 := (OracleComp.isCostBounded_map_iff _ _ _).mp h0
  simp only [agmwSimNetWord, agmwSimStartWireWord, agmwStartWireGuardWord, AGMWSimWordState.init,
    AGMW2HybridWordState.partyList, Finset.notMem_empty, decide_false, Bool.not_false, hpos,
    decide_true, List.contains_nil, AuthGMWWireOp.depsReady, Bool.and_self, ↓reduceIte,
    qAGMWIdealBack, bind_assoc] at h0
  exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by simp)

/-- **Pre-state sharpness at singleton `C`:** whenever `0 < cap κ` and `C` is a singleton
`{r}` (`r ∈ C`, `1 - r ∉ C`), the external-query budget `3` of
`isExtQueryBounded_authGMW2WordSimOfBitOT` cannot be lowered to `2`, witnessed on `sendOpen 0 r`
from an explicit simulator pre-state (reachability from `init` is not claimed). -/
theorem not_isExtQueryBounded_authGMW2WordSimOfBitOT_singleton_two {cap : ℕ → ℕ} {κ : ℕ}
    (hpos : 0 < cap κ) {C : Finset (Fin 2)} {r : Fin 2} (hr : r ∈ C) (hs : (1 - r) ∉ C) :
    ¬ (authGMW2WordSimOfBitOT cap κ C).IsExtQueryBounded 2 := fun h => by
  let sSub := Classical.choose
    (PMF.support_nonempty (hComMulWordSimOfBitOT (authGMW2MulCap cap) κ C).init.eval)
  let sP : AGMWPartyWordState := { openStarted := [(0, r)] }
  let base := HComMulWordState.init (6 * cap κ + 1) C
  let hm : HComMulWordState := { base with flags :=
    { shares := [(agmwMulPad 0 r, (false, false))],
      deliv0 := [agmwMulPad 0 r], deliv1 := [agmwMulPad 0 r] } }
  let sAG : AGMWSimWordState :=
    { parties := (AGMW2HybridWordState.mk {} {}).setParty (1 - r) sP, hm := hm }
  have h0 := h (authGMW2OfBitOTOuterQ (.sendOpen 0 r)) (sSub, sAG)
  rw [authGMW2WordSimOfBitOT_handle_outer] at h0
  replace h0 := (OracleComp.isCostBounded_map_iff _ _ _).mp h0
  have hmul : agmwExtractMulShare (hm.stepInput (1 - r) (.queryMul (agmwMulPad 0 r))).1 =
      some false := by
    have hfst := congrArg Prod.fst
      (HComMulWordState.stepInput_toHComMulState (1 - r) (.queryMul (agmwMulPad 0 r)) hm)
    change (hm.stepInput (1 - r) (.queryMul (agmwMulPad 0 r))).1 =
      (hm.toHComMulState.stepInput (1 - r) (.queryMul (agmwMulPad 0 r))).1 at hfst
    rw [hfst]
    have hlt : agmwMulPad 0 r < 6 * cap κ + 1 := by
      fin_cases r <;> dsimp only [agmwMulPad] <;> omega
    have hcap : hm.toHComMulState.cap = 6 * cap κ + 1 := by
      rw [HComMulWordState.toHComMulState_cap]
      have hb : base.toHComMulState.cap = 6 * cap κ + 1 := by
        rw [HComMulWordState.toHComMulState_init]
        rfl
      rwa [HComMulWordState.toHComMulState_cap] at hb
    have hdel : (hm.toHComMulState.mulSlots (agmwMulPad 0 r)).delivered (1 - r) = true := by
      fin_cases r <;> rfl
    have hsh : (hm.toHComMulState.mulSlots (agmwMulPad 0 r)).shares = some (false, false) := by
      fin_cases r <;> rfl
    rw [HComMulState.stepInput, hcap, ite_eq_left hlt]
    dsimp only
    rw [hdel, ite_eq_left rfl, hsh]
    fin_cases r <;> rfl
  have hparty : sAG.parties.partyList (1 - r) = sP := by fin_cases r <;> rfl
  have hhm : sAG.hm = hm := rfl
  simp only [agmwSimNetWord, agmwSimSendOpenWord, hparty, hhm, agmwSendOpenGuardWord, sP, hs, hr,
    decide_false, Bool.not_false, hpos, decide_true, List.contains_cons, beq_self_eq_true,
    List.contains_nil, hmul, Option.isSome_some, Bool.and_self, ↓reduceIte,
    qAGMWIdealParty, qAGMWIdealBack, bind_assoc] at h0
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 (Sum.inl none)
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (Sum.inr .ack)
  exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h2).1 (by simp)

/-! ### Pointwise concrete and `Game.IndistinguishableWithin` transfers -/

private theorem advantage_authGMW2OfBitOT_of_extBounded (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    {κ q : ℕ} {z : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z ≤ authGMW2OfBitOTTotalErr cap κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le
    (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
    (dummyAdversary 2 _ _) (authGMW2WordSimOfBitOT cap) C (absorbAdversary C A Z) hq
  exact hle.trans
    (advantage_authGMW2WordProtocolOfBitOT_dummy_le cap C (fun _ _ => prog) κ q z hprog)

/-- **Concrete `UC.TypedPush` realization of `fAuthGMWWord 2 cap` over bit OT**
(synchronous-barrier stand-in: `authGMW2HybridWord`'s monolithic `finalizeWire` barrier
and `Finset.Nonempty`-gated `abort`, `fot Bool` alone with inline authenticated channels, static
corruption `C : Finset (Fin 2)`, pull-bridge `ucTypedPushSystem`, not ITM UC [Canetti2020]): for
every adversary, environment, and corruption set, once `fuel₁` and `fuel₂` meet
`ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * authGMW2WordSimOfBitOTExtBound C)`, both
runs have zero timeout probability, their advantage is at most
`authGMW2OfBitOTTotalErr cap κ (max tA 1 * bZ)` (with private coins uncharged), drops to
`authGMW2OfBitOTErr cap κ` when `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`, and drops to
`mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` when `(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`. -/
theorem ucTypedPush_authGMW2OfBitOT_concrete_bound_of_syncBarrier (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * authGMW2WordSimOfBitOTExtBound C) ≤ fuel₂) :
    let real := ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) A C Z κ
    let ideal := ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol
      (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        authGMW2OfBitOTTotalErr cap κ (max tA 1 * bZ) ∧
      (((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMW2OfBitOTErr cap κ) ∧
      (((0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (mulExtCap (authGMW2MulCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro real ideal
  have hS := isExtQueryBounded_compSim_authGMW2OfBitOT cap hA
  have hr := eval_exec_ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) A C Z κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol
    (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ hS hfuel₂,
    (by
      rw [hr, hi]
      exact advantage_authGMW2OfBitOT_of_extBounded cap A C Z
        (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)),
    fun hC => (by
      rw [hr, hi]
      exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact cap A hC Z κ z),
    fun hC => (by
      rw [hr, hi]
      exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff cap A hC Z κ z)⟩

/-- `Game.IndistinguishableWithin` transfer of `authGMW2WordProtocolOfBitOT cap` into
`ucTypedPushGame` with call-indexed error `authGMW2OfBitOTTotalErr cap κ (q κ r)`
(synchronous-barrier stand-in; see module docstring). -/
theorem ucTypedPush_authGMW2OfBitOT_indist_of_syncBarrier (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (AuthGMWInput 2) AuthGMWOutput Q R → Prop}
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * authGMW2WordSimOfBitOTExtBound test.corrupted) ≤
          fuel₂ κ test.aux ∧
        (((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (authGMW2WordProtocolOfBitOT cap) A fuel₁)
      (ucTypedPushGame (fAuthGMWWord 2 cap).toProtocol
        (compSim (authGMW2WordSimOfBitOT cap) A) fuel₂)
      Within (fun κ r => authGMW2OfBitOTTotalErr cap κ (q κ r)) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hf₁, hf₂, hq⟩ := hsuff κ r test hw
  have hS := isExtQueryBounded_compSim_authGMW2OfBitOT cap hA
  rw [ucTypedPushGame, ucTypedPushGame]
  dsimp only [typedPushGame]
  rw [eval_exec_ucTypedPushSystem _ A test.corrupted test.env κ test.aux hZ hA hf₁,
    eval_exec_ucTypedPushSystem _ _ test.corrupted test.env κ test.aux hZ hS hf₂]
  cases hq with
  | inl hC =>
    exact (advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact cap A hC test.env κ
      test.aux).trans (le_add_of_nonneg_right zero_le)
  | inr hq =>
    exact advantage_authGMW2OfBitOT_of_extBounded cap A test.corrupted test.env hq

/-- Exact-branch `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with error
`authGMW2OfBitOTErr cap κ` when `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`
(synchronous-barrier stand-in; see module docstring). -/
theorem ucTypedPush_authGMW2OfBitOT_indist_of_exact_of_syncBarrier (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R)
    {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (AuthGMWInput 2) AuthGMWOutput Q R → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ((0 : Fin 2) ∈ test.corrupted ∨ (1 : Fin 2) ∉ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * authGMW2WordSimOfBitOTExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (authGMW2WordProtocolOfBitOT cap) A fuel₁)
      (ucTypedPushGame (fAuthGMWWord 2 cap).toProtocol
        (compSim (authGMW2WordSimOfBitOT cap) A) fuel₂)
      Within (fun κ _ => authGMW2OfBitOTErr cap κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact cap A
      (hsuff κ r test hw).1 test.env κ test.aux)
    (fun κ r test hw => by
      obtain ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      exact ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => by
      obtain ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      exact ⟨bZ, _, hZ, isExtQueryBounded_compSim_authGMW2OfBitOT cap hA, hf₂⟩)

/-! ### Call-indexed, uncapped, and `Profile.execCut` transfers -/

/-- **Concrete call-indexed profile transfer** (`_of_syncBarrier` stand-in,
`SteadyAdversaryAdmissible`, pull-bridge `ucTypedPushSystem`): lifts
`authGMW2OfBitOT_concreteWitness_of_syncBarrier` to `ucTypedPushSampled` on sampler support. -/
theorem ucTypedPush_authGMW2OfBitOT_callSource_bound_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2OfBitOTSource control).Eligible control A) {κ q : ℕ} {C : Finset (Fin 2)}
    {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R} {draw : Computational.Sampler}
    (hT : (authGMW2OfBitOTCallSource control).tester κ q A C Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (tA * authGMW2WordSimOfBitOTExtBound C) ≤ fuel₂ κ z) :
    let S := compSim (authGMW2WordSimOfBitOT cap) A
    (authGMW2CallTarget control).adversary S ∧
      (authGMW2CallTarget control).tester κ q S C Z draw ∧
      Game.advantage
        (ucTypedPushSampled (authGMW2WordProtocolOfBitOT cap) A C Z fuel₁ draw κ)
        (ucTypedPushSampled (fAuthGMWWord 2 cap).toProtocol S C Z fuel₂ draw κ) ≤
        authGMW2OfBitOTTotalErr cap κ q := by
  have w := authGMW2OfBitOT_concreteWitness_of_syncBarrier hcap control hA
  refine ⟨w.eligible, w.carry κ q C Z draw hT, ?_⟩
  rw [ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hAq
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ C Z fuel₂ draw
      (isExtQueryBounded_compSim_authGMW2OfBitOT cap hAq)
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₂ z hz⟩)]
  exact w.bound κ q C Z draw hT

/-- **Asymptotic uncapped profile transfer** (synchronous-barrier stand-in:
`authGMW2HybridWord`'s monolithic `finalizeWire` barrier and `Finset.Nonempty`-gated `abort`,
`SteadyAdversaryAdmissible` adversaries, uncapped `authGMW2Target`, pull-bridge
`ucTypedPushSystem`, not ITM UC [Canetti2020]): for each eligible adversary `A`,
`compSim (authGMW2WordSimOfBitOT cap) A` is eligible for `authGMW2Target`, preserves target `Tests`
without requiring external-query bounds, and gives `Computational.Close` between `ucTypedPushSystem`
runs at separate fuel schedules meeting the pull-bridge budgets. -/
theorem ucTypedPush_authGMW2OfBitOT_source_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2OfBitOTSource control).Eligible control A) :
    let S := compSim (authGMW2WordSimOfBitOT cap) A
    (authGMW2Target Q R).Eligible control S ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R),
        (authGMW2OfBitOTSource control).Tests (authGMWPartyPort 2) control A C Z →
        (authGMW2Target Q R).Tests (authGMWPartyPort 2) control S C Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * authGMW2WordSimOfBitOTExtBound C) ≤
            fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) A C Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol S C Z κ) z (fuel₂ κ z)) := by
  have w := authGMW2OfBitOTWitness_of_syncBarrier hcap control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_authGMW2OfBitOT cap (hAq κ)) hf₁ hf₂

/-- **Asymptotic `Computational.Profile.execCut` transfer** (synchronous-barrier stand-in:
`authGMW2HybridWord`'s monolithic `finalizeWire` barrier and `Finset.Nonempty`-gated `abort`,
`SteadyAdversaryAdmissible` adversaries, uniform polynomial-time unary
`WordInterface.requestCost` environment bound over all reply sequences, pull-bridge
`ucTypedPushSystem`, not ITM UC [Canetti2020]): for each eligible adversary `A`,
`compSim (authGMW2WordSimOfBitOT cap) A` is eligible for `authGMWExecCutTarget`, carries every
admitted test (including pull-model `Computational.ExecCap` on the ideal execution) without gating
`Tests` on external-query bounds, and gives `Computational.Close` between `ucTypedPushSystem` runs
at separate fuel schedules meeting the pull-bridge budgets. -/
theorem ucTypedPush_authGMW2OfBitOT_execCut_witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : (authGMW2WordOfBitOTExecCutSource control).Eligible control A) :
    let S := compSim (authGMW2WordSimOfBitOT cap) A
    (authGMWExecCutTarget 2 cap control).Eligible control S ∧
      ∀ (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R),
        (authGMW2WordOfBitOTExecCutSource control).Tests (authGMWPartyPort 2) control A C Z →
        (authGMWExecCutTarget 2 cap control).Tests (authGMWPartyPort 2) control S C Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * authGMW2WordSimOfBitOTExtBound C) ≤
            fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) A C Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec
              (ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol S C Z κ) z (fuel₂ κ z)) := by
  have w := authGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier hcap control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨w.carry C Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close C Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_authGMW2OfBitOT cap (hAq κ)) hf₁ hf₂

/-- Steadiness-free strict-PPT output law of real `ucTypedPushSystem` runs, transferred from
`isPPT_real_exec_authGMW2WordOfBitOT_execCut` via distribution equality (not a push TM). -/
theorem isPPT_real_exec_ucTypedPush_authGMW2OfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) A C Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_authGMW2WordOfBitOT_execCut hcap control hA hAcost C hZ hcost) hZq hAq hfuel

/-- Steadiness-free strict-PPT output law of ideal `ucTypedPushSystem` runs, transferred from
`isPPT_ideal_exec_authGMW2WordOfBitOT_execCut` via distribution equality (not a push TM). -/
theorem isPPT_ideal_exec_ucTypedPush_authGMW2OfBitOT_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfBitOTNetQ AuthGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT authGMW2OfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded authGMW2OfBitOTRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort 2) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 2) control).requestCost (Z κ z) (B (κ, z)))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * authGMW2WordSimOfBitOTExtBound C) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol
        (compSim (authGMW2WordSimOfBitOT cap) A) C Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_authGMW2WordOfBitOT_execCut hcap control hA hAcost C hZ hcost) hZq
    (fun κ => isExtQueryBounded_compSim_authGMW2OfBitOT cap (hAq κ)) hfuel

/-! ### Asymmetric fuel-timeout thresholds -/

/-- **Full-corruption asymmetric fuel threshold:** at `C = Finset.univ`, on `pushProbeEnv q`, the
ideal run with `authGMW2WordSimOfBitOT cap` times out for every `fuel ≤ 2` and outputs `some true`
from `3 = ucPullBridgeFuel 1 0` on (because the simulator makes `0` external queries), while the
real run with `dummyAdversary` times out for `fuel ≤ 4` and outputs `some true` from `5` on. Thus
for every `3 ≤ fuel₂`, the advantage is `1` when `fuel₁ ≤ 4` and `0` otherwise; the gap is a
scheduler timeout, not an attack. -/
theorem eval_run_ucTypedPush_authGMW2OfBitOT_univ_threshold (cap : ℕ → ℕ)
    (q : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ) (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) (dummyAdversary 2 _ _)
      Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfBitOT cap)
      Finset.univ (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 2 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 3 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 4 then 1 else 0) :=
  eval_run_typedPush_pushProbeEnv_zero_ext_threshold
    (authGMW2WordProtocolOfBitOT cap) (fAuthGMWWord 2 cap).toProtocol
    (authGMW2WordSimOfBitOT cap) Finset.univ q κ z
    (by
      have h := isExtQueryBounded_authGMW2WordSimOfBitOT cap κ Finset.univ
      rwa [authGMW2WordSimOfBitOTExtBound, ite_eq_left rfl] at h)

/-- Three-query environment driving input commitment, `startWire`, and `finalizeWire` for party
`i` on wire `0`, then returning `true`. -/
@[expose] def authGMW2FinalizeProbeEnv (i : Fin 2) :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) := fun _ _ => do
  let _ ← queryParty i (.commitInput 0 i false)
  let _ ← queryAdv (authGMW2OfBitOTOuterQ (.startWire i 0 (.input i)))
  let _ ← queryAdv (authGMW2OfBitOTOuterQ (.finalizeWire 0 (.input i)))
  return true

/-- `authGMW2FinalizeProbeEnv i` makes at most `3` total calls (and draws no private coins). -/
theorem isQueryBounded_authGMW2FinalizeProbeEnv (i : Fin 2) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (authGMW2FinalizeProbeEnv i κ z) 3 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure true 0

private theorem hcomMulWord_queryOpen_after_commit {c : ℕ} (hc : 1 < c) (j : Fin 2)
    (S : Finset (Fin 2)) : (HComMulWordState.stepInput j (.queryOpen [1])
      (HComMulWordState.stepInput j (.commit 1 false) (HComMulWordState.init c S)).2).1 =
      none := by
  have h1 := congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState j (.queryOpen [1])
    (HComMulWordState.stepInput j (.commit 1 false) (HComMulWordState.init c S)).2)
  have h2 := congrArg Prod.snd (HComMulWordState.stepInput_toHComMulState j (.commit 1 false)
    (HComMulWordState.init c S))
  dsimp only at h1 h2
  rw [h1, h2, HComMulWordState.toHComMulState_init]
  fin_cases j <;> simp [HComMulState.stepInput, HComMulState.cap, HComMulState.init,
    HComMulState.stepHComAnd, HComAndState.stepInput, HComAndState.init,
    HCom2State.stepInput, HCom2State.init, HComState.stepSender, HComState.stepReceiver, hc]

private theorem fAuthGMW_commit_queryWire (cap : ℕ → ℕ) {κ : ℕ} (hpos : 0 < cap κ) (i : Fin 2) :
    let C : Finset (Fin 2) := {1 - i}
    let P := (fAuthGMW 2 cap).toProtocol κ C
    let sP0 : AuthGMWState 2 := { cap := cap κ, canAbort := decide C.Nonempty }
    let sP1 := (sP0.onInput i (.commitInput 0 i false)).2
    ((corruptRouter C P).handle (.inl (i, .commitInput 0 i false))).run sP0 = pure (none, sP1) ∧
      ((corruptRouter C P).handle (.inr (.inr (.queryWire 0 (.input i))))).run sP1 =
        pure (.inr (.wireStatus (fun j => decide (j = i)) false false), sP1) := by
  intro C P sP0 sP1
  refine ⟨by fin_cases i <;> simp [C, P, sP0, sP1, corruptRouter, IdealFunctionality.toProtocol,
    fAuthGMW, AuthGMWState.onInput, StateT.run, ProbOracleComp.sample_eq_liftLeft, hpos], ?_⟩
  dsimp only [P, corruptRouter, IdealFunctionality.toProtocol, fAuthGMW, routeNet]
  rw [StateT.run_map]
  fin_cases i <;> simp [sP0, sP1, AuthGMWState.onInput, AuthGMWState.onBackdoor,
    AuthGMWWireOp.inBounds, StateT.run, ProbOracleComp.sample_eq_liftLeft, hpos]

private theorem eval_run_ucTypedPush_authGMW2OfBitOT_finalize_ideal (cap : ℕ → ℕ) {κ : ℕ}
    (hpos : 0 < cap κ) (i : Fin 2) (z : List Bool) (rem : ℕ) (v : Option Bool)
    (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
    (TypedPush.run (ucTypedPushSystem (fAuthGMW 2 cap).toProtocol (authGMW2WordSimOfBitOT cap)
      {1 - i} (authGMW2FinalizeProbeEnv i) κ) z (rem + 8)).eval = PMF.pure v := by
  let C : Finset (Fin 2) := {1 - i}
  let ideal := ucTypedPushSystem (fAuthGMW 2 cap).toProtocol (authGMW2WordSimOfBitOT cap) C
    (authGMW2FinalizeProbeEnv i) κ
  rw [eval_run, eval_init_ucTypedPushSystem]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
  supp_cases hst with ⟨⟨sSub, sAG⟩, hsA, sP, hsP, rfl⟩
  have hsAG : sAG = AGMWSimWordState.init (cap κ) C := by
    change (sSub, sAG) ∈ (ProbComp.eval (_ >>= fun s₁ => pure (s₁, _))).support at hsA
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsA.choose_spec.2)).2
  have hP0 : sP = ({ cap := cap κ, canAbort := decide C.Nonempty } : AuthGMWState 2) :=
    (PMF.mem_support_pure_iff _ _).mp hsP
  subst hsAG hP0
  let sAG1 := agmwSimStartWireBodyWord i 0 (.input i) (AGMWSimWordState.init (cap κ) C)
  let br1 : AuthGMWBackR 2 := .wireStatus (fun j => decide (j = i)) false false
  let k1 : RoutedNetR AuthGMWOutput (AuthGMWBackR 2) → ProbOracleComp AGMWIdealNetSpec
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR × (authGMW2WordSimOfBitOT cap κ C).State) :=
    fun r => (fun br => (.inr (.inl .ack), (sSub, if agmwWireVote i br then sAG1
      else AGMWSimWordState.init (cap κ) C))) <$> match r with
      | .inr br => pure br | .inl _ => pure AuthGMWBackR.ack
  have hA1 : ((authGMW2WordSimOfBitOT cap κ C).handle (authGMW2OfBitOTOuterQ (.startWire i 0
      (.input i)))).run (sSub, AGMWSimWordState.init (cap κ) C) =
      PFunctor.FreeM.bind (OracleComp.query (.inr (.inr (.queryWire 0 (.input i))))) k1 := by
    refine (authGMW2WordSimOfBitOT_handle_outer cap κ C _ sSub _).trans ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceSub, sub_zero,
      sub_self, Finset.mem_singleton, zero_ne_one, one_ne_zero, decide_false, decide_true,
      Bool.not_false, Bool.and_self, ↓reduceIte, List.contains_eq_mem, List.not_mem_nil,
      agmwSimNetWord, agmwSimStartWireWord, agmwStartWireGuardWord, AGMWSimWordState.init,
      AGMW2HybridWordState.partyList, hpos, AuthGMWWireOp.depsReady, qAGMWIdealBack, queryNet,
      ProbOracleComp.query, bind_pure_comp, map_bind, Functor.map_map, PFunctor.FreeM.bind_eq_bind,
      C, k1, sAG1] <;> rfl
  obtain ⟨hP1, hP2⟩ := fAuthGMW_commit_queryWire cap hpos i
  rw [show rem + 8 = (rem + 6) + 2 by omega, runFrom_party_round rfl rfl rfl rfl hP1,
    show rem + 6 = (rem + 2) + 4 by omega, runFrom_adv_round (rr := .inr br1)
      (r := .inr (.inl .ack)) (sA' := (sSub, sAG1)) rfl rfl rfl rfl rfl hA1 hP2
      (by fin_cases i <;> simp only [agmwWireVote, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceSub, map_pure, decide_true, ↓reduceIte, k1, sAG1, br1] <;> rfl)]
  have h0 : agmwSimNetWord (cap κ) C (.finalizeWire 0 (.input i)) sAG1 = pure sAG1 := by
    have ho := hcomMulWord_queryOpen_after_commit (by omega : 1 < 6 * cap κ + 1)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero,
      sub_self, Finset.mem_singleton, zero_ne_one, one_ne_zero, decide_false, decide_true,
      Bool.and_true, Bool.and_false, Bool.not_false, Bool.and_self, Bool.or_self, Bool.or_false,
      Bool.false_eq_true, Option.isSome_none, ↓reduceIte, reduceCtorEq, mul_zero, zero_add,
      List.contains_eq_mem, List.not_mem_nil, List.mem_cons, or_false, List.lookup_nil,
      List.lookup_cons_self, agmwSimNetWord, agmwSimFinalizeWireWord, agmwSimFinalizeOkWord,
      agmwCanFinalizeWord, agmwFinalizeGuardWord, agmwCheckPeerWord, agmwSimStartWireBodyWord,
      agmwSimCommitWord, agmwAsAnd, agmwGateOpen, agmwSlotShare, AGMWSimWordState.init,
      AGMW2HybridWordState.partyList, AGMW2HybridWordState.setParty, hpos, ho, C, sAG1]
  rw [runFrom_succ_env_of_pure ideal (rem + 1) rfl rfl rfl,
    runFrom_succ_node_of_pure ideal rem (i := .adv) rfl rfl (Finset.notMem_empty _) (by
      change ucAdvAction <$> advance (((authGMW2WordSimOfBitOT cap κ C).handle
        (authGMW2OfBitOTOuterQ (.finalizeWire 0 (.input i)))).run (sSub, sAG1)) = _
      rw [authGMW2WordSimOfBitOT_handle_outer cap κ C _ sSub sAG1, h0]
      rfl)]
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [runFrom_succ_env_of_pure ideal 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure,
      PMF.pure_map]
    rfl

/-- **Singleton-corruption asymmetric fuel threshold:** for `i : Fin 2`, `C = {1 - i}`, and
`0 < cap κ`, on `authGMW2FinalizeProbeEnv i`, the real run with `dummyAdversary` times out for
every `fuel ≤ 10` and outputs `some true` from `11` on, while the ideal run against
`(fAuthGMW 2 cap).toProtocol` with `authGMW2WordSimOfBitOT cap` (stated for `fAuthGMW` because
`fAuthGMWWord` is not `@[expose]`; `eval_exec_fAuthGMWWord_eq` equates the pull-model executions)
issues `queryWire` on `startWire` and returns immediately on `finalizeWire` (because
`agmwSimFinalizeOkWord` requires a peer `hComMul` opening of slot `1`), so it times out for every
`fuel ≤ 8` and outputs `some true` from `9` on. Thus for every `9 ≤ fuel₂`, the advantage is `1`
when `fuel₁ ≤ 10` (including equal fuels `9` and `10`) and `0` otherwise. -/
theorem eval_run_ucTypedPush_authGMW2OfBitOT_finalize_threshold (cap : ℕ → ℕ) {κ : ℕ}
    (hpos : 0 < cap κ) (i : Fin 2) (z : List Bool) :
    let C : Finset (Fin 2) := {1 - i}
    let real := ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) (dummyAdversary 2 _ _) C
      (authGMW2FinalizeProbeEnv i) κ
    let ideal := ucTypedPushSystem (fAuthGMW 2 cap).toProtocol (authGMW2WordSimOfBitOT cap) C
      (authGMW2FinalizeProbeEnv i) κ
    (∀ fuel, fuel ≤ 10 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 11 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, fuel ≤ 8 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 9 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 9 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 10 then 1 else 0 := by
  intro C real ideal
  have hr_exec : (UC.exec (authGMW2WordProtocolOfBitOT cap) (dummyAdversary 2 _ _) C
      (authGMW2FinalizeProbeEnv i) κ z).eval = PMF.pure true := by
    rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
    have heq : authGMW2FinalizeProbeEnv i κ z = (fun _ => true) <$>
        (queryParty i (.commitInput 0 i false) >>= fun _ =>
          queryAdv (authGMW2OfBitOTOuterQ (.startWire i 0 (.input i))) >>= fun _ =>
            queryAdv (authGMW2OfBitOTOuterQ (.finalizeWire 0 (.input i)))) := by
      simp [authGMW2FinalizeProbeEnv, map_bind]
    rw [heq, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
    exact PMF.map_const _ _
  have hcost : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
      (authGMW2FinalizeProbeEnv i κ z) 10 :=
    (ProbOracleComp.isCostBounded_query_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind fun _ => .pure _ 0).mono (by simp)
  have hlo (fuel) (hf : fuel ≤ 10) : (TypedPush.run real z fuel).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ C _ κ z (k := 10) (fun _ _ _ => rfl) hf
  have hhi (fuel) (hf : 11 ≤ fuel) : (TypedPush.run real z fuel).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 2 _ _) C _ κ z hcost
      (Machine.isExtQueryBounded_id _) hf, hr_exec, PMF.pure_map]
  have hi8 := eval_run_ucTypedPush_authGMW2OfBitOT_finalize_ideal cap hpos i z 0 none
    (.inl ⟨rfl, rfl⟩)
  have hi9 := eval_run_ucTypedPush_authGMW2OfBitOT_finalize_ideal cap hpos i z 1 (some true)
    (.inr ⟨rfl, rfl⟩)
  have hilo (fuel) (hf : fuel ≤ 8) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf hi8
  have hihi (fuel) (hf : 9 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero ideal z
      (by
        rw [hi9]
        simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte]) hf).trans hi9
  refine ⟨hlo, hhi, hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hihi fuel₂ hf₂, PMF.pure_map, Option.getD_some]
  split_ifs with hf₁
  · rw [hlo fuel₁ hf₁, PMF.pure_map, Option.getD_none]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [hhi fuel₁ (by omega), PMF.pure_map, Option.getD_some, Game.advantage_self]

/-! ### Non-vacuous closed instances -/

/-- External-query budget values, pre-state sharpness at `∅` and `{1}` for `cap κ = 1`, and
negligible error strictly below `1` at some security parameter. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let S := authGMW2WordSimOfBitOT cap
    authGMW2WordSimOfBitOTExtBound Finset.univ = 0 ∧ authGMW2WordSimOfBitOTExtBound ∅ = 1 ∧
      authGMW2WordSimOfBitOTExtBound {1} = 3 ∧ ¬ (S 0 ∅).IsExtQueryBounded 0 ∧
      ¬ (S 0 {1}).IsExtQueryBounded 2 ∧ ∃ κ, authGMW2OfBitOTTotalErr cap κ 3 < 1 := by
  intro cap S
  have hneg := negligible_authGMW2OfBitOTTotalErr (cap := cap) (q := fun _ => 3)
    (.const 1) (.const 3)
  exact ⟨by decide, by decide, by decide,
    not_isExtQueryBounded_authGMW2WordSimOfBitOT_empty_zero (by decide),
    not_isExtQueryBounded_authGMW2WordSimOfBitOT_singleton_two (by decide) (r := 1)
      (by decide) (by decide),
    by simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists⟩

/-- Asymmetric equal-fuel timeout separations at `cap κ = 1`: ideal completes before real both at
`C = Finset.univ` (`1` at fuel `4`, `0` at `5`) and at `C = {1}` on `authGMW2FinalizeProbeEnv 0`
(`1` at fuels `9`, `10`, and `0` at `11`). -/
private example (z : List Bool) :
    let cap : ℕ → ℕ := fun _ => 1
    let π := authGMW2WordProtocolOfBitOT cap
    let F := (fAuthGMW 2 cap).toProtocol
    let S := authGMW2WordSimOfBitOT cap
    let D := dummyAdversary 2 _ _
    let adv (G : Protocol 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2))
        C Z f := Game.advantage (TypedPush.exec (ucTypedPushSystem π D C Z 0) z f).eval
      (TypedPush.exec (ucTypedPushSystem G S C Z 0) z f).eval
    let W := (fAuthGMWWord 2 cap).toProtocol
    let P := pushProbeEnv (authGMW2OfBitOTOuterQ .abort)
    adv W Finset.univ P 4 = 1 ∧ adv W Finset.univ P 5 = 0 ∧
      adv F {1} (authGMW2FinalizeProbeEnv 0) 9 = 1 ∧
      adv F {1} (authGMW2FinalizeProbeEnv 0) 10 = 1 ∧
      adv F {1} (authGMW2FinalizeProbeEnv 0) 11 = 0 := by
  intro cap π F S D adv W P
  obtain ⟨_, _, hu⟩ := eval_run_ucTypedPush_authGMW2OfBitOT_univ_threshold cap
    (authGMW2OfBitOTOuterQ .abort) 0 z
  obtain ⟨_, _, _, _, hf⟩ := eval_run_ucTypedPush_authGMW2OfBitOT_finalize_threshold cap
    (κ := 0) (by decide) 0 z
  have hf' := by simpa only [sub_zero] using hf
  dsimp only [adv, π, F, S, D, W, P]
  rw [hu 4 4 (by decide), hu 5 5 (by decide), hf' 9 9 (by decide),
    hf' 10 10 (by decide), hf' 11 11 (by decide)]
  exact ⟨ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)⟩

/-- Non-vacuity of `ucTypedPush_authGMW2OfBitOT_execCut_witness_of_syncBarrier`,
`ucTypedPush_authGMW2OfBitOT_callSource_bound_of_syncBarrier`, and both steadiness-free `IsPPT`
laws at `cap κ = 1`, `C = {1}`, on the 3-query `authGMW2FinalizeProbeEnv 0` (fuels `13`, `25`). -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let port := authGMW2OfBitOTRealNetPort
    let D := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)
    let Z := authGMW2FinalizeProbeEnv 0
    let S := compSim (authGMW2WordSimOfBitOT cap) D
    let rE κ z := TypedPush.exec (ucTypedPushSystem (authGMW2WordProtocolOfBitOT cap) D {1} Z κ)
      z (ucPullBridgeFuel 3 1)
    let iE κ z := TypedPush.exec (ucTypedPushSystem (fAuthGMWWord 2 cap).toProtocol S {1} Z κ)
      z (ucPullBridgeFuel 3 3)
    (authGMWExecCutTarget 2 cap port).Tests (authGMWPartyPort 2) port S {1} Z ∧
      Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE ∧
      ∀ κ, Game.advantage
        (ucTypedPushSampled (authGMW2WordProtocolOfBitOT cap) D {1} Z
          (fun _ _ => ucPullBridgeFuel 3 1) (fun _ => pure []) κ)
        (ucTypedPushSampled (fAuthGMWWord 2 cap).toProtocol S {1} Z
          (fun _ _ => ucPullBridgeFuel 3 3) (fun _ => pure []) κ) ≤
        authGMW2OfBitOTTotalErr cap κ 3 := by
  intro cap port D Z S rE iE
  have hcap : ComputableInPolyTime cap encUnary encUnary := .const 1
  have hD : (authGMW2WordOfBitOTExecCutSource port).Eligible port D :=
    authGMW2OfBitOTSource_eligible_dummy
  let iface := WordInterface.exec (authGMWPartyPort 2) port
  let QSum := (Fin 2 × AuthGMWInput 2) ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ
  let q1 : QSum := Sum.inl (0, .commitInput 0 0 false)
  let q2 : QSum := Sum.inr (authGMW2OfBitOTOuterQ (.startWire 0 0 (.input 0)))
  let q3 : QSum := Sum.inr (authGMW2OfBitOTOuterQ (.finalizeWire 0 (.input 0)))
  have hZ : Z.IsPPT (authGMWPartyPort 2) port := by
    let sp := execSpec 2 (AuthGMWInput 2) AuthGMWOutput
      (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
      (RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)
    have hq {α : Type} {eα : α ↪ List Bool} {lim : α → ℕ}
        (hlim : ComputableInPolyTime lim eα encUnary) (q : _) :
        IsOraclePPTOn eα (encFinite Unit) fun a =>
          ProbOracleComp.lowerWith iface (lim a) ((fun _ => ()) <$>
            ProbOracleComp.query (spec := sp) q) :=
      ((iface.isOraclePPTOn_lowerWith_query (input := eα) (query := fun _ => q) (limit := lim)
        (.const _) (.const _) hlim).map_with (f := fun _ _ => ()) (.const ())).congr fun _ => by
        rw [ProbOracleComp.lowerWith_map, Functor.map_map]
        exact fun _ _ _ => rfl
    have hl0 : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
      realize_ppt
    exact (iface.isOraclePPTOn_lowerWith_bind (ec := encBool) (hq hl0 q1)
      (k := fun _ _ => ((fun _ => ()) <$> ProbOracleComp.query (spec := sp) q2) >>= fun _ =>
        ((fun _ => ()) <$> ProbOracleComp.query (spec := sp) q3) >>= fun _ => pure true)
      (iface.isOraclePPTOn_lowerWith_bind (ec := encBool) (hq (hl0.comp (.fst _ _)) q2)
        (k := fun _ _ => ((fun _ => ()) <$> ProbOracleComp.query (spec := sp) q3) >>=
          fun _ => pure true)
        (iface.isOraclePPTOn_lowerWith_bind (ec := encBool)
          (hq ((hl0.comp (.fst _ _)).comp (.fst _ _)) q3) (k := fun _ _ => pure true)
          (iface.isOraclePPTOn_lowerWith_pure (eb := encBool)
            (.const (encOut := encBool) true))))).congr fun _ => by
      simp only [Z, authGMW2FinalizeProbeEnv, queryParty, queryAdv, q1, q2, q3, bind_map_left]
      exact fun _ _ _ => rfl
  have hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded iface.requestCost (Z κ z) (B (κ, z)) :=
    ⟨fun _ => iface.requestCost (.inr q1) +
        (iface.requestCost (.inr q2) + iface.requestCost (.inr q3)),
      .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q1)).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q2)).bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q3)).bind_pure⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 3 := fun κ z =>
    (isQueryBounded_authGMW2FinalizeProbeEnv 0 κ z).of_le fun q => by cases q <;> simp
  have hDq : ∀ κ, (D κ {1}).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  obtain ⟨_, hwit⟩ := ucTypedPush_authGMW2OfBitOT_execCut_witness_of_syncBarrier hcap port hD
  obtain ⟨hT, hcl⟩ := hwit {1} Z ⟨hZ, hcost⟩
  refine ⟨hT, hcl hZq hDq (fun _ _ => le_rfl) (fun _ _ => le_rfl),
    isPPT_real_exec_ucTypedPush_authGMW2OfBitOT_of_cost hcap port hD.1 hD.2.requestCostBounded
      {1} hZ hcost hZq hDq (fun _ _ => le_rfl),
    isPPT_ideal_exec_ucTypedPush_authGMW2OfBitOT_of_cost hcap port hD.1 hD.2.requestCostBounded
      {1} hZ hcost hZq hDq (fun _ _ => le_rfl), fun κ =>
    (ucTypedPush_authGMW2OfBitOT_callSource_bound_of_syncBarrier hcap port hD
      (.inr fun z _ => by
        rw [absorbAdversary_dummy]
        exact isQueryBounded_authGMW2FinalizeProbeEnv 0 κ z)
      (fun z _ => hZq κ z) (hDq κ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).2.2⟩

/-- Non-trivial `Game.IndistinguishableWithin` instantiation for `3`-query environments at
`cap κ = 1`. -/
private example :
    Game.IndistinguishableWithin
      (ucTypedPushGame (authGMW2WordProtocolOfBitOT fun _ => 1) (dummyAdversary 2 _ _)
        (fun _ _ => ucPullBridgeFuel 3 1))
      (ucTypedPushGame (fAuthGMWWord 2 fun _ => 1).toProtocol
        (compSim (authGMW2WordSimOfBitOT fun _ => 1) (dummyAdversary 2 _ _))
        (fun _ _ => ucPullBridgeFuel 3 3))
      (fun κ (_ : Unit) test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) 3)
      (fun κ _ => authGMW2OfBitOTTotalErr (fun _ => 1) κ 3) :=
  ucTypedPush_authGMW2OfBitOT_indist_of_syncBarrier (fun _ => 1) _ fun κ _ test hw =>
    ⟨3, 1, hw, Machine.isExtQueryBounded_id _, le_rfl,
      ucPullBridgeFuel_mono le_rfl (by
        dsimp only [authGMW2WordSimOfBitOTExtBound]
        split_ifs <;> omega),
      .inr (by simpa [absorbAdversary_dummy] using hw)⟩

end Cslib.Crypto.Protocols.UC
