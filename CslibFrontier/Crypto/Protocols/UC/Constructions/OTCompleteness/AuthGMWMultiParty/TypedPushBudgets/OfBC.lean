/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Shared Query Budgets and Protocol Call Budgets for `AuthGMWWordOfBC`

Original library infrastructure (no cited external theorem) factoring weighted query/call budgets,
zero-coin hybrid composition budget, and `n = 1` `startOpen` reduction for
`authGMWWordProtocolOfBC` and `authGMWSimWordOfBC` across `UC.TypedPush` lifts (all `n : ℕ`, `cap`,
`κ`, static `Cset`, pull-based UC model, not ITM UC [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBCExtBudget`,
  `Cslib.Crypto.Protocols.UC.authGMWBCRelayCap`,
  `Cslib.Crypto.Protocols.UC.authGMWBCRealCost`: weighted per-activation query/call caps.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWBCRealCost_le_cap`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_authGMWSimWordOfBC`,
  `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_isExtQueryBounded`: `authGMWSimWordOfBC` budgets.
* `Cslib.Crypto.Protocols.UC.isBounded_compose_authGMWWordProtocolOfBC`: zero-coin hybrid budget.
* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC_one_startOpen`: `n = 1` `startOpen` reduction.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay AuthGMWWordState

/-! ### Weighted query/call budgets for `authGMWSimWordOfBC` -/

/-- Sufficient per-activation external-query budget of `authGMWSimWordOfBC n cap κ Cset`
(constant in `κ` and independent of `cap`). -/
@[expose] def authGMWSimWordOfBCExtBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 1
  else Cset.card + 2

/-- Weighted per-activation outer-query cap of `authGMWSimWordOfBC n cap κ Cset` induced by
`wt : AuthGMWSimWordState.QueryWeights`. -/
@[expose] def authGMWBCRelayCap (wt : QueryWeights) (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then (if 2 ≤ n then wt.coin else 0)
  else if n = 1 then max (3 * wt.backQuery) (max wt.coin (max wt.deliverOpen wt.deliverWire))
  else if Cset = ∅ then
    max (2 * wt.coin) (max (wt.backQuery + wt.coin) (max wt.deliverOpen wt.deliverWire))
  else max (2 * wt.coin) (max (wt.backQuery + wt.coin)
    (max (Cset.card * wt.vote + wt.deliverOpen + wt.partyQueryOpen)
      (max (Cset.card * wt.vote + wt.deliverWire) wt.abort)))

/-- Per-query weighted cost bound for `authGMWSimWordOfBC` on `AuthGMWBCRealQ n`: `0` on routed
party inputs, `authGMWBCRelayCap wt n Cset` on outer scheduling queries, `0` on broadcast/HCom
subroutine slots `0` and `1`, and `wt.coin` on pairwise slots `≥ 2`. -/
@[expose] def authGMWBCRealCost (wt : QueryWeights) {n : ℕ} (Cset : Finset (Fin n)) :
    AuthGMWBCRealQ n → ℕ
  | .inl _ => 0
  | .inr (.outer _) => authGMWBCRelayCap wt n Cset
  | .inr (.sub j _) => Fin.cases 0 (Fin.cases 0 fun _ => wt.coin) j

/-- Every `authGMWBCRealCost wt Cset q` is bounded above by `authGMWBCRelayCap wt n Cset`. -/
theorem authGMWBCRealCost_le_cap (wt : QueryWeights) {n : ℕ} (Cset : Finset (Fin n))
    (q : AuthGMWBCRealQ n) :
    authGMWBCRealCost wt Cset q ≤ authGMWBCRelayCap wt n Cset := by
  rcases q with _ | _ | ⟨j, _⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · dsimp only [authGMWBCRealCost]
    refine Fin.cases (Nat.zero_le _) (Fin.cases (Nat.zero_le _) fun e => ?_) j
    match n, e with
    | 0, e | 1, e => exact Fin.elim0 e
    | _ + 2, _ =>
      simp only [authGMWBCRelayCap, Fin.cases_succ]
      split_ifs <;> omega

private theorem real_le_authGMWBCRelayCap {n : ℕ} (wt : QueryWeights) (Cset : Finset (Fin n))
    (q : AuthGMWRealQ n) : wt.real Cset q ≤ authGMWBCRelayCap wt n Cset := by
  rcases q with _ | (nq | ⟨j, _⟩)
  · exact Nat.zero_le _
  · by_cases hu : Cset = Finset.univ
    · subst hu
      cases nq <;> simp [QueryWeights.real, authGMWBCRelayCap]
    · by_cases h1 : n = 1
      · subst h1
        have he : Cset = ∅ := Cset.eq_empty_or_nonempty.resolve_right fun ⟨i, hi⟩ =>
          hu (Finset.eq_univ_of_forall fun j => (Fin.eq_zero j).trans (Fin.eq_zero i).symm ▸ hi)
        subst he
        cases nq <;> simp only [QueryWeights.real, authGMWBCRelayCap, hu, Finset.notMem_empty,
          Finset.card_empty, Nat.zero_mul, Nat.zero_add, or_true, ↓reduceIte] <;> omega
      · cases nq <;> simp only [QueryWeights.real, authGMWBCRelayCap, hu, h1, ↓reduceIte] <;>
          (repeat' split_ifs) <;> simp_all
  · dsimp only [QueryWeights.real]
    refine Fin.cases (Nat.zero_le _) (fun e => ?_) j
    match n, e with
    | 0, e | 1, e => exact Fin.elim0 e
    | _ + 2, _ =>
      simp only [authGMWBCRelayCap, Fin.cases_succ]
      split_ifs <;> omega

private theorem isCostBounded_authGMWSimWordOfBC_one (wt : QueryWeights) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin 1)) (q : AuthGMWBCRealQ 1)
    (s : (authGMWSimWordOfBC 1 cap κ Cset).State) :
    (((authGMWSimWordOfBC 1 cap κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) := by
  let cP := Sum.elim (wt.ideal (n := 1)) (wt.real Cset)
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (cJ := cP) (fun pq st => ?_) ?_ s.2)
  · rcases pq with iq | rq
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr iq))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (wt.isCostBounded_authGMWSimWord cap κ Cset rq st)
  · have hsim (rq : AuthGMWCompNetQ 1) : (relay1SimCall rq).IsCostBounded
        (Sum.elim (fun _ => wt.coin) cP) (wt.real Cset (.inr rq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr rq))))
    have hbk (bq : AuthGMWBackQ 1) : (relay1BackCall bq).IsCostBounded
        (Sum.elim (fun _ => wt.coin) cP) (wt.ideal (.inr bq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (Sum.inr bq))))
    rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
    · exact .pure _ _
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relay1Outer, authGMWBCRealCost]
      cases nq.bcKey with
      | none =>
        cases privateRead? nq with
        | some _ => exact .pure _ _
        | none => exact (hsim (.outer nq)).bind_pure.mono (real_le_authGMWBCRelayCap wt Cset _)
      | some key =>
        dsimp only
        split_ifs with hg <;> try exact .pure _ _
        rcases key with _ | _ | ⟨_, w, _⟩ <;> try exact .pure _ _
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [relay1OpenReady]
        cases (s.1.base.view 0).get (.openReady 0 w 0) with
        | some _ => exact .pure _ _
        | none =>
          have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
          refine ((hbk _).bind fun _ => (hbk _).bind fun _ => (hsim _).bind_pure).mono ?_
          simp only [QueryWeights.ideal, QueryWeights.real, authGMWBCRelayCap, hu, ↓reduceIte]
          split_ifs <;> omega
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
    · refine Fin.cases (fun _ => .pure _ 0) (fun j' sq' => ?_) j sq
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hsim (.sub j' sq'))

private theorem isCostBounded_authGMWSimWordOfBC_ne_one {n : ℕ} (hn : n ≠ 1) (wt : QueryWeights)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).State) :
    (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (wt.isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2)
  have hcall (rq : AuthGMWCompNetQ n) : (relayCall rq).IsCostBounded
      (Sum.elim (fun _ => wt.coin) (wt.real Cset)) (wt.real Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))
  have hle (rq : AuthGMWCompNetQ n) := real_le_authGMWBCRelayCap wt Cset (.inr rq)
  rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, authGMWBCRealCost]
    cases nq.bcKey with
    | none =>
      dsimp only [relayPrivate]
      cases hpr : privateRead? nq with
      | none => exact (hcall (.outer nq)).bind_pure.mono (hle _)
      | some pr =>
        rcases pr with sk | ⟨_, w, r⟩ <;> dsimp only <;> split_ifs <;> try exact .pure _ _
        · cases (s.1.view sk.verifier).syncChallenge.lookup sk <;>
            cases (s.1.view sk.verifier).syncResponse.lookup sk <;> try exact .pure _ _
          have hnq : nq = .syncVerify sk := by cases nq <;> cases hpr; rfl
          subst hnq
          exact ((hcall _).bind fun _ => (hcall _).bind_pure).mono (by
            simpa only [QueryWeights.real, Nat.add_zero] using hle (.outer (.syncRespond sk false)))
        · have hsp : (relaySyncPeers Cset fun j => .startOpen j w r).IsCostBounded
              (Sum.elim (fun _ => wt.coin) (wt.real Cset)) 0 := by
            simpa only [Nat.mul_zero, relaySyncPeers] using
              isCostBounded_foldlM_corrupt Cset 0 _ fun j hj =>
                (hcall (.outer (.startOpen j w r))).bind_pure.mono (by simp [QueryWeights.real, hj])
          exact (hsp.bind fun _ => (hcall (.outer nq)).bind_pure).mono
            (by simpa only [Nat.zero_add] using hle _)
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [relayEstablish]
      cases (s.1.view key.sender).get key <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      rcases key with _ | _ | ⟨i, _, r⟩ <;> dsimp only
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono (hle _)
      · refine ((hcall _).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono ?_
        simp only [QueryWeights.real, authGMWBCRelayCap, hu, hn, ↓reduceIte]
        split_ifs <;> omega
      · cases openProbe? i r <;> try exact .pure _ _
        refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
        simp only [QueryWeights.real, authGMWBCRelayCap, hu, hn, ↓reduceIte, Fin.cases_succ]
        split_ifs <;> omega
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine Fin.cases (fun _ => .pure _ 0) (fun j' sq' => ?_) j sq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall (.sub j' sq'))

/-- Unified weighted per-activation cost bound for `authGMWSimWordOfBC n cap κ Cset` for all
`n : ℕ`. -/
theorem isCostBounded_authGMWSimWordOfBC {n : ℕ} (wt : QueryWeights) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (authGMWSimWordOfBC n cap κ Cset).State) :
    (((authGMWSimWordOfBC n cap κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => wt.coin) wt.ideal) (authGMWBCRealCost wt Cset q) :=
  match n with
  | 0 => isCostBounded_authGMWSimWordOfBC_ne_one (by decide) wt cap κ Cset q s
  | 1 => isCostBounded_authGMWSimWordOfBC_one wt cap κ Cset q s
  | _ + 2 => isCostBounded_authGMWSimWordOfBC_ne_one (by omega) wt cap κ Cset q s

/-- Every activation of `authGMWSimWordOfBC n cap κ Cset` makes at most
`authGMWSimWordOfBCExtBudget n Cset` external ideal-network queries. -/
theorem authGMWSimWordOfBC_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) :
    (authGMWSimWordOfBC n cap κ Cset).IsExtQueryBounded (authGMWSimWordOfBCExtBudget n Cset) := by
  intro q s
  let wt : QueryWeights := ⟨0, 1, 1, 1, 1, 1, 1⟩
  have hid : wt.ideal (n := n) = fun _ => 1 := funext fun
    | .inl (_, x) => by cases x <;> rfl
    | .inr bq => by cases bq <;> rfl
  refine (hid ▸ (isCostBounded_authGMWSimWordOfBC wt cap κ Cset q s).mono
    (authGMWBCRealCost_le_cap wt Cset q)).mono ?_
  simp only [authGMWBCRelayCap, authGMWSimWordOfBCExtBudget, wt, Nat.mul_one, Nat.mul_zero]
  split_ifs <;> omega

/-! ### Total-call budget for outer hybrids composed with `authGMWWordProtocolOfBC` -/

/-- Composing any zero-coin outer hybrid `H` with `authGMWWordProtocolOfBC n cap` inherits the
constant-in-`κ` total-call budget `authGMWBCProtocolBudget n`. -/
theorem isBounded_compose_authGMWWordProtocolOfBC {n : ℕ} {In Out NetQ NetR : Type}
    (H : HybridProtocol n In Out NetQ NetR (AuthGMWInput n) AuthGMWOutput) (cap : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) (hInit : ((H κ Cset).init).IsQueryBounded 0)
    (hParty : ∀ p s, (((H κ Cset).handle (.inl p)).run s).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 0) 0)
    (hNet : ∀ nq s, (((H κ Cset).handle (.inr nq)).run s).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 0) 0) :
    (compose H (authGMWWordProtocolOfBC n cap) κ Cset).IsBounded
      (authGMWBCProtocolBudget n) := by
  let sub := authGMWWordProtocolOfBC n cap κ Cset
  have hsub : sub.IsBounded (authGMWBCProtocolBudget n) := by
    simpa only [Polynomial.eval_C] using authGMWWordProtocolOfBC_polyBounded n cap κ Cset
  have hrout := isBounded_routeCorrupt Cset hsub
  refine ⟨(hsub.1.bind fun _ => hInit.bind_pure).mono (Nat.add_zero _).le, fun q ⟨sH, sP⟩ => ?_⟩
  let cSub : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => authGMWBCProtocolBudget n)
  have hM : ∀ u st, (((corruptRouter Cset sub).handle u).run st).IsCostBounded
      (Sum.elim (fun _ => 1) fun _ => 1) (cSub u) := fun u st => by
    rcases u with ⟨i, x⟩ | rq
    · by_cases hi : i ∈ Cset
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        exact .pure _ 0
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
        rcases st with ⟨sB, sS⟩
        simp only [sub, authGMWWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
          Machine.comp, pkgMultiHybridWrap, authGMWHybridWordOfBC, StateT.run, hi, ↓reduceIte,
          liftHetMultiParty]
        exact .pure _ 0
    · exact (hrout.2 (.inr rq) st).of_le fun | .inl _ => le_rfl
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (M := corruptRouter Cset sub) (cJ := cSub) hM ?_ sP)).of_le
    fun | .inl _ => le_rfl
  have hlift {α : Type} {p : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α}
      (hp : p.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0) 0) :
      (liftParty (NetQ := AuthGMWBCRealQ n) (NetR := AuthGMWBCRealR n) p).IsCostBounded
        (Sum.elim (fun _ => 1) cSub) (authGMWBCProtocolBudget n) :=
    (hp.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr p' => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p'))).mono (Nat.zero_le _)
  rcases q with p | (nq | rq)
  · exact hlift (hParty p sH)
  · let sH' : (H κ Cset).State := sH
    refine hlift ?_
    change (((Sum.inl (β := AuthGMWBCRealR n)) <$>
      (H κ Cset).handle (.inr nq)).run sH').IsCostBounded _ _
    rw [StateT.run_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hNet nq sH')
  · exact (OracleComp.isCostBounded_run_lift_map sH).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))

/-! ### Single-party `startOpen` reduction for `authGMWSimWordOfBC` -/

/-- At `n = 1, Cset = ∅`, when `w < cap κ` and `(sR.base.view 0).get (.openReady 0 w 0) = none`,
`authGMWSimWordOfBC 1` on `.step (.startOpen 0 w 0)` issues `queryWire w (.gate (.const false))`
and `queryOpen w 0`, updates `sR`, and runs `simStartOpenWord`. -/
theorem authGMWSimWordOfBC_one_startOpen (cap : ℕ → ℕ) {κ w : ℕ} (hw : w < cap κ)
    (sR : Relay1State) (hv : (sR.base.view 0).get (.openReady 0 w 0) = none)
    (sAG : AuthGMWSimWordState 1) :
    let upd (a₁ a₂ : RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) : Relay1State :=
      let rw0 := match a₁ with | .inr r => r | _ => .ack
      let ro0 := match a₂ with | .inr r => r | _ => .ack
      { sR with
        base := (if sR.zeroInit && backWireDefined rw0 && backOpenVoted ro0 then some true
          else none).elim sR.base fun b => emit κ (cap κ) (.openReady 0 w 0) b sR.base }
    ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 w 0))))).run
        (sR, sAG) =
      queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun a₁ =>
        queryNet (.inr (.queryOpen w 0)) >>= fun a₂ =>
          (fun sAG' => (Sum.inr (Sum.inl AuthGMWNetR.ack), (upd a₁ a₂, sAG'))) <$>
            simStartOpenWord κ (cap κ) ∅ 0 w 0 sAG := by
  intro upd
  change ((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ ∅).handle
    (.inr (.outer (.step (.startOpen 0 w 0))))).run (sR, sAG) = _
  dsimp only [compSim, Machine.comp, relayOne, relay1Outer, AuthGMWNetQ.bcKey,
    AuthGMWBCKey.sender, AuthGMWBCKey.valid, StateT.run, relay1OpenReady, relay1BackCall,
    relay1SimCall, peekSim, authGMWSimWord, handleWord, simNetWord]
  simp only [Finset.notMem_empty, not_false_eq_true, decide_eq_true hw, and_self, ↓reduceIte, hv,
    queryNet, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, StateT.run,
    bind_map_left, map_bind, bind_pure_comp, Functor.map_map, upd]
  refine bind_congr fun a₁ => bind_congr fun a₂ => ?_
  cases a₁ <;> cases a₂ <;> rfl

end Cslib.Crypto.Protocols.UC

end
