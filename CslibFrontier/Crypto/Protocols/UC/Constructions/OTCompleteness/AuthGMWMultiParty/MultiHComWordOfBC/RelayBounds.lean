/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.HandlerBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# State Growth and Request Cost of the Broadcast Relay

One activation of `multiHComBCRelay n cap` grows its encoded state and sends requests by at most a
polynomial in the security parameter and the request length, for every state (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.exists_relay_bounds`: both bounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability Turing.MultiTapeTM MultiHComProtocolWord

variable {n : ℕ}

/-! ### Request cost -/

/-- Length bound of the requests one broadcast step for `key` can cause. -/
private def stepUnit (κ : ℕ) (key : MultiHComBCKey n) : ℕ :=
  8 * (encMultiHComBCKey n key).length +
    ((encList encNat (multiHComCheckIds κ key.check.id key.check.challenger key.check.round
      false)).length +
    (encList encNat (multiHComCheckIds κ key.check.id key.check.challenger key.check.round
      true)).length) + 4 * n + 2 * pairCount n + 64

private theorem length_check_le (key : MultiHComBCKey n) :
    (encCheckKey n key.check).length ≤ (encMultiHComBCKey n key).length := by
  rw [show encMultiHComBCKey n key = encMultiHComBCKeyPayload n (multiHComBCKeyEquiv n key)
    from rfl]
  cases key <;> enc_len [multiHComBCKeyEquiv, Equiv.coe_fn_mk, MultiHComBCKey.check,
    encVerKey_apply, encVerKeyFields]

variable [NeZero n]

private theorem length_outer (q : MultiHComNetQ n) :
    ((multiHComCompNetPort n).query (.outer q)).length = (encMultiHComNetQ n q).length + 1 := by
  change (encMultiHComCompNetQPayload n (.inl q)).length = _
  enc_len

private theorem length_sub_le (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor) :
    ((multiHComCompNetPort n).query (.sub e q)).length ≤
      ((multiHComSubNetPort n).query q).length + 2 * pairCount n + 2 := by
  have he : e.val < pairCount n := e.isLt
  change (encMultiHComCompNetQPayload n (.inr (e, q))).length ≤
    (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor q).length +
      2 * pairCount n + 2
  enc_len [encFinEnum_fin_apply]

/-- Request cost of the relay on the network of the shared-transcript protocol. -/
private noncomputable abbrev relayCost (n : ℕ) [NeZero n] : ℕ ⊕ MultiHComRealQ n → ℕ :=
  (WordInterface.net (multiHComRealNetPort n)).requestCost

private theorem isCostBounded_relayCall {q : MultiHComCompNetQ n} {U : ℕ}
    (hq : ((multiHComCompNetPort n).query q).length + 2 ≤ U) :
    (relayCall q).IsCostBounded (relayCost n) U := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query
    (spec := probOracleSpec (RelaySpec n)) (cost := relayCost n) (Sum.inr (.inr q))).mono ?_)
  refine le_trans ?_ hq
  change (encSum (multiHComPartyPort n).query (multiHComCompNetPort n).query (.inr q)).length + 1 ≤
    _
  enc_len

private theorem isCostBounded_outer {q : MultiHComNetQ n} {U : ℕ}
    (hq : (encMultiHComNetQ n q).length + 3 ≤ U) :
    (relayCall (.outer q)).IsCostBounded (relayCost n) U :=
  isCostBounded_relayCall ((congrArg (· + 2) (length_outer q)).le.trans hq)

private theorem isCostBounded_relaySyncPeers {C : Finset (Fin n)} {f : Fin n → MultiHComNetQ n}
    {U : ℕ} (hf : ∀ j, (encMultiHComNetQ n (f j)).length + 3 ≤ U) :
    (relaySyncPeers C f).IsCostBounded (relayCost n) (n * U) := by
  have hfold : ∀ xs : List (Fin n), (xs.foldlM (fun _ j =>
      if j ∈ C then do
        let _ ← relayCall (.outer (f j))
        pure ()
      else pure ()) ()).IsCostBounded (relayCost n) (xs.length * U) := by
    intro xs
    induction xs with
    | nil => exact .pure _ _
    | cons j xs ih =>
      rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine OracleComp.IsCostBounded.bind ?_ fun _ => ih
      split_ifs
      · exact (isCostBounded_outer (hf j)).bind_pure
      · exact .pure _ _
  have h := hfold (List.finRange n)
  rw [List.length_finRange] at h
  exact h

omit [NeZero n] in
private theorem length_peer_le (κ : ℕ) (key : MultiHComBCKey n) (j : Fin n) :
    (encMultiHComNetQ n (.ackMask ⟨j, key.check⟩)).length + 3 ≤ stepUnit κ key ∧
    (encMultiHComNetQ n (.verifyCheck ⟨j, key.check⟩)).length + 3 ≤ stepUnit κ key ∧
    (∀ b, (encMultiHComNetQ n (.sampleChallenge key.check b)).length + 3 ≤ stepUnit κ key) ∧
    ∀ b, (encMultiHComNetQ n (.respondCheck key.check b)).length + 3 ≤ stepUnit κ key := by
  have hj : j.val < n := j.isLt
  have hck := length_check_le key
  dsimp only [stepUnit]
  refine ⟨?_, ?_, fun b => ?_, fun b => ?_⟩ <;>
    rw [show ∀ q' : MultiHComNetQ n,
      encMultiHComNetQ n q' = encMultiHComNetQPayload n (multiHComNetQEquiv n q') from
        fun _ => rfl] <;>
    enc_len [multiHComNetQEquiv, Equiv.coe_fn_mk, encVerKey_apply, encVerKeyFields,
      encFinEnum_fin_apply]

private theorem isCostBounded_confirm {C : Finset (Fin n)} {κ : ℕ} {vk : VerKey n} {ch z : Bool}
    {U : ℕ} (hU : stepUnit κ (.pubVer vk) = U) :
    (do
      relaySyncPeers C fun j => .ackMask ⟨j, vk.check⟩
      let _ ← relayCall (.outer (.sampleChallenge vk.check ch))
      let _ ← relayCall (.outer (.respondCheck vk.check z))
      relaySyncPeers C fun j => .verifyCheck ⟨j, vk.check⟩
      let _ ← relayCall (.outer (.verifyCheck vk))
      pure (some true) : ProbOracleComp (RelaySpec n) (Option Bool)).IsCostBounded (relayCost n)
        (n * U + (U + (U + (n * U + U)))) := by
  subst hU
  have hp := length_peer_le κ (.pubVer vk)
  refine (isCostBounded_relaySyncPeers fun j => (hp j).1).bind fun _ => ?_
  refine (isCostBounded_outer ((hp vk.verifier).2.2.1 ch)).bind
    fun _ => ?_
  refine (isCostBounded_outer ((hp vk.verifier).2.2.2 z)).bind
    fun _ => ?_
  refine (isCostBounded_relaySyncPeers fun j => (hp j).2.1).bind fun _ => ?_
  exact (isCostBounded_outer ((hp vk.verifier).2.1)).bind_pure

private theorem length_openQuery_le (κ : ℕ) (vk : VerKey n) (e : Fin (pairCount n)) (role : Fin 2)
    (ch : Bool) :
    ((multiHComCompNetPort n).query (.sub e (.inr ⟨role, .queryOpen (multiHComCheckIds κ
      vk.check.id vk.check.challenger vk.check.round ch)⟩))).length + 2 ≤
        stepUnit κ (.pubVer vk) := by
  have hr : role.val < 2 := role.isLt
  have hs := length_sub_le e (.inr ⟨role, .queryOpen (multiHComCheckIds κ
    vk.check.id vk.check.challenger vk.check.round ch)⟩)
  have hl : ((multiHComSubNetPort n).query (.inr ⟨role, .queryOpen (multiHComCheckIds κ
      vk.check.id vk.check.challenger vk.check.round ch)⟩)).length ≤
        (encList encNat (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round
          ch)).length + 16 := by
    change (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor (.inr _)).length ≤ _
    enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields, encHComBackdoor_apply,
      encHComBackdoor_toSum, encFinEnum_fin_apply]
  dsimp only [stepUnit, MultiHComBCKey.check]
  cases ch <;> omega

private theorem isCostBounded_relayVerify (κ : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (ch z : Bool) (log : List ((Fin n × Fin n) × HComBackdoor)) :
    (relayVerify κ C vk ch z log).IsCostBounded (relayCost n)
      ((2 * n + 4) * stepUnit κ (.pubVer vk)) := by
  dsimp only [relayVerify]
  split_ifs
  · refine ((isCostBounded_relayCall (length_openQuery_le κ vk _ _ ch)).bind (m :=
      n * _ + (_ + (_ + (n * _ + _)))) fun r => ?_).mono (le_of_eq (by ring))
    split_ifs
    · exact isCostBounded_confirm rfl
    · exact .pure _ _
  all_goals exact .pure _ _

/-- Deciding whether to broadcast `key` costs at most `(2 * n + 4) * stepUnit κ key`. -/
private theorem isCostBounded_relayEstablish (κ c : ℕ) (C : Finset (Fin n))
    (key : MultiHComBCKey n) (v : MultiHComPubWordState n)
    (log : List ((Fin n × Fin n) × HComBackdoor)) :
    (relayEstablish κ c C key v log).IsCostBounded (relayCost n)
      ((2 * n + 4) * stepUnit κ key) := by
  have hp := length_peer_le κ key
  have hU := Nat.zero_le (n * stepUnit κ key)
  dsimp only [relayEstablish]
  cases v.get key with
  | some _ => exact .pure _ _
  | none =>
    dsimp only
    split_ifs
    · cases key with
      | ackMask vk =>
        dsimp only
        split_ifs
        · exact (isCostBounded_outer (hp vk.verifier).1).bind_pure.mono (by nlinarith)
        · exact .pure _ _
      | challenge ck =>
        exact ((isCostBounded_relaySyncPeers fun j => (hp j).1).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (isCostBounded_outer ((hp ck.sender).2.2.1 false))).mono (by nlinarith)
      | response ck =>
        exact ((isCostBounded_relaySyncPeers fun j => (hp j).1).bind fun _ =>
          (isCostBounded_outer ((hp ck.sender).2.2.1 _)).bind fun _ =>
            (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (isCostBounded_outer ((hp ck.sender).2.2.2 false))).mono (by nlinarith)
      | pubVer vk => exact isCostBounded_relayVerify κ C vk _ _ log
    · exact .pure _ _

/-! ### State growth -/

variable {eB : MultiBCState n ↪ List Bool}

omit [NeZero n] in
private theorem length_state (s : MultiHComBCRelayState n) :
    (encRelayState n eB s).length = 2 * (eB s.bc).length +
      2 * (encFinFn n (encMultiHComPubWordState n) s.view).length +
      (encList (encProd (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n))) encHComBackdoor)
        s.log).length + 2 := by
  enc_len [encRelayState_apply, encRelayStateFields]

omit [NeZero n] in
private theorem length_recordView_le (κ c : ℕ) (i : Fin n) (key : MultiHComBCKey n) (b : Bool)
    (view : Fin n → MultiHComPubWordState n) :
    (encFinFn n (encMultiHComPubWordState n)
      (Function.update view i ((view i).record κ c key b))).length ≤
        (encFinFn n (encMultiHComPubWordState n) view).length +
          2 * (8 * (encMultiHComBCKey n key).length + 16) :=
  length_encFinFn_update_le _ view i _ (length_record_le κ c key b (view i))

section Growth

variable {g : List Bool → ℕ}
  (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
    (eB s).length + g ((multiBCPartyPort n).query (i, x)))

include hIn

private theorem length_emit_le (κ c : ℕ) (key : MultiHComBCKey n) (b : Bool)
    (s : MultiHComBCRelayState n) :
    (encRelayState n eB (emit κ c key b s)).length ≤ (encRelayState n eB s).length +
      (2 * g ((multiBCPartyPort n).query (key.sender, (key.bcSid κ, .broadcast [b]))) +
        4 * (8 * (encMultiHComBCKey n key).length + 16)) := by
  have h1 := hIn key.sender (key.bcSid κ, .broadcast [b]) s.bc
  have h2 := length_recordView_le κ c key.sender key b s.view
  rw [length_state, length_state]
  dsimp only [emit]
  omega

private theorem length_receive_le (κ c : ℕ) (i : Fin n) (key : MultiHComBCKey n)
    (s : MultiHComBCRelayState n) :
    (encRelayState n eB (receive κ c i key s)).length ≤ (encRelayState n eB s).length +
      (2 * g ((multiBCPartyPort n).query (i, (key.bcSid κ, .poll))) +
        4 * (8 * (encMultiHComBCKey n key).length + 16)) := by
  have h1 := hIn i (key.bcSid κ, .poll) s.bc
  rw [length_state, length_state]
  dsimp only [receive]
  cases multiHComBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
  | none =>
    rw [Option.elim_none]
    omega
  | some b =>
    have h2 := length_recordView_le κ c i key b s.view
    rw [Option.elim_some]
    omega

end Growth

omit [NeZero n] in
private theorem length_logBackdoor_le (e : Fin (pairCount n)) (bq : HCom2Backdoor) (P : Prop)
    [Decidable P] (s : MultiHComBCRelayState n) :
    (encRelayState n eB (if P then { s with log := (pairLink e bq.sender, bq.cmd) :: s.log }
      else s)).length ≤ (encRelayState n eB s).length +
        (2 * (encHCom2Backdoor bq).length + 12 * n + 16) := by
  split_ifs
  · have h1 : (pairLink e bq.sender).1.val < n := (pairLink e bq.sender).1.isLt
    have h2 : (pairLink e bq.sender).2.val < n := (pairLink e bq.sender).2.isLt
    rw [length_state, length_state, encList_cons]
    generalize pairLink e bq.sender = link at h1 h2 ⊢
    enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields, encFinEnum_fin_apply]
  · exact Nat.le_add_right _ _

/-! ### One activation -/

/-- One activation of the relay from `s` grows the state by at most `B` and costs at most `B`. -/
private def ActivationBounded (eB : MultiBCState n ↪ List Bool) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : MultiHComBCRealQ n) (s : MultiHComBCRelayState n) (B : ℕ) : Prop :=
  (∀ y ∈ OracleComp.support (((multiHComBCRelay n cap κ C).handle q).run s),
    (encRelayState n eB y.2).length ≤ (encRelayState n eB s).length + B) ∧
  (((multiHComBCRelay n cap κ C).handle q).run s).IsCostBounded (relayCost n) B

private theorem ActivationBounded.mono {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {q : MultiHComBCRealQ n} {s : MultiHComBCRelayState n} {B B' : ℕ}
    (h : ActivationBounded eB cap κ C q s B) (hB : B ≤ B') :
    ActivationBounded eB cap κ C q s B' :=
  ⟨fun y hy => (h.1 y hy).trans (Nat.add_le_add_left hB _), h.2.mono hB⟩

private theorem activation_outer_of_relayOuter {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {q : MultiHComBCNetQ n} {s : MultiHComBCRelayState n} {B : ℕ}
    (hgrow : AllOut (fun s' => (encRelayState n eB s').length ≤ (encRelayState n eB s).length + B)
      (relayOuter κ (cap κ) C q s))
    (hcost : (relayOuter κ (cap κ) C q s).IsCostBounded (relayCost n) B) :
    ActivationBounded eB cap κ C (.inr (.outer q)) s B := by
  refine ⟨fun y hy => ?_, (OracleComp.isCostBounded_map_iff _ _ _).mpr hcost⟩
  obtain ⟨s', hs', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  exact hgrow s' hs'

/-- Activation bound for the routed port of a pairwise session. -/
private theorem activation_pair {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) (s : MultiHComBCRelayState n) :
    ActivationBounded eB cap κ C (.inr (.sub e.succ q)) s
      (4 * ((multiHComSubNetPort n).query q).length + 12 * n + 4 * pairCount n + 32) := by
  have hq := length_sub_le e q
  rcases q with p | bq
  · refine ⟨fun y hy => ?_, (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_relayCall
        ((Nat.add_le_add_right hq 2).trans (by omega))))⟩
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    supp_cases hz [relayPair]
    exact Nat.le_add_right _ _
  · have hw : (encHCom2Backdoor bq).length ≤ ((multiHComSubNetPort n).query (.inr bq)).length := by
      change _ ≤ (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor
        (.inr bq)).length
      enc_len
    refine ⟨fun y hy => ?_, (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_⟩
    · obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      supp_cases hz [relayPair]
      exact (length_logBackdoor_le e bq _ s).trans (by omega)
    · have h : ((multiHComSubNetPort n).query (.inr ⟨bq.sender, probe bq.cmd⟩)).length ≤
          ((multiHComSubNetPort n).query (.inr bq)).length + 4 := by
        have h0 : (encNat 0).length ≤ 4 := by decide
        rcases bq with ⟨role, cmd⟩
        cases cmd <;> dsimp only [probe] <;> change (encSum _ encHCom2Backdoor (.inr _)).length ≤
          (encSum _ encHCom2Backdoor (.inr _)).length + 4 <;> enc_len [encHCom2Backdoor_apply,
            encHCom2BackdoorFields, encHComBackdoor_apply, encHComBackdoor_toSum]
      have hprobe :
          ((multiHComCompNetPort n).query (.sub e (.inr ⟨bq.sender, probe bq.cmd⟩))).length ≤
            ((multiHComSubNetPort n).query (.inr bq)).length + 2 * pairCount n + 6 :=
        (length_sub_le e _).trans (by omega)
      exact ((isCostBounded_relayCall (Nat.add_le_add_right hprobe 2)).bind fun _ =>
        (isCostBounded_relayCall (Nat.add_le_add_right hq 2)).bind_pure).mono (by omega)

section Activation

variable {g : List Bool → ℕ}
  (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
    (eB s).length + g ((multiBCPartyPort n).query (i, x)))

include hIn

/-- Activation bound for the routed port of the broadcast slot. -/
private theorem activation_broadcast (hBack : ∀ bq s, (eB (MultiBCState.onBackdoor bq s).2).length ≤
      (eB s).length + g ((multiBCBackPort n).query bq)) {cap : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin n)} (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
    (s : MultiHComBCRelayState n) :
    ActivationBounded eB cap κ C (.inr (.sub 0 q)) s
      (2 * g (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q)) := by
  refine ⟨fun y hy => ?_, .pure _ _⟩
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
  dsimp only [relayBroadcast]
  rcases q with ⟨i, x⟩ | bq
  · rw [routedPure_inl]
    split_ifs
    · have h := hIn i x s.bc
      rw [length_state, length_state]
      dsimp only [Sum.elim_inl]
      omega
    · exact Nat.le_add_right _ _
  · have h := hBack bq s.bc
    rw [length_state, length_state]
    change 2 * (eB (MultiBCState.onBackdoor bq s.bc).2).length + _ + _ + _ ≤ _
    dsimp only [Sum.elim_inr]
    omega

/-- Activation bound for polling a broadcast session. -/
private theorem activation_recv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} (i : Fin n)
    (key : MultiHComBCKey n) (s : MultiHComBCRelayState n) :
    ActivationBounded eB cap κ C (.inr (.outer (.recv i key))) s
      (2 * g ((multiBCPartyPort n).query (i, (key.bcSid κ, .poll))) +
        4 * (8 * (encMultiHComBCKey n key).length + 16)) := by
  refine activation_outer_of_relayOuter (allOut_pure ?_) (.pure _ _)
  split_ifs
  · exact length_receive_le hIn κ (cap κ) i key s
  · exact Nat.le_add_right _ _

/-- Bound of one broadcast step for `key`. -/
private noncomputable def stepBound (g : List Bool → ℕ) (κ : ℕ) (key : MultiHComBCKey n) : ℕ :=
  (2 * n + 4) * stepUnit κ key +
    (2 * (g ((multiBCPartyPort n).query (key.sender, (key.bcSid κ, .broadcast [false]))) +
      g ((multiBCPartyPort n).query (key.sender, (key.bcSid κ, .broadcast [true])))) +
        4 * (8 * (encMultiHComBCKey n key).length + 16))

/-- Activation bound for one protocol step. -/
private theorem activation_step {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} (q : MultiHComNetQ n)
    (s : MultiHComBCRelayState n) :
    ActivationBounded eB cap κ C (.inr (.outer (.step q))) s
      ((encMultiHComNetQ n q).length + 3 + q.bcKey.elim 0 (stepBound g κ)) := by
  cases hq : q.bcKey with
  | none =>
    refine activation_outer_of_relayOuter ?_ ?_ <;>
      simp only [relayOuter, hq, Option.elim_none] <;> split_ifs
    · exact allOut_bind fun _ => allOut_pure (Nat.le_add_right _ _)
    · exact allOut_pure (Nat.le_add_right _ _)
    · exact (isCostBounded_outer le_rfl).bind_pure
    · exact .pure _ _
  | some key =>
    refine activation_outer_of_relayOuter ?_ ?_ <;>
      simp only [relayOuter, hq, Option.elim_some] <;> split_ifs
    · exact allOut_pure (Nat.le_add_right _ _)
    · intro s' hs'
      obtain ⟨o, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs'
      rcases o with _ | b
      · exact Nat.le_add_right _ _
      · refine (length_emit_le hIn κ (cap κ) key b s).trans (Nat.add_le_add_left ?_ _)
        dsimp only [stepBound]
        cases b <;> omega
    · exact .pure _ _
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isCostBounded_relayEstablish κ (cap κ) C key (s.view key.sender) s.log).mono ?_)
      dsimp only [stepBound]
      omega

end Activation

/-! ### Polynomial bounds -/

private theorem exists_pow_bound {K : Type} {eK : K ↪ List Bool} {F : ℕ × K → ℕ}
    (hF : PolyBounded (fun x => (encProd encUnary eK x).length) F) :
    ∃ c e, ∀ κ k m, (eK k).length ≤ m + 4 → F (κ, k) ≤ c * (κ + m + 1) ^ e := by
  obtain ⟨c, e, h⟩ := hF.exists_le
  refine ⟨c * 6 ^ e, e, fun κ k m hk => (h (κ, k)).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ e)
  enc_len

private theorem polyBounded_call {g : List Bool → ℕ} (hg : PolyBounded List.length g) {K : Type}
    {eK : K ↪ List Bool} {i : ℕ × K → Fin n} {key : ℕ × K → MultiHComBCKey n}
    {x : ℕ × K → Option (List Bool)}
    (hi : ComputableInPolyTime i (encProd encUnary eK) (encFinEnum (Fin n)))
    (hkey : ComputableInPolyTime key (encProd encUnary eK) (encMultiHComBCKey n))
    (hx : ComputableInPolyTime x (encProd encUnary eK) (encSilentOption encBits)) :
    PolyBounded (fun y => (encProd encUnary eK y).length) fun y => g ((multiBCPartyPort n).query
      (i y, ((key y).bcSid y.1, (BroadcastInput.equivOption (List Bool)).symm (x y)))) :=
  hg.comp (computable_bcInput hi
    (computable_bcSid (κ := fun y : ℕ × K => y.1) (by realize_ppt) hkey) hx).polyBounded_length

omit [NeZero n] in
private theorem polyBounded_stepUnit : PolyBounded
    (fun x : ℕ × MultiHComBCKey n => (encProd encUnary (encMultiHComBCKey n) x).length)
    fun x => stepUnit x.1 x.2 := by
  have hkey := (ComputableInPolyTime.snd encUnary (encMultiHComBCKey n)).polyBounded_length
  have hids (b : Bool) := (computable_checkKey_checkIds (encIn := encProd encUnary
    (encMultiHComBCKey n)) (κ := fun x => x.1) (ck := fun x => x.2.check) (ch := fun _ => b)
    (by realize_ppt) (by realize_ppt) (.const b)).polyBounded_length
  have h0 := hids false
  have h1 := hids true
  dsimp only [stepUnit]
  growth_poly [hkey, h0, h1]

private theorem polyBounded_stepBound {g : List Bool → ℕ} (hg : PolyBounded List.length g) :
    PolyBounded (fun x : ℕ × MultiHComBCKey n =>
      (encProd encUnary (encMultiHComBCKey n) x).length) fun x => stepBound g x.1 x.2 := by
  have hkey := (ComputableInPolyTime.snd encUnary (encMultiHComBCKey n)).polyBounded_length
  have hcall (b : Bool) := polyBounded_call (n := n) hg (eK := encMultiHComBCKey n)
    (i := fun x => x.2.sender) (key := fun x => x.2) (x := fun _ => some [b]) (by realize_ppt)
    (.snd _ _) (.const _)
  have hf := hcall false
  have ht := hcall true
  have hu := polyBounded_stepUnit (n := n)
  exact ((PolyBounded.const _).mul hu).add (((PolyBounded.const 2).mul (hf.add ht)).add
    ((PolyBounded.const 4).mul (((PolyBounded.const 8).mul hkey).add (.const 16))))

private theorem length_outer_le_real (q : MultiHComBCNetQ n) :
    (encMultiHComBCNetQ n q).length ≤
      ((multiHComBCRealNetPort n).query (.inr (.outer q))).length := by
  change _ ≤ (encSum (multiHComPartyPort n).query (multiHComBCCompNetPort n).query
    (.inr (.outer q))).length
  have h : ((multiHComBCCompNetPort n).query (.outer q)).length =
      (encMultiHComBCNetQ n q).length + 1 := rfl
  enc_len [h]

private theorem length_sub_le_real (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j)) :
    ((multiHComBCSubNetPort n j).query q).length ≤
      ((multiHComBCRealNetPort n).query (.inr (.sub j q))).length := by
  change _ ≤ (encSum (multiHComPartyPort n).query (multiHComBCCompNetPort n).query
    (.inr (.sub j q))).length
  have h : ((multiHComBCCompNetPort n).query (.sub j q)).length = (encProd
      (encFinite (Fin (pairCount n + 1))) encBits (j, (multiHComBCSubNetPort n j).query q)).length
        + 1 := rfl
  rw [length_encProd] at h
  enc_len [h]

private theorem polyBounded_recvBound {g : List Bool → ℕ} (hg : PolyBounded List.length g) :
    PolyBounded (fun x : ℕ × (Fin n × MultiHComBCKey n) =>
      (encProd encUnary (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n)) x).length) fun x =>
        2 * g ((multiBCPartyPort n).query (x.2.1, (x.2.2.bcSid x.1, .poll))) +
          4 * (8 * (encMultiHComBCKey n x.2.2).length + 16) := by
  have hk : ComputableInPolyTime (fun x : ℕ × (Fin n × MultiHComBCKey n) => x.2.2)
      (encProd encUnary (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n)))
      (encMultiHComBCKey n) := by realize_ppt
  have hcall := polyBounded_call (n := n) hg
    (eK := encProd (encFinEnum (Fin n)) (encMultiHComBCKey n)) (i := fun x => x.2.1)
    (key := fun x => x.2.2) (x := fun _ => none) (by realize_ppt) hk (.const _)
  exact ((PolyBounded.const 2).mul hcall).add ((PolyBounded.const 4).mul
    (((PolyBounded.const 8).mul hk.polyBounded_length).add (.const 16)))

/-- For every state, one activation of the relay by `q` grows the state and sends requests by at
most a fixed polynomial in the security parameter and the length of `q`. The broadcast state may be
encoded by any `eB` whose transitions grow it by a polynomial in the request length. -/
theorem exists_relay_bounds (cap : ℕ → ℕ) {g : List Bool → ℕ} (hg : PolyBounded List.length g)
    (hIn : ∀ i x s, (eB (MultiBCState.onInput i x s).2).length ≤
      (eB s).length + g ((multiBCPartyPort n).query (i, x)))
    (hBack : ∀ bq s, (eB (MultiBCState.onBackdoor bq s).2).length ≤
      (eB s).length + g ((multiBCBackPort n).query bq)) :
    ∃ c e : ℕ, ∀ (κ : ℕ) (C : Finset (Fin n)) (q : MultiHComBCRealQ n)
      (s : MultiHComBCRelayState n),
      (∀ y ∈ OracleComp.support (((multiHComBCRelay n cap κ C).handle q).run s),
        (encRelayState n eB y.2).length ≤ (encRelayState n eB s).length +
          c * (κ + ((multiHComBCRealNetPort n).query q).length + 1) ^ e) ∧
      OracleComp.IsCostBounded (WordInterface.net (multiHComRealNetPort n)).requestCost
        (((multiHComBCRelay n cap κ C).handle q).run s)
        (c * (κ + ((multiHComBCRealNetPort n).query q).length + 1) ^ e) := by
  obtain ⟨c₁, e₁, h₁⟩ := exists_pow_bound (polyBounded_stepBound (n := n) hg)
  obtain ⟨c₂, e₂, h₂⟩ := exists_pow_bound (polyBounded_recvBound (n := n) hg)
  obtain ⟨c₃, e₃, h₃⟩ := hg.exists_le
  let K := 12 * n + 4 * pairCount n + 40
  refine ⟨c₁ + c₂ + 2 * c₃ + K, e₁ + e₂ + e₃ + 1, fun κ C q s => ?_⟩
  generalize hm : ((multiHComBCRealNetPort n).query q).length = m
  have hpow {b : ℕ} (hb : b ≤ e₁ + e₂ + e₃ + 1) :
      (κ + m + 1) ^ b ≤ (κ + m + 1) ^ (e₁ + e₂ + e₃ + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hb
  have hX := pow_one (κ + m + 1) ▸ hpow (b := 1) (by omega)
  have h₁' := Nat.mul_le_mul_left c₁ (hpow (b := e₁) (by omega))
  have h₂' := Nat.mul_le_mul_left c₂ (hpow (b := e₂) (by omega))
  have h₃' := Nat.mul_le_mul_left c₃ (hpow (b := e₃) (by omega))
  generalize (κ + m + 1) ^ (e₁ + e₂ + e₃ + 1) = Y at *
  have hK : 12 * n + 4 * pairCount n + 32 + 4 * m ≤ K * Y := by
    have h := Nat.le_mul_of_pos_right (12 * n + 4 * pairCount n + 32) (by omega : 0 < Y)
    dsimp only [K]
    nlinarith
  have hsplit : (c₁ + c₂ + 2 * c₃ + K) * Y = c₁ * Y + c₂ * Y + 2 * (c₃ * Y) + K * Y := by ring
  suffices h : ∃ B, ActivationBounded eB cap κ C q s B ∧ B ≤ (c₁ + c₂ + 2 * c₃ + K) * Y from
    h.elim fun _ ⟨hb, hB⟩ => hb.mono hB
  rw [hsplit]
  rcases q with p | ((q | ⟨i, key⟩) | ⟨j, q⟩)
  · refine ⟨0, ⟨fun y hy => ?_, .pure _ _⟩, Nat.zero_le _⟩
    exact (OracleComp.eq_of_mem_supportWith_pure hy).symm ▸ Nat.le_refl _
  · have hq := (length_outer_le_real (n := n) (.step q)).trans_eq hm
    have hl : (encMultiHComBCNetQ n (.step q)).length = (encMultiHComNetQ n q).length + 1 := rfl
    refine ⟨_, activation_step hIn q s, ?_⟩
    cases hkey : q.bcKey with
    | none =>
      rw [Option.elim_none]
      omega
    | some key =>
      have hk : _ ≤ c₁ * (κ + m + 1) ^ e₁ :=
        h₁ κ key m ((length_multiHComNetQ_bcKey_le hkey).trans (by omega))
      dsimp only at hk
      rw [Option.elim_some]
      omega
  · have hq := (length_outer_le_real (n := n) (.recv i key)).trans_eq hm
    have hl : (encMultiHComBCNetQ n (.recv i key)).length =
      (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n) (i, key)).length + 1 := rfl
    have hk : _ ≤ c₂ * (κ + m + 1) ^ e₂ := h₂ κ (i, key) m (by omega)
    dsimp only at hk
    exact ⟨_, activation_recv hIn i key s, by omega⟩
  · have hq := (length_sub_le_real j q).trans_eq hm
    cases j using Fin.cases with
    | zero =>
      have hw : (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q).length ≤ m :=
        (by rcases q with q | q <;> exact Nat.le_succ _ : _ ≤ _).trans hq
      have hg := (h₃ (Sum.elim (multiBCPartyPort n).query (multiBCBackPort n).query q)).trans
        (Nat.mul_le_mul_left c₃ (Nat.pow_le_pow_left (by omega : _ ≤ κ + m + 1) e₃))
      exact ⟨_, activation_broadcast hIn hBack q s, by omega⟩
    | succ e =>
      have hw : ((multiHComSubNetPort n).query q).length ≤ m := hq
      exact ⟨_, activation_pair e q s, by omega⟩

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
