/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimClean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Tactic.EncLen

/-!
# Additive Reserve-Growth Bound for Lowered `pakeToApakeSim`

This module proves the additive bound `pakeToApakeSim_handle_growth` on `simResLen` (defined in
`SimClean.lean`) for one lowered activation of `pakeToApakeSim` over
`WordInterface.net apakeIdealNetPort` under a decoded-reply length bound `R` for words of length at
most `lim`. In particular, the `.testPwd` step uses the `16 * |cl.uid|` drop in `2 * simReserve`
when a `.fresh` client session closes to pay for the one-shot copy of `cl.uid` into `files` under
`serverCorrupt = true`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSim_handle_growth`: combined additive
  reserve-encoded growth bound for one lowered activation of `pakeToApakeSim` from any
  `SimCleanInv` state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (assocWeightSum assocWeightSum_upsertAssoc_of_none
  assocWeightSum_upsertAssoc_of_some)

private abbrev simLift (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ProbOracleComp APAKEIdealNetSpec (APAKEIdealNetSpec q) :=
  ProbOracleComp.query q

private abbrev simIface := WordInterface.net apakeIdealNetPort

private abbrev IdealReplyBound (lim R : ℕ) : Prop :=
  ∀ u : List Bool, u.length ≤ lim →
    (apakeIdealNetPort.reply (apakeIdealNetPort.replyDecoder.decode u)).length ≤ R

private theorem sim_pure_le {α : Type} {lim B : ℕ} {y : α × PAKEtoAPAKESimState}
    {a : α} {s' : PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith simIface lim (pure (a, s'))))
    (h : simResLen s' ≤ B) : simResLen y.2 ≤ B :=
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ h

private theorem sim_addPakeKey_le (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    simResLen (s.addPakeKey k) ≤ simResLen s + (2 * (encPAKESessionKey k).length + 1) := by
  have h := length_addPakeKey_le s k
  have hr : simReserve (s.addPakeKey k) = simReserve s := by
    dsimp only [PAKEtoAPAKESimState.addPakeKey]
    split_ifs <;> rfl
  simp only [simResLen, length_encWithReserve, hr]
  omega

private theorem sim_flushServerKeys_le (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    simResLen (s.flushServerKeys views) ≤ simResLen s + (encAPAKESessionViews views).length := by
  induction views generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons e t ih =>
    have h1 : simResLen (if e.1.party = 0 then s.addPakeKey e.1 else s) ≤
        simResLen s + (2 * (encPAKESessionKey e.1).length + 1) := by
      split_ifs
      · exact sim_addPakeKey_le s e.1
      · exact Nat.le_add_right _ _
    have h2 := ih (if e.1.party = 0 then s.addPakeKey e.1 else s)
    have he : (encPAKESessionKey e.1).length ≤
        (encProd encPAKESessionKey encAPAKESessionView e).length := by enc_len
    simp only [PAKEtoAPAKESimState.flushServerKeys, List.foldl_cons, encAPAKESessionViews,
      length_encList, List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem sim_setServer_some_le {s : PAKEtoAPAKESimState} {sid : PAKESessionId}
    {r : SimServerRec} (r' : SimServerRec) (d : ℕ) (hr : s.getServer sid = some r)
    (hd : (encSimServerRec r').length ≤ (encSimServerRec r).length + d) :
    simResLen (s.setServer sid r') ≤ simResLen s + 4 * d := by
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encSimServerRec) r' hr
  have hp : (encProd encPAKESessionId encSimServerRec (sid, r')).length ≤
      (encProd encPAKESessionId encSimServerRec (sid, r)).length + d := by enc_len
  simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
    PAKEtoAPAKESimState.setServer, encSimServers] at hl ⊢
  omega

private theorem sim_setClient_same_le {s : PAKEtoAPAKESimState} {sid : PAKESessionId}
    {r : SimClientRec} (r' : SimClientRec) (d : ℕ) (hr : s.getClient sid = some r)
    (hu : r'.uid = r.uid) (hst : r'.pakeStatus = r.pakeStatus)
    (hd : (encSimClientRec r').length ≤ (encSimClientRec r).length + d) :
    simResLen (s.setClient sid r') ≤ simResLen s + 4 * d := by
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encSimClientRec) r' hr
  have hp : (encProd encPAKESessionId encSimClientRec (sid, r')).length ≤
      (encProd encPAKESessionId encSimClientRec (sid, r)).length + d := by enc_len
  have hw := assocWeightSum_upsertAssoc_of_some
    (fun (_ : PAKESessionId) (cl : SimClientRec) =>
      if cl.pakeStatus == .fresh then cl.uid.raw.length else 0) r' hr
  simp only [hu, hst] at hw
  simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
    PAKEtoAPAKESimState.setClient, encSimClients] at hl ⊢
  omega

private theorem sim_setClient_closeFresh_le {s : PAKEtoAPAKESimState} {sid : PAKESessionId}
    {cl : SimClientRec} (st : PAKEStatus) (hr : s.getClient sid = some cl)
    (hf : cl.pakeStatus = .fresh) (hne : st ≠ .fresh) :
    simResLen (s.setClient sid { cl with pakeStatus := st }) + 16 * cl.uid.raw.length ≤
      simResLen s + 16 := by
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encSimClientRec)
    { cl with pakeStatus := st } hr
  have h1 := length_encSimSessTuple cl.uid cl.salt st cl.pakeBundle cl.confirmed
  have h2 := length_encSimSessTuple cl.uid cl.salt cl.pakeStatus cl.pakeBundle cl.confirmed
  have hst := length_encPAKEStatus_le st
  have hd : (encSimClientRec { cl with pakeStatus := st }).length ≤
      (encSimClientRec cl).length + 4 := by
    change (encSimSessTuple (cl.uid, cl.salt, st, cl.pakeBundle, cl.confirmed)).length ≤
      (encSimSessTuple (cl.uid, cl.salt, cl.pakeStatus, cl.pakeBundle, cl.confirmed)).length + 4
    omega
  have hp : (encProd encPAKESessionId encSimClientRec (sid, { cl with pakeStatus := st })).length ≤
      (encProd encPAKESessionId encSimClientRec (sid, cl)).length + 4 := by enc_len
  have hw := assocWeightSum_upsertAssoc_of_some
    (fun (_ : PAKESessionId) (c : SimClientRec) =>
      if c.pakeStatus == .fresh then c.uid.raw.length else 0) { cl with pakeStatus := st } hr
  simp only [hf, beq_self_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at hw
  simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
    PAKEtoAPAKESimState.setClient, encSimClients] at hl ⊢
  omega

private theorem sessionList_len_of_lowerWith {lim R : ℕ} (hR : IdealReplyBound lim R)
    {bq : APAKEBackQ (List Bool)} {views : List (PAKESessionKey × APAKESessionView)}
    (h : some (.sessionList views) ∈ OracleComp.support
      (ProbOracleComp.lowerWith simIface lim (queryIdealBackdoor simLift bq))) :
    (encAPAKESessionViews views).length ≤ R := by
  dsimp only [queryIdealBackdoor] at h
  obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  have heq := WordInterface.eq_of_mem_lowerWith_pure hret
  obtain ⟨u, hu, hdec⟩ := simIface.exists_word_of_mem_support_lowerWith_query lim (.inr bq) hr
  have hle : (apakeIdealNetPort.reply r).length ≤ R := hdec ▸ hR u hu
  cases r with
  | inl _ => cases heq
  | inr br =>
    cases heq
    have htag : (apakeIdealNetPort.reply (.inr (.sessionList views))).length =
        (encAPAKESessionViews views).length + 4 := by
      change (true :: true :: true :: false :: encAPAKESessionViews views).length = _
      simp only [List.length_cons]
    omega

private theorem uid_len_le_of_views_lookup {views : List (PAKESessionKey × APAKESessionView)}
    {k : PAKESessionKey} {v : APAKESessionView} (h : views.lookup k = some v) :
    v.uid.raw.length ≤ (encAPAKESessionViews views).length := by
  have hv := length_le_encList_of_lookup_some encPAKESessionKey encAPAKESessionView h
  have hu : v.uid.raw.length ≤ (encAPAKESessionView v).length := by
    have : (encAPAKEUserId v.uid).length = v.uid.raw.length := rfl
    change _ ≤ (encProd encAPAKEUserId (encProd encPAKEStatus encBool)
      (v.uid, v.status, v.completed)).length
    enc_len
  exact hu.trans hv

private theorem simEnsureFile_growth {saltLen outLen : ℕ → ℕ} {κ lim : ℕ}
    (uid : APAKEUserId) {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : Option SimFileRec × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s))) :
    simResLen y.2 ≤ simResLen s + 8 * uid.raw.length + 8 * saltLen κ + 4 * outLen κ + 12 := by
  dsimp only [simEnsureFile] at hy
  cases hf : s.getFile uid with
  | some _ =>
    rw [hf] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only
    omega
  | none =>
    rw [hf] at hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    split at hy
    · obtain ⟨sa, hsa, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨rw, hrw, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have hsa' := mem_support_of_lowerWith_sample hsa
      have hrw' := mem_support_of_lowerWith_sample hrw
      rw [BitString.eval_uniformBits, hs.1] at hsa' hrw'
      have l1 := BitString.length_of_mem_support_uniformList hsa'
      have l2 := BitString.length_of_mem_support_uniformList hrw'
      have hl := length_encList_upsertAssoc_of_none (encProd encAPAKEUserId encSimFileRec)
        { salt := sa, rw := rw } hf
      have he : (encProd encAPAKEUserId encSimFileRec (uid, { salt := sa, rw := rw })).length =
          2 * uid.raw.length + 2 * sa.length + rw.length + 2 := by
        have : (encAPAKEUserId uid).length = uid.raw.length := rfl
        change (encProd encAPAKEUserId (encProd encBits encBits) (uid, (sa, rw))).length = _
        enc_len
      simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
        PAKEtoAPAKESimState.setFile, encSimFiles] at hl ⊢
      omega
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      dsimp only
      omega

private theorem simEnsureServer_growth {saltLen outLen : ℕ → ℕ} {κ lim R : ℕ}
    (hR : IdealReplyBound lim R) (sid : PAKESessionId) {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s)
    {y : Option SimServerRec × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s))) :
    simResLen y.2 ≤ simResLen s + 8 * sid.raw.length + 17 * R +
      16 * saltLen κ + 4 * outLen κ + 54 := by
  dsimp only [simEnsureServer] at hy
  cases hsc : s.serverCorrupt <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hy <;>
    try exact sim_pure_le hy (by omega)
  cases hgs : s.getServer sid <;> rw [hgs] at hy <;> try exact sim_pure_le hy (by omega)
  obtain ⟨br, hbr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  split at hy
  · rename_i views
    have hvR := sessionList_len_of_lowerWith hR hbr
    obtain ⟨hsp, hfs, -, hss, -⟩ := flushServerKeys_fields s views
    have hflL := sim_flushServerKeys_le s views
    have hs₀ : SimCleanInv saltLen outLen κ (s.flushServerKeys views) :=
      ⟨hsp.trans hs.1, hfs.symm ▸ hs.2⟩
    split at hy
    · rename_i view hlk
      obtain ⟨⟨mf, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      refine sim_pure_le hy ?_
      have huR := (uid_len_le_of_views_lookup hlk).trans hvR
      have hg₁ := simEnsureFile_growth view.uid hs₀ h₁
      obtain ⟨-, hss₁, -, hmf⟩ := simEnsureFile_post view.uid hs₀
        (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)
      have hgs₁ : s₁.getServer sid = none := by
        change s₁.serverSessions.lookup sid = none
        rw [hss₁, hss]
        exact hgs
      have hset : ∀ sa : List Bool, sa.length ≤ saltLen κ →
          simResLen (s₁.setServer sid { uid := view.uid, salt := sa }) ≤
            simResLen s + 8 * sid.raw.length + 17 * R + 16 * saltLen κ + 4 * outLen κ + 54 := by
        intro sa hsa
        have hl := length_encList_upsertAssoc_of_none
          (encProd encPAKESessionId encSimServerRec) { uid := view.uid, salt := sa } hgs₁
        have hrt := length_encSimSessTuple view.uid sa .fresh none false
        have hst := length_encPAKEStatus_le .fresh
        have hrL : (encSimServerRec { uid := view.uid, salt := sa }).length ≤
            2 * view.uid.raw.length + 2 * sa.length + 9 := by
          change (encSimSessTuple (view.uid, sa, .fresh, none, false)).length ≤ _
          simp only [encOptBundle, encSilentOption_none, List.length_nil] at hrt
          omega
        have he : (encProd encPAKESessionId encSimServerRec
            (sid, { uid := view.uid, salt := sa })).length ≤
            2 * sid.raw.length + 2 * view.uid.raw.length + 2 * sa.length + 10 := by
          have : (encPAKESessionId sid).length = sid.raw.length := rfl
          enc_len
        simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
          PAKEtoAPAKESimState.setServer, encSimServers] at hl hg₁ hflL ⊢
        omega
      cases mf with
      | none => exact hset [] (Nat.zero_le _)
      | some f => exact hset f.salt (hmf f rfl).1
    · exact sim_pure_le hy (by omega)
  · exact sim_pure_le hy (by omega)

private theorem simHandleOuterNet_deliverSalt_growth {saltLen outLen : ℕ → ℕ} {lim R : ℕ}
    (hR : IdealReplyBound lim R) (sid : PAKESessionId) (salt : List Bool)
    (s : PAKEtoAPAKESimState) {y : PAKEtoAPAKENetR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q)
        (.deliverSalt sid salt) s))) :
    simResLen y.2 ≤ simResLen s + 10 * sid.raw.length + 8 * salt.length + 25 * R + 49 := by
  dsimp only [simHandleOuterNet] at hy
  cases hcc : s.clientCorrupt <;> simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hy <;>
    try exact sim_pure_le hy (by omega)
  cases hgc : s.getClient sid <;> rw [hgc] at hy <;> try exact sim_pure_le hy (by omega)
  obtain ⟨br, hbr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  split at hy
  · rename_i views
    have hvR := sessionList_len_of_lowerWith hR hbr
    have hflL := sim_flushServerKeys_le s views
    split at hy
    · rename_i view hlk
      refine sim_pure_le hy ?_
      have huR := (uid_len_le_of_views_lookup hlk).trans hvR
      obtain ⟨-, -, -, -, hcs⟩ := flushServerKeys_fields s views
      have hgc₁ : (s.flushServerKeys views).getClient sid = none := by
        change (s.flushServerKeys views).clientSessions.lookup sid = none
        rw [hcs]
        exact hgc
      let r : SimClientRec := { uid := view.uid, salt := salt }
      have hl := length_encList_upsertAssoc_of_none
        (encProd encPAKESessionId encSimClientRec) r hgc₁
      have hw := assocWeightSum_upsertAssoc_of_none
        (fun (_ : PAKESessionId) (cl : SimClientRec) =>
          if cl.pakeStatus == .fresh then cl.uid.raw.length else 0) r hgc₁
      have hrt := length_encSimSessTuple view.uid salt .fresh none false
      have hst := length_encPAKEStatus_le .fresh
      have hrL : (encSimClientRec r).length ≤ 2 * view.uid.raw.length + 2 * salt.length + 9 := by
        change (encSimSessTuple (view.uid, salt, .fresh, none, false)).length ≤ _
        simp only [encOptBundle, encSilentOption_none, List.length_nil] at hrt
        omega
      have he : (encProd encPAKESessionId encSimClientRec (sid, r)).length ≤
          2 * sid.raw.length + 2 * view.uid.raw.length + 2 * salt.length + 10 := by
        have : (encPAKESessionId sid).length = sid.raw.length := rfl
        enc_len
      have hadd := sim_addPakeKey_le ((s.flushServerKeys views).setClient sid r)
        { party := 1, sid := sid }
      have hk := length_encPAKESessionKey_le { party := 1, sid := sid }
      have hsc : simResLen ((s.flushServerKeys views).setClient sid r) ≤
          simResLen (s.flushServerKeys views) + 8 * sid.raw.length + 24 * view.uid.raw.length +
            8 * salt.length + 42 := by
        simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
          PAKEtoAPAKESimState.setClient, encSimClients, r, beq_self_eq_true,
          ↓reduceIte] at hl hw he ⊢
        omega
      dsimp only [r] at hadd hsc hk ⊢
      omega
    · exact sim_pure_le hy (by omega)
  · exact sim_pure_le hy (by omega)

private theorem simHandleOuterNet_growth {saltLen outLen : ℕ → ℕ} {κ lim R : ℕ}
    (hR : IdealReplyBound lim R) (nq : PAKEtoAPAKENetQ) {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s) {y : PAKEtoAPAKENetR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s))) :
    simResLen y.2 ≤ simResLen s + 24 * (pakeToApakeOuterNetPort.query nq).length +
      32 * R + 16 * saltLen κ + 4 * outLen κ + 80 := by
  have hq := outerNetQSize_le_query nq
  cases nq with
  | deliverSalt sid salt =>
    dsimp only [outerNetQSize] at hq
    exact (simHandleOuterNet_deliverSalt_growth hR sid salt s hy).trans (by omega)
  | deliverRegister _ | readClientConfirm _ =>
    dsimp only [simHandleOuterNet] at hy
    repeat' first | split at hy | obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    all_goals exact sim_pure_le hy (by omega)
  | readPwdFile uid =>
    dsimp only [simHandleOuterNet, outerNetQSize] at hy hq
    split_ifs at hy <;> try exact sim_pure_le hy (by omega)
    obtain ⟨w, hw, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact sim_pure_le hy ((simEnsureFile_growth uid hs hw).trans (by omega))
  | readServerSalt sid | readServerConfirm sid =>
    dsimp only [simHandleOuterNet, outerNetQSize] at hy hq
    split_ifs at hy <;> try exact sim_pure_le hy (by omega)
    obtain ⟨w, hw, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact sim_pure_le hy ((simEnsureServer_growth hR sid hs hw).trans (by omega))
  | deliverServerConfirm sid _ =>
    dsimp only [simHandleOuterNet, outerNetQSize] at hy hq
    cases hcc : s.clientCorrupt <;> simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact sim_pure_le hy (by omega)
    cases hgc : s.getClient sid <;> rw [hgc] at hy <;> try exact sim_pure_le hy (by omega)
    rename_i cl
    dsimp only at hy
    have hm := sim_setClient_same_le { cl with confirmed := true } 0 hgc rfl rfl
      ((length_encSimSessTuple ..).trans (length_encSimSessTuple ..).symm).le
    cases hcf : cl.confirmed <;> simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact sim_pure_le hy (by omega)
    cases hcb : cl.pakeBundle <;> rw [hcb] at hy hm <;> try exact sim_pure_le hy (by omega)
    cases hcs : cl.pakeStatus <;> rw [hcs] at hy hm <;> dsimp only at hy
    · obtain ⟨w, hw, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      have hg := simEnsureServer_growth hR sid (s := s.setClient sid _) hs hw
      exact sim_pure_le hy (by omega)
    all_goals
      obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      exact sim_pure_le hy (by omega)
  | deliverClientConfirm sid _ =>
    dsimp only [simHandleOuterNet, outerNetQSize] at hy hq
    cases hsc : s.serverCorrupt <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact sim_pure_le hy (by omega)
    obtain ⟨⟨msv, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have hg := simEnsureServer_growth hR sid hs h₁
    have hget := (simEnsureServer_post sid hs
      (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)).2.2
    dsimp only at hg hget
    cases msv <;> dsimp only at hy <;> try exact sim_pure_le hy (by omega)
    rename_i sv
    have hm := sim_setServer_some_le { sv with confirmed := true } 0 (hget sv rfl)
      ((length_encSimSessTuple ..).trans (length_encSimSessTuple ..).symm).le
    repeat' first | split at hy | obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    all_goals exact sim_pure_le hy (by omega)

private theorem simHandlePakeBackdoor_testPwd_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ lim R : ℕ}
    (hR : IdealReplyBound lim R) (sid : PAKESessionId) (p : Fin 2) (rwG : List Bool)
    {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : PAKEBackR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
        (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
        (.testPwd sid p rwG) s))) :
    simResLen y.2 ≤ simResLen s + 8 * sid.raw.length + 17 * R +
      16 * saltLen κ + 4 * outLen κ + 70 := by
  dsimp only [simHandlePakeBackdoor] at hy
  by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte] at hy
  · obtain ⟨⟨msv, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have hg := simEnsureServer_growth hR sid hs h₁
    have hget := (simEnsureServer_post sid hs
      (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)).2.2
    dsimp only at hg
    cases msv <;> dsimp only at hy <;> try exact sim_pure_le hy (by omega)
    rename_i sv
    have hupd : ∀ st : PAKEStatus,
        simResLen (s₁.setServer sid { sv with pakeStatus := st }) ≤ simResLen s₁ + 16 :=
      fun st => sim_setServer_some_le { sv with pakeStatus := st } 4 (hget sv rfl) (by
        have := length_encPAKEStatus_le st
        change (encSimSessTuple (sv.uid, sv.salt, st, sv.pakeBundle, sv.confirmed)).length ≤
          (encSimSessTuple (sv.uid, sv.salt, sv.pakeStatus, sv.pakeBundle, sv.confirmed)).length + 4
        simp only [length_encSimSessTuple]
        omega)
    repeat' first | split at hy | obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    all_goals first
      | exact sim_pure_le hy (by omega)
      | exact sim_pure_le hy ((hupd _).trans (by omega))
  · cases hgc : s.getClient sid <;> rw [hgc] at hy <;> try exact sim_pure_le hy (by omega)
    rename_i cl
    dsimp only at hy
    cases hgd : cl.pakeStatus == .fresh && cl.pakeBundle.isNone <;>
      simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hy <;> try exact sim_pure_le hy (by omega)
    have hfr : cl.pakeStatus = .fresh := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hgd).1
    have hclose : ∀ {s' : PAKEtoAPAKESimState} {B : ℕ} (st : PAKEStatus),
        s'.clientSessions = s.clientSessions → st ≠ .fresh →
        simResLen s' + 16 ≤ B + 16 * cl.uid.raw.length →
        simResLen (s'.setClient sid { cl with pakeStatus := st }) ≤ B :=
      fun {s' _} st hc hne hB => by
        have h := sim_setClient_closeFresh_le st (by
          change s'.clientSessions.lookup sid = some cl
          rw [hc]
          exact hgc) hfr hne
        omega
    cases hsc : s.serverCorrupt <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hy
    · repeat' first | split at hy | obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      all_goals
        exact sim_pure_le hy (hclose _ rfl (by decide) (by omega))
    · obtain ⟨⟨mf, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      have hg := simEnsureFile_growth cl.uid hs h₁
      obtain ⟨-, -, hc₁, -⟩ := simEnsureFile_post cl.uid hs
        (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)
      dsimp only at hg hc₁ hy
      repeat' first | split at hy | obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      all_goals
        exact sim_pure_le hy (hclose _ hc₁ (by decide) (by omega))

private theorem simHandlePakeBackdoor_newKey_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ lim R : ℕ}
    (hR : IdealReplyBound lim R) (sid : PAKESessionId) (p : Fin 2) (c? : Option PAKEKeyBundle)
    {s : PAKEtoAPAKESimState} (hs : SimCleanInv saltLen outLen κ s)
    {y : PAKEBackR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
        (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
        (.newKey sid p c?) s))) :
    simResLen y.2 ≤ simResLen s + 8 * sid.raw.length +
      8 * (c?.map fun c => (encPAKEKeyBundle c).length).getD 0 +
      17 * R + 16 * saltLen κ + 4 * outLen κ + 16 * keyLen κ + 24 * kcLen κ + 78 := by
  have hrun : ∀ {st : PAKEStatus} {sp : ℕ} {k : PAKEKeyBundle → PAKEBackR × PAKEtoAPAKESimState}
      {B : ℕ}, sp = κ →
      (∀ b, (encPAKEKeyBundle b).length ≤
        (c?.map fun c => (encPAKEKeyBundle c).length).getD 0 + 2 * keyLen κ + 3 * kcLen κ + 2 →
        simResLen (k b).2 ≤ B) →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith simIface lim (match st, c? with
        | .compromised, some c => pure c >>= fun b => pure (k b)
        | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen sp) >>=
            fun b => pure (k b))) →
      simResLen y.2 ≤ B := by
    intro st sp k B hsp hk hr
    split at hr
    · obtain ⟨b, hb, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hr
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hb
      exact sim_pure_le hr (hk b (by
        simp only [Option.map_some, Option.getD_some]
        omega))
    · obtain ⟨b, hb, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hr
      obtain ⟨l1, l2, l3⟩ := lengths_of_mem_support_sampleKeyBundle
        (hsp ▸ mem_support_of_lowerWith_sample hb)
      exact sim_pure_le hr (hk b (by
        rw [length_encPAKEKeyBundle]
        omega))
  dsimp only [simHandlePakeBackdoor] at hy
  by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte] at hy
  · obtain ⟨⟨msv, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have hg := simEnsureServer_growth hR sid hs h₁
    obtain ⟨hi₁, -, hget⟩ := simEnsureServer_post sid hs
      (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)
    dsimp only at hg hget
    cases msv <;> dsimp only at hy <;> try exact sim_pure_le hy (by omega)
    rename_i sv
    cases hsb : sv.pakeBundle.isSome <;> simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact sim_pure_le hy (by omega)
    refine hrun hi₁.1 (fun b hbL => ?_) hy
    have hm := sim_setServer_some_le { sv with pakeBundle := some b }
      (2 * (encPAKEKeyBundle b).length + 2) (hget sv rfl) (by
        change (encSimSessTuple (sv.uid, sv.salt, sv.pakeStatus, some b, sv.confirmed)).length ≤
          (encSimSessTuple (sv.uid, sv.salt, sv.pakeStatus, sv.pakeBundle, sv.confirmed)).length + _
        simp only [length_encSimSessTuple, encOptBundle, encSilentOption_some, List.length_cons]
        omega)
    dsimp only
    omega
  · cases hgc : s.getClient sid <;> rw [hgc] at hy <;> try exact sim_pure_le hy (by omega)
    rename_i cl
    dsimp only at hy
    cases hcb : cl.pakeBundle.isSome <;> simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact sim_pure_le hy (by omega)
    refine hrun hs.1 (fun b hbL => ?_) hy
    have hm := sim_setClient_same_le { cl with pakeBundle := some b }
      (2 * (encPAKEKeyBundle b).length + 2) hgc rfl rfl (by
        change (encSimSessTuple (cl.uid, cl.salt, cl.pakeStatus, some b, cl.confirmed)).length ≤
          (encSimSessTuple (cl.uid, cl.salt, cl.pakeStatus, cl.pakeBundle, cl.confirmed)).length + _
        simp only [length_encSimSessTuple, encOptBundle, encSilentOption_some, List.length_cons]
        omega)
    dsimp only
    omega

private theorem simHandlePakeBackdoor_growth {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ lim R : ℕ}
    (hR : IdealReplyBound lim R) (bq : PAKEBackQ PAKEKeyBundle) {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s) {y : PAKEBackR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
        (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache)) bq s))) :
    simResLen y.2 ≤ simResLen s + 24 * (pakeBundleBackPort.query bq).length +
      32 * R + 16 * saltLen κ + 4 * outLen κ + 16 * keyLen κ + 24 * kcLen κ + 100 := by
  have hq := pakeBackQSize_le_query bq
  cases bq with
  | listSessions =>
    dsimp only [simHandlePakeBackdoor, simSyncServerOrder] at hy
    obtain ⟨s₁, hs₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    obtain ⟨br, hbr, hs₁⟩ := WordInterface.mem_lowerWith_bind_iff.mp hs₁
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hs₁
    dsimp only
    cases br with
    | none =>
      dsimp only
      omega
    | some r =>
      cases r with
      | sessionList views =>
        dsimp only
        have := sessionList_len_of_lowerWith hR hbr
        have := sim_flushServerKeys_le s views
        omega
      | _ =>
        dsimp only
        omega
  | readSession sid _ =>
    dsimp only [simHandlePakeBackdoor, pakeBackQSize] at hy hq
    split_ifs at hy
    · obtain ⟨w, hw, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact (simEnsureServer_growth hR sid hs hw).trans (by omega)
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      dsimp only
      omega
  | testPwd sid p rwG =>
    dsimp only [pakeBackQSize] at hq
    exact (simHandlePakeBackdoor_testPwd_growth hR sid p rwG hs hy).trans (by omega)
  | newKey sid p c? =>
    dsimp only [pakeBackQSize] at hq
    exact (simHandlePakeBackdoor_newKey_growth hR sid p c? hs hy).trans (by omega)

private theorem simEvalLocalRO_growth {saltLen outLen : ℕ → ℕ} {κ lim : ℕ}
    (hq : PAKEtoAPAKEHashQuery) {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s) {y : List Bool × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (simEvalLocalRO saltLen outLen hq s))) :
    simResLen y.2 ≤ simResLen s + 16 * (encPAKEtoAPAKEHashQuery hq).length +
      8 * saltLen κ + 8 * outLen κ + 24 := by
  have hcons : ∀ (s' : PAKEtoAPAKESimState) (v : List Bool), v.length ≤ outLen κ →
      simResLen { s' with roCache := (hq, v) :: s'.roCache } ≤
        simResLen s' + 8 * (encPAKEtoAPAKEHashQuery hq).length + 4 * outLen κ + 6 :=
    fun s' v hv => by
      have he : (encProd encPAKEtoAPAKEHashQuery encBits (hq, v)).length =
          2 * (encPAKEtoAPAKEHashQuery hq).length + v.length + 1 := by enc_len
      simp only [simResLen, length_encWithReserve, length_encSimState, simReserve,
        encPAKEtoAPAKEROCache, encMemoCache, length_encList, List.map_cons, List.sum_cons]
      omega
  have hsamp : ∀ (s' : PAKEtoAPAKESimState), s'.secParam = κ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith simIface lim (do
        let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s'.secParam))
        return (v, { s' with roCache := (hq, v) :: s'.roCache }))) →
      simResLen y.2 ≤ simResLen s' + 8 * (encPAKEtoAPAKEHashQuery hq).length +
        4 * outLen κ + 6 := fun s' hsp hr => by
    obtain ⟨v, hv, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hr
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hr
    have hv' := mem_support_of_lowerWith_sample hv
    rw [BitString.eval_uniformBits, hsp] at hv'
    exact hcons s' v (BitString.length_of_mem_support_uniformList hv').le
  have huq : hq.uid.raw.length ≤ (encPAKEtoAPAKEHashQuery hq).length := by
    rw [length_encPAKEtoAPAKEHashQuery]
    omega
  dsimp only [simEvalLocalRO] at hy
  cases hlk : s.roCache.lookup hq with
  | some _ =>
    rw [hlk] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only
    omega
  | none =>
    rw [hlk] at hy
    dsimp only at hy
    by_cases hsc : s.serverCorrupt = true
    · rw [ite_eq_left hsc] at hy
      obtain ⟨⟨mf, s₁⟩, h₁, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      have hg := simEnsureFile_growth hq.uid hs h₁
      obtain ⟨hi₁, -, -, hmf⟩ := simEnsureFile_post hq.uid hs
        (ProbOracleComp.support_lowerWith_subset _ _ _ h₁)
      dsimp only at hg
      cases mf with
      | none => exact (hsamp s₁ hi₁.1 hy).trans (by omega)
      | some f =>
        dsimp only at hy
        by_cases hsa : f.salt = hq.salt <;> simp only [hsa, ↓reduceIte] at hy
        · obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
          split at hy
          · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
            exact (hcons s₁ f.rw (hmf f rfl).2).trans (by omega)
          · exact (hsamp s₁ hi₁.1 hy).trans (by omega)
        · exact (hsamp s₁ hi₁.1 hy).trans (by omega)
    · rw [ite_eq_right hsc] at hy
      exact (hsamp s hs.1 hy).trans (by omega)

/-- Combined additive reserve-encoded growth bound for one lowered activation of `pakeToApakeSim`
from any `SimCleanInv` state. -/
theorem pakeToApakeSim_handle_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ lim R : ℕ} {C : Finset (Fin 2)}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (apakeIdealNetPort.reply (apakeIdealNetPort.replyDecoder.decode u)).length ≤ R)
    (q : RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) {s : PAKEtoAPAKESimState}
    (hs : SimCleanInv saltLen outLen κ s)
    {y : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × PAKEtoAPAKESimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) lim
      (((pakeToApakeSim saltLen outLen keyLen kcLen κ C).handle q).run s))) :
    simResLen y.2 ≤ simResLen s + 24 * (pakeToApakeRealNetPort.query q).length +
      32 * R + 16 * saltLen κ + 8 * outLen κ + 16 * keyLen κ + 24 * kcLen κ + 100 := by
  have hreal : ∀ lq, (pakeToApakeLocalNetPort.query lq).length ≤
      (pakeToApakeRealNetPort.query (.inr lq)).length := fun lq => by
    change _ ≤ (true :: pakeToApakeLocalNetPort.query lq).length
    simp only [List.length_cons]
    omega
  match q with
  | .inl _ => exact sim_pure_le hy (by omega)
  | .inr (.outer nq) =>
    obtain ⟨z, hz, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have h1 := simHandleOuterNet_growth hR nq hs hz
    have h2 := length_localNet_query_outer nq
    have h3 := hreal (.outer nq)
    exact sim_pure_le hy (by omega)
  | .inr (.sub 0 (.inl _)) => exact sim_pure_le hy (by omega)
  | .inr (.sub 0 (.inr bq)) =>
    obtain ⟨z, hz, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have h1 := simHandlePakeBackdoor_growth hR bq hs hz
    have h2 := (length_localNet_query_sub_ge 0 (.inr bq)).trans (hreal _)
    have h3 : (pakeBundleBackPort.query bq).length ≤
        ((pakeToApakeSubNetPort 0).query (.inr bq)).length := by
      change _ ≤ (true :: pakeBundleBackPort.query bq).length
      simp only [List.length_cons]
      omega
    exact sim_pure_le hy (by omega)
  | .inr (.sub 1 (.inl (i, x))) =>
    dsimp only [pakeToApakeSim, StateT.run] at hy
    split_ifs at hy <;> try exact sim_pure_le hy (by omega)
    obtain ⟨z, hz, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have h1 := simEvalLocalRO_growth x hs hz
    have h2 := (length_localNet_query_sub_ge 1 (.inl (i, x))).trans (hreal _)
    have h3 : (encPAKEtoAPAKEHashQuery x).length ≤
        ((pakeToApakeSubNetPort 1).query (.inl (i, x))).length := by
      change _ ≤ (false :: encProd encParty2 encPAKEtoAPAKEHashQuery (i, x)).length
      enc_len
    exact sim_pure_le hy (by omega)
  | .inr (.sub 1 (.inr bq)) =>
    obtain ⟨z, hz, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    have h1 := simEvalLocalRO_growth bq hs hz
    have h2 := (length_localNet_query_sub_ge 1 (.inr bq)).trans (hreal _)
    have h3 : (encPAKEtoAPAKEHashQuery bq).length ≤
        ((pakeToApakeSubNetPort 1).query (.inr bq)).length := by
      change _ ≤ (true :: encPAKEtoAPAKEHashQuery bq).length
      simp only [List.length_cons]
      omega
    exact sim_pure_le hy (by omega)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
