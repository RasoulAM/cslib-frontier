/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealCap
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealClean
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Minimal-Hypothesis Real `ProtocolCap` for `PAKE-to-aPAKE`

This module proves the minimal-hypothesis `Computational.ProtocolCap` theorem for the composed
`(fpakeBundle, froBits)`-hybrid protocol (`allowEnvCompromise = false` gives
`pakeToApakeStaticProtocol`, `true` gives `pakeToApakeLocalProtocol`). It requires only
`PolynomiallyBounded` on the four length schedules, `AdversaryRequestCostBounded` on `A` (no
`ComputableInPolyTime`, no `A.IsPPT`, no `SteadyAdversaryAdmissible`, no eventual lower bounds), and
`HasPolyRequestCost` on `Z`. The proof establishes the cap on `pakeToApakeLocalClean` via a private
cost-indexed invariant and transports it to the composed protocol using
`Computational.protocolCap_of_eval_exec_eq` and `eval_exec_pakeToApakeLocalClean_eq`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.protocolCap_pakeToApakeLocal`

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
  assocWeightSum_upsertAssoc_of_some mem_upsertAssoc_cases)
open List (mem_of_lookup_eq_some)

private structure RealCapInv (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ B rem : ℕ)
    (st : RealLocalState) : Prop where
  /-- Reachable sanitization invariant. -/
  clean : RealCleanInv saltLen outLen keyLen kcLen κ st
  /-- Server session `uid`, `salt`, and decided output key length bounds. -/
  srv : ∀ e ∈ st.proto.serverSessions,
    e.2.uid.raw.length ≤ B ∧ e.2.salt.length ≤ saltLen κ ∧
      ∀ k, e.2.outcome = some (.key k) → k.length ≤ keyLen κ
  /-- Client session decided output key length bound. -/
  cli : ∀ e ∈ st.proto.clientSessions, ∀ k, e.2.outcome = some (.key k) → k.length ≤ keyLen κ
  /-- `fpakeBundle` confirmation-tag length bounds (including adversary-chosen compromised keys). -/
  tags : ∀ e ∈ st.pake.sessions, ∀ b, e.2.key = some b →
    b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B
  /-- `fpakeBundle` session-id weight plus remaining request-cost budget fits in `B`. -/
  pot : assocWeightSum (fun k _ => k.sid.raw.length + 1) st.pake.sessions + rem ≤ B

private theorem pake_newSession_cap {pk : PAKEState PAKEKeyBundle} {T : ℕ}
    (ht : ∀ e ∈ pk.sessions, ∀ b, e.2.key = some b → b.kcS.length ≤ T ∧ b.kcC.length ≤ T)
    (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) :
    (∀ e ∈ (fpakeOnInput p (.newSession sid pw) pk).2.sessions, ∀ b, e.2.key = some b →
      b.kcS.length ≤ T ∧ b.kcC.length ≤ T) ∧
    assocWeightSum (fun k _ => k.sid.raw.length + 1)
        (fpakeOnInput p (.newSession sid pw) pk).2.sessions ≤
      assocWeightSum (fun k _ => k.sid.raw.length + 1) pk.sessions + (sid.raw.length + 1) := by
  dsimp only [fpakeOnInput]
  cases pk.isCorrupt p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases hr : pk.getRecord p sid with
    | some _ => exact ⟨ht, Nat.le_add_right _ _⟩
    | none =>
      refine ⟨fun e he b hb => ?_, (assocWeightSum_upsertAssoc_of_none
        (fun (k : PAKESessionKey) (_ : PAKEPartyRecord PAKEKeyBundle) => k.sid.raw.length + 1)
        { password := pw } hr).le⟩
      rcases mem_upsertAssoc_cases he with rfl | hm
      · cases hb
      · exact ht e hm b hb
  · exact ⟨ht, Nat.le_add_right _ _⟩

/-! ### 1. Per-handler reply-length bounds and `RealCapInv` preservation -/

private theorem realLocalCleanParty_cap {allow : Bool} {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ B rem : ℕ} {C : Finset (Fin 2)} (i : Fin 2) (x : APAKEInput) {st : RealLocalState}
    (h : RealCapInv saltLen outLen keyLen kcLen κ B
      (rem + ((apakePartyPort.query (i, x)).length + 1)) st)
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allow saltLen outLen κ C i x st).eval.support) :
    (apakePartyPort.reply y.1).length ≤ keyLen κ + 2 ∧
      RealCapInv saltLen outLen keyLen kcLen κ B rem y.2 := by
  have hcl' := realLocalCleanParty_preserves_inv i x h.clean hy
  have hq := apakeInputSize_le_partyQuery i x
  have hpot := h.pot
  have hnone := length_apakePartyPort_reply_le (o := none) (B := keyLen κ) fun _ hk => nomatch hk
  have hsame : RealCapInv saltLen outLen keyLen kcLen κ B rem st :=
    ⟨h.clean, h.srv, h.cli, h.tags, by omega⟩
  have hstay (hm : y ∈ (pure (none, st) : ProbComp _).eval.support) :
      (apakePartyPort.reply y.1).length ≤ keyLen κ + 2 ∧
        RealCapInv saltLen outLen keyLen kcLen κ B rem y.2 := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
    exact hm ▸ ⟨hnone, hsame⟩
  dsimp only [realLocalCleanParty] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;> try exact hstay hy
  cases x with
  | storePwdFile u pw =>
    dsimp only at hy
    by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy <;> try exact hstay hy
    cases hf : st.proto.getFile u <;> rw [hf] at hy <;> try exact hstay hy
    supp_cases hy with ⟨_, -, ⟨_, _⟩, -, rfl⟩
    exact ⟨hnone, hcl', h.srv, h.cli, h.tags, hsame.pot⟩
  | serverSession sid u =>
    dsimp only [apakeInputSize] at hy hq
    by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy <;> try exact hstay hy
    cases hf : st.proto.getFile u <;> cases hs : st.proto.getServer sid <;>
      rw [hf, hs] at hy <;> try exact hstay hy
    rename_i f
    supp_cases hy
    obtain ⟨ht', hw'⟩ := pake_newSession_cap h.tags 0 sid f.rw
    have huB : u.raw.length ≤ B := by omega
    refine ⟨hnone, hcl', fun e he => ?_, h.cli, ht', show assocWeightSum _
      (fpakeOnInput 0 (.newSession sid f.rw) st.pake).2.sessions + rem ≤ B by omega⟩
    rcases mem_upsertAssoc_cases he with rfl | hm
    · exact ⟨huB, (h.clean.1 (u, f) (mem_of_lookup_eq_some hf)).1, fun _ hk => nomatch hk⟩
    · exact h.srv e hm
  | clientSession sid u pw =>
    dsimp only at hy
    by_cases h1 : i = 1 <;> simp only [h1, ↓reduceIte] at hy <;> try exact hstay hy
    cases hc : st.proto.getClient sid <;> rw [hc] at hy <;> try exact hstay hy
    supp_cases hy
    refine ⟨hnone, hcl', h.srv, fun e he k hk => ?_, h.tags, hsame.pot⟩
    rcases mem_upsertAssoc_cases he with rfl | hm
    · cases hk
    · exact h.cli e hm k hk
  | poll sid =>
    dsimp only at hy
    split_ifs at hy <;> supp_cases hy <;>
      refine ⟨length_apakePartyPort_reply_le fun k hk => ?_, hsame⟩
    · cases hs : st.proto.getServer sid <;>
        simp only [hs, Option.bind_none, Option.bind_some, reduceCtorEq] at hk
      exact (h.srv _ (mem_of_lookup_eq_some hs)).2.2 k hk
    · cases hc : st.proto.getClient sid <;>
        simp only [hc, Option.bind_none, Option.bind_some, reduceCtorEq] at hk
      exact h.cli _ (mem_of_lookup_eq_some hc) k hk
  | _ =>
    dsimp only at hy
    repeat' split at hy
    all_goals
      supp_cases hy
      exact ⟨hnone, hcl', h.srv, h.cli, h.tags, hsame.pot⟩

private theorem realLocalCleanOuterNet_reply_length_le {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ B rem : ℕ} {C : Finset (Fin 2)} (nq : PAKEtoAPAKENetQ) {st : RealLocalState}
    (h : RealCapInv saltLen outLen keyLen kcLen κ B rem st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C nq st).eval.support) :
    (pakeToApakeOuterNetPort.reply y.1).length ≤
      2 * B + 2 * saltLen κ + outLen κ + kcLen κ + 10 := by
  let M := 2 * B + 2 * saltLen κ + outLen κ + kcLen κ + 10
  have hack : ∀ b, (pakeToApakeOuterNetPort.reply (.ack b)).length ≤ M :=
    fun _ => show 4 ≤ M by omega
  have hct : ∀ t?, (∀ t, t? = some t → t.length ≤ kcLen κ + B) →
      (pakeToApakeOuterNetPort.reply (.confirmTag t?)).length ≤ M := by
    rintro (_ | t) ht
    · exact show 3 ≤ M by omega
    · have := ht t rfl
      exact show t.length + 4 ≤ M by omega
  have hpoll : ∀ p sid b, extractBundle (fpakeOnInput p (.poll sid) st.pake).1 = some b →
      b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B := fun p sid b hb => by
    dsimp only [fpakeOnInput] at hb
    cases hpc : st.pake.isCorrupt p <;>
      simp only [hpc, Bool.false_eq_true, ↓reduceIte, extractBundle, reduceCtorEq] at hb
    cases hr : st.pake.getRecord p sid <;> rw [hr] at hb <;> dsimp only at hb <;> try cases hb
    rename_i rec
    cases hk : rec.key <;> simp only [hk, Option.map_none, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hb
    exact h.tags _ (mem_of_lookup_eq_some hr) b (hb ▸ hk)
  cases nq <;> dsimp only [realLocalCleanOuterNet] at hy
  case readPwdFile u =>
    supp_cases hy
    cases hf : st.proto.getFile u with
    | none => exact show 1 ≤ M by omega
    | some f =>
      cases hc : f.compromised <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
      · exact show 1 ≤ M by omega
      · obtain ⟨l1, l2⟩ := h.clean.1 (u, f) (mem_of_lookup_eq_some hf)
        dsimp only at l1 l2
        change (encProd encBits encBits (f.salt, f.rw)).length + 2 ≤ M
        enc_len
  case readServerSalt sid =>
    split_ifs at hy <;> supp_cases hy
    · exact show 2 ≤ M by omega
    · cases hs : st.proto.getServer sid with
      | none => exact show 2 ≤ M by omega
      | some r =>
        obtain ⟨l1, l2, -⟩ := h.srv (sid, r) (mem_of_lookup_eq_some hs)
        have : (encAPAKEUserId r.uid).length = r.uid.raw.length := rfl
        dsimp only at l1 l2
        change (encProd encAPAKEUserId encBits (r.uid, r.salt)).length + 3 ≤ M
        enc_len
  case readServerConfirm sid | readClientConfirm sid =>
    repeat' split at hy
    all_goals
      supp_cases hy
      refine hct _ fun t ht => ?_
      first | cases ht | (
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ht
        first | exact (hpoll 0 sid b hb).1 | exact (hpoll 1 sid b hb).2)
  all_goals
    repeat' first
      | split at hy
      | simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
      | obtain ⟨_, -, hy⟩ := hy
    all_goals
      supp_cases hy
      exact hack _

private theorem realLocalCleanOuterNet_preserves_capInv {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ B rem c : ℕ} {C : Finset (Fin 2)} (nq : PAKEtoAPAKENetQ) {st : RealLocalState}
    (hc : (pakeToApakeOuterNetPort.query nq).length + 1 ≤ c)
    (h : RealCapInv saltLen outLen keyLen kcLen κ B (rem + c) st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C nq st).eval.support) :
    RealCapInv saltLen outLen keyLen kcLen κ B rem y.2 := by
  have hcl' := realLocalCleanOuterNet_preserves_inv nq h.clean hy
  have hq := outerNetQSize_le_query nq
  have hpot := h.pot
  have hsame : RealCapInv saltLen outLen keyLen kcLen κ B rem st :=
    ⟨h.clean, h.srv, h.cli, h.tags, by omega⟩
  have hstay {r} (hm : y ∈ (pure (r, st) : ProbComp _).eval.support) :
      RealCapInv saltLen outLen keyLen kcLen κ B rem y.2 := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
    exact hm ▸ hsame
  cases nq with
  | deliverRegister _ =>
    dsimp only [realLocalCleanOuterNet] at hy
    repeat' first
      | split at hy
      | simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
      | obtain ⟨_, -, hy⟩ := hy
    all_goals
      supp_cases hy
      exact ⟨hcl', h.srv, h.cli, h.tags, hsame.pot⟩
  | deliverSalt sid _ =>
    dsimp only [realLocalCleanOuterNet, outerNetQSize] at hy hq
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy <;> try exact hstay hy
    cases hgc : st.proto.getClient sid <;> rw [hgc] at hy <;> try exact hstay hy
    rename_i r
    dsimp only at hy
    cases hsa : r.salt <;> rw [hsa] at hy <;> try exact hstay hy
    supp_cases hy with ⟨⟨rw, _⟩, -, rfl⟩
    obtain ⟨ht', hw'⟩ := pake_newSession_cap h.tags 1 sid rw
    have hpot' : assocWeightSum (fun k _ => k.sid.raw.length + 1)
        (fpakeOnInput 1 (.newSession sid rw) st.pake).2.sessions + rem ≤ B := by omega
    refine ⟨hcl', h.srv, fun e he k hk => (mem_upsertAssoc_cases he).elim
      (fun h' => h.cli _ (mem_of_lookup_eq_some hgc) k ((congrArg (·.2.outcome) h').symm.trans hk))
      (fun hm => h.cli e hm k hk), ht', hpot'⟩
  | deliverServerConfirm _ _ =>
    dsimp only [realLocalCleanOuterNet] at hy
    repeat' split at hy
    all_goals supp_cases hy
    all_goals try exact hsame
    all_goals refine ⟨hcl', h.srv, fun e he k hk => (mem_upsertAssoc_cases he).elim
      (fun heq => ?_) (fun hm => h.cli e hm k hk), h.tags, hsame.pot⟩
    · exact APAKEOutput.key.inj (Option.some.inj (heq ▸ hk)) ▸ (by omega)
    · simp only [heq, Option.some.injEq, reduceCtorEq] at hk
  | deliverClientConfirm sid _ =>
    dsimp only [realLocalCleanOuterNet] at hy
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy <;> try exact hstay hy
    cases hs : st.proto.getServer sid <;> rw [hs] at hy <;> try exact hstay hy
    obtain ⟨h1, h2, -⟩ := h.srv _ (mem_of_lookup_eq_some hs)
    dsimp only at hy
    repeat' split at hy
    all_goals supp_cases hy
    all_goals try exact hsame
    all_goals refine ⟨hcl', fun e he => (mem_upsertAssoc_cases he).elim
      (fun heq => heq ▸ ⟨h1, h2, fun _ hk => ?_⟩) (h.srv e), h.cli, h.tags, hsame.pot⟩
    · exact APAKEOutput.key.inj (Option.some.inj hk) ▸ (by omega)
    · simp only [Option.some.injEq, reduceCtorEq] at hk
  | _ =>
    dsimp only [realLocalCleanOuterNet] at hy
    repeat' split at hy
    all_goals exact hstay hy

private theorem length_pakeBundleBackPort_reply_le {B : ℕ} (pk : PAKEState PAKEKeyBundle)
    (hw : assocWeightSum (fun k _ => k.sid.raw.length + 1) pk.sessions ≤ B)
    (br : PAKEBackR) (hvs : ∀ vs, br = .sessionList vs → vs = pk.sessionViews) :
    (pakeBundleBackPort.reply br).length ≤ 27 * B + 13 := by
  have hopt : ∀ v?, (encSilentOption encPAKEPartyView v?).length ≤ 9 := by
    rintro (_ | v)
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · have := length_encPAKEPartyView_le v
      simp only [encSilentOption_some, List.length_cons]
      omega
  cases br with
  | sessionList vs =>
    rw [hvs vs rfl]
    have hl := length_encPAKESessionViews_le pk.sessionViews
    change (false :: encPAKESessionViews pk.sessionViews).length ≤ _
    simp only [List.length_cons, assocWeightSum, PAKEState.sessionViews,
      List.map_map, Function.comp_def] at hl hw ⊢
    omega
  | sessionView v? =>
    have := hopt v?
    change (encSilentOption encPAKEPartyView v?).length + 2 ≤ _
    omega
  | testResult _ => exact show 4 ≤ 27 * B + 13 by omega
  | keyDelivered v? =>
    have := hopt v?
    change (encSilentOption encPAKEPartyView v?).length + 3 ≤ _
    omega

private theorem fpakeOnBackdoor_cap {keyLen kcLen : ℕ → ℕ} {κ B : ℕ}
    (bq : PAKEBackQ PAKEKeyBundle) (hql : pakeBackQSize bq ≤ B)
    {pk : PAKEState PAKEKeyBundle} (hsp : pk.secParam = κ)
    (hw : assocWeightSum (fun k _ => k.sid.raw.length + 1) pk.sessions ≤ B)
    (ht : ∀ e ∈ pk.sessions, ∀ b, e.2.key = some b →
      b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B)
    {z : PAKEBackR × PAKEState PAKEKeyBundle}
    (hz : z ∈ (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq pk).eval.support) :
    (pakeBundleBackPort.reply z.1).length ≤ 27 * B + 13 ∧
      (∀ e ∈ z.2.sessions, ∀ b, e.2.key = some b →
        b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B) ∧
      assocWeightSum (fun k _ => k.sid.raw.length + 1) z.2.sessions =
        assocWeightSum (fun k _ => k.sid.raw.length + 1) pk.sessions := by
  have hsetW : ∀ {p sid r} (r' : PAKEPartyRecord PAKEKeyBundle), pk.getRecord p sid = some r →
      assocWeightSum (fun k _ => k.sid.raw.length + 1) (pk.setRecord p sid r').sessions =
        assocWeightSum (fun k _ => k.sid.raw.length + 1) pk.sessions := fun r' hr => by
    have h1 := assocWeightSum_upsertAssoc_of_some
      (fun (k : PAKESessionKey) (_ : PAKEPartyRecord PAKEKeyBundle) => k.sid.raw.length + 1) r' hr
    dsimp only [PAKEState.setRecord]
    omega
  have hbr := length_pakeBundleBackPort_reply_le pk hw
  have hupd : ∀ {p sid} (r' : PAKEPartyRecord PAKEKeyBundle),
      (∀ b, r'.key = some b → b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B) →
      ∀ e ∈ (pk.setRecord p sid r').sessions, ∀ b, e.2.key = some b →
        b.kcS.length ≤ kcLen κ + B ∧ b.kcC.length ≤ kcLen κ + B := fun _ hr' e he b hb => by
    rcases mem_upsertAssoc_cases he with rfl | hm
    · exact hr' b hb
    · exact ht e hm b hb
  have hp : ∀ {w}, z ∈ (pure w : ProbComp _).eval.support → z = w := fun h => by
    rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  cases bq with
  | listSessions =>
    rw [hp hz]
    exact ⟨hbr _ fun _ h => (PAKEBackR.sessionList.inj h).symm, ht, rfl⟩
  | readSession _ _ =>
    rw [hp hz]
    exact ⟨hbr _ fun _ => nofun, ht, rfl⟩
  | testPwd sid p _ =>
    rw [hp hz]
    cases hr : pk.getRecord p sid <;> dsimp only <;> try exact ⟨hbr _ fun _ => nofun, ht, rfl⟩
    split_ifs <;> first
      | exact ⟨hbr _ fun _ => nofun, ht, rfl⟩
      | exact ⟨hbr _ fun _ => nofun, hupd _ (ht _ (mem_of_lookup_eq_some hr)), hsetW _ hr⟩
  | newKey sid p c? =>
    dsimp only [fpakeOnBackdoor, pakeBackQSize] at hz hql
    cases hr : pk.getRecord p sid <;> rw [hr] at hz <;> dsimp only at hz
    · rw [hp hz]
      exact ⟨hbr _ fun _ => nofun, ht, rfl⟩
    · rename_i rec
      cases hks : rec.key.isSome <;> simp only [hks, Bool.false_eq_true, ↓reduceIte] at hz
      · split at hz
        · rename_i k hk
          rw [hp hz]
          have hkB : k.kcS.length ≤ kcLen κ + B ∧ k.kcC.length ≤ kcLen κ + B := by
            cases hst : rec.status <;> simp only [hst] at hk
            · dsimp only [PAKEState.freshPartnerKey] at hk
              repeat' split at hk
              all_goals first | cases hk | (
                rename_i hpr _
                exact ht _ (mem_of_lookup_eq_some hpr) k hk)
            · simp only [hk, Option.map_some, Option.getD_some, length_encPAKEKeyBundle] at hql
              omega
            · cases hk
          exact ⟨hbr _ fun _ => nofun, hupd _ fun _ hb => Option.some.inj hb ▸ hkB, hsetW _ hr⟩
        · supp_cases hz with ⟨k, hk, rfl⟩
          obtain ⟨-, l2, l3⟩ := lengths_of_mem_support_sampleKeyBundle (hsp ▸ hk)
          exact ⟨hbr _ fun _ => nofun,
            hupd _ fun _ hb => Option.some.inj hb ▸ ⟨by omega, by omega⟩, hsetW _ hr⟩
      · rw [hp hz]
        exact ⟨hbr _ fun _ => nofun, ht, rfl⟩

private theorem realLocalCleanSub_cap {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ B rem c : ℕ} {C : Finset (Fin 2)} (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) {st : RealLocalState}
    (hc : ((pakeToApakeSubNetPort j).query sq).length + 1 ≤ c)
    (h : RealCapInv saltLen outLen keyLen kcLen κ B (rem + c) st)
    {y : PAKEtoAPAKELocalNetR × RealLocalState}
    (hy : y ∈ (realLocalCleanSub outLen keyLen kcLen κ C j sq st).eval.support) :
    (pakeToApakeLocalNetPort.reply y.1).length ≤ 27 * B + outLen κ + 18 ∧
      RealCapInv saltLen outLen keyLen kcLen κ B rem y.2 := by
  have hcl' := realLocalCleanSub_preserves_inv j sq h.clean hy
  have hpot := h.pot
  have hsame : RealCapInv saltLen outLen keyLen kcLen κ B rem st :=
    ⟨h.clean, h.srv, h.cli, h.tags, by omega⟩
  have hroLen : ∀ hq (res : List Bool × _),
      res ∈ (memoize (fun _ => BitString.uniformBits (outLen κ)) hq st.ro).eval.support →
      res.1.length ≤ outLen κ := fun hq res hm => by
    simp only [ProbComp.eval_memoize, BitString.eval_uniformBits] at hm
    rcases h.clean with ⟨-, -, -, hro⟩
    exact (memoize_call_size_le encPAKEtoAPAKEHashQuery encBits
      (fun _ => BitString.uniformList (outLen κ)) hq st.ro (outLen κ) hro
      (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) res hm).1
  match j, sq with
  | 0, .inl _ =>
    dsimp only [realLocalCleanSub] at hy
    supp_cases hy
    exact ⟨(length_localNet_reply_sub_le 0 (.inl none)).trans (show 1 + 4 ≤ _ by omega), hsame⟩
  | 0, .inr bq =>
    dsimp only [realLocalCleanSub] at hy
    supp_cases hy with ⟨z, hz, rfl⟩
    have hq1 := pakeBackQSize_le_query bq
    have hq2 : (pakeBundleBackPort.query bq).length + 1 =
        ((pakeToApakeSubNetPort 0).query (.inr bq)).length := rfl
    obtain ⟨hrep, ht', hw'⟩ :=
      fpakeOnBackdoor_cap bq (by omega) h.clean.2.1 (by omega) h.tags hz
    refine ⟨(length_localNet_reply_sub_le 0 (.inr z.1)).trans ?_, hcl', h.srv, h.cli, ht', ?_⟩
    · change (pakeBundleBackPort.reply z.1).length + 1 + 4 ≤ _
      omega
    · dsimp only
      omega
  | 1, .inl (i, hq) =>
    dsimp only [realLocalCleanSub] at hy
    split_ifs at hy
    · supp_cases hy with ⟨res, hm, rfl⟩
      have hv := hroLen hq res hm
      refine ⟨(length_localNet_reply_sub_le 1 (.inl (some res.1))).trans ?_,
        hcl', h.srv, h.cli, h.tags, hsame.pot⟩
      change res.1.length + 2 + 4 ≤ _
      omega
    · supp_cases hy
      exact ⟨(length_localNet_reply_sub_le 1 (.inl none)).trans (show 1 + 4 ≤ _ by omega), hsame⟩
  | 1, .inr hq =>
    dsimp only [realLocalCleanSub] at hy
    supp_cases hy with ⟨res, hm, rfl⟩
    have hv := hroLen hq res hm
    refine ⟨(length_localNet_reply_sub_le 1 (.inr res.1)).trans ?_,
      hcl', h.srv, h.cli, h.tags, hsame.pot⟩
    change res.1.length + 1 + 4 ≤ _
    omega

/-! ### 2. Real `ProtocolCap` theorems -/

private theorem protocolCap_pakeToApakeLocalClean (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : PolynomiallyBounded saltLen) (hOut : PolynomiallyBounded outLen)
    (hKey : PolynomiallyBounded keyLen) (hKc : PolynomiallyBounded kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ProtocolCap apakePartyPort pakeToApakeLocalNetPort
      (pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen) A C Z := by
  obtain ⟨⟨cS, dS, hS⟩, ⟨cO, dO, hO⟩⟩ :=
    And.intro (polynomiallyBounded_iff_le.mp hSalt) (polynomiallyBounded_iff_le.mp hOut)
  obtain ⟨⟨cK, dK, hK⟩, ⟨cC, dC, hC⟩⟩ :=
    And.intro (polynomiallyBounded_iff_le.mp hKey) (polynomiallyBounded_iff_le.mp hKc)
  obtain ⟨B, hB, hZB⟩ :=
    hasPolyRequestCost_absorbAdversary apakePartyPort pakeToApakeRealNetPort control hA C Z hZ
  let cap (e : EnvParam) : ℕ :=
    27 * B (e.secParam, e.aux) + 2 * (cS * (e.secParam + 1) ^ dS) + cO * (e.secParam + 1) ^ dO +
      cK * (e.secParam + 1) ^ dK + cC * (e.secParam + 1) ^ dC + 20
  refine ⟨cap, by realize_ppt [cap], fun e State oracle sO s₀ hs₀ => ?_⟩
  let k := e.secParam
  let cl := cleanRealLocalState saltLen outLen keyLen kcLen k
  have hcap : cap e = 27 * B (k, e.aux) + 2 * (cS * (k + 1) ^ dS) + cO * (k + 1) ^ dO +
      cK * (k + 1) ^ dK + cC * (k + 1) ^ dC + 20 := rfl
  let iE := WordInterface.exec apakePartyPort pakeToApakeRealNetPort
  have ⟨hSe, hOe, hKe, hCe⟩ := And.intro (hS k) (And.intro (hO k) (And.intro (hK k) (hC k)))
  refine repliesFitOn_corruptRouter_of_cost C
    (pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen k C)
    pakeToApakeLocalNetPort (fun q => (iE.request q).length + 1) e.replyBound (cap e) (by omega)
    oracle (RealCapInv saltLen outLen keyLen kcLen k (B (k, e.aux)))
    (fun hm h => ⟨h.clean, h.srv, h.cli, h.tags, (Nat.add_le_add_left hm _).trans h.pot⟩)
    ?_ ?_ ?_ (hZB k e.aux) s₀ sO
    (((PMF.mem_support_pure_iff (realLocalInit k C) _).mp (Eq.mp (congrArg
      (fun p : PMF RealLocalState => s₀ ∈ p.support) (ProbComp.eval_pure _)) hs₀)) ▸
      ⟨⟨by simp [realLocalInit], rfl, by simp [realLocalInit], by simp [realLocalInit]⟩,
        by simp [realLocalInit], by simp [realLocalInit], by simp [realLocalInit],
        by simp [realLocalInit, assocWeightSum]⟩)
  · intro i x rem (st : RealLocalState) r (st' : RealLocalState) _ hinv hr
    have hy : (r, st') ∈
        (realLocalCleanParty allowEnvCompromise saltLen outLen k C i x (cl st)).eval.support :=
      Eq.mp (congrArg (fun p => (r, st') ∈ p.support) (Machine.closeEval_sample _)) hr
    rw [show cl st = st from cleanRealLocalState_eq_of_inv hinv.clean] at hy
    obtain ⟨hrep, hinv'⟩ := realLocalCleanParty_cap i x hinv hy
    exact ⟨(hrep : (apakePartyPort.reply r).length ≤ _).trans (by omega), hinv'⟩
  · intro i x _ (st : RealLocalState) hi hinv
    refine (Machine.closeEval_sample _).trans ?_
    change (realLocalCleanParty allowEnvCompromise saltLen outLen k C i x (cl st)).eval = _
    rw [show cl st = st from cleanRealLocalState_eq_of_inv hinv.clean]
    simp only [realLocalCleanParty, hi, ↓reduceIte, ProbComp.eval_pure]
    rfl
  · intro q rem (st : RealLocalState) r (st' : RealLocalState) hinv hr
    have hy : (r, st') ∈
        (realLocalCleanNet saltLen outLen keyLen kcLen k C q (cl st)).eval.support :=
      Eq.mp (congrArg (fun p => (r, st') ∈ p.support) (Machine.closeEval_sample _)) hr
    rw [show cl st = st from cleanRealLocalState_eq_of_inv hinv.clean] at hy
    have hq : (pakeToApakeLocalNetPort.query q).length + 1 =
        (iE.request (.inr (.inr q))).length := rfl
    cases q with
    | outer nq =>
      dsimp only [realLocalCleanNet] at hy
      supp_cases hy with ⟨w, hw, rfl, rfl⟩
      have ⟨h1, hrep, hro⟩ := And.intro (length_localNet_query_outer nq) (And.intro
        (realLocalCleanOuterNet_reply_length_le nq hinv hw) (length_localNet_reply_outer w.1))
      exact ⟨by omega, realLocalCleanOuterNet_preserves_capInv nq (by omega) hinv hw⟩
    | sub j sq =>
      have h1 := length_localNet_query_sub_ge j sq
      obtain ⟨hrep, hinv'⟩ := realLocalCleanSub_cap j sq (by omega) hinv hy
      dsimp only at hrep
      exact ⟨by omega, hinv'⟩

/-- Minimal-hypothesis `Computational.ProtocolCap` for the composed `(fpakeBundle, froBits)`-hybrid
protocol (`allowEnvCompromise = false` gives `pakeToApakeStaticProtocol`, `true` gives
`pakeToApakeLocalProtocol`). -/
theorem protocolCap_pakeToApakeLocal (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : PolynomiallyBounded saltLen) (hOut : PolynomiallyBounded outLen)
    (hKey : PolynomiallyBounded keyLen) (hKc : PolynomiallyBounded kcLen)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR Q R}
    (hA : AdversaryRequestCostBounded pakeToApakeRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ProtocolCap apakePartyPort pakeToApakeLocalNetPort
      (composeHetFamily (pakeToApakeLocalHybrid allowEnvCompromise saltLen keyLen)
        (pakeToApakeSubProtocols outLen keyLen kcLen)) A C Z :=
  Computational.protocolCap_of_eval_exec_eq
    (fun Z' κ => (eval_exec_pakeToApakeLocalClean_eq allowEnvCompromise
      saltLen outLen keyLen kcLen _ C Z' κ []).symm)
    (protocolCap_pakeToApakeLocalClean allowEnvCompromise hSalt hOut hKey hKc control hA C Z hZ)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
