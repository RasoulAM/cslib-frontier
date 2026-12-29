/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealClean
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Minimal-Hypothesis Ideal `ProtocolCap` for `selectFapake` and `fapakeCleanProto`

This module supplies the shared `corruptRouter` reply-cap helpers over `apakePartyPort` (reused by
`RealCap.lean`) and proves minimal-hypothesis `Computational.ProtocolCap` theorems for
`selectFapake` (`fapakeStaticUniform` / `fapakeUniform`) and its sanitized proxy
`fapakeCleanProto` (transported via `Computational.protocolCap_of_eval_exec_eq`). Both hold for
**every** adversary `S` (no `IsPPT`, no `AdversaryRequestCostBounded`, no steadiness) assuming only
`PolynomiallyBounded keyLen` and `HasPolyRequestCost apakePartyPort control Z`: adversary-routed
queries cannot add user or session metadata (corrupted party inputs are ignored, and
`deliverRegister` transfers a staged registration paid for by weight `2` in the private metadata
potential), while `absorbAdversary` preserves the party-only request cost of `Z`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_apakePartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.repliesFitOn_corruptRouter_of_cost`: shared reply-cap
  helpers reused by `RealCap.lean`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.protocolCap_selectFapake`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.protocolCap_fapakeCleanProto`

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

/-! ### 1. Shared `corruptRouter` `RepliesFitOn` and cost helpers -/

/-- Bound on `apakePartyPort.reply` length when any emitted `.key k` satisfies `k.length ≤ B`. -/
theorem length_apakePartyPort_reply_le {o : Option (APAKEOutput (List Bool))} {B : ℕ}
    (h : ∀ k, o = some (.key k) → k.length ≤ B) : (apakePartyPort.reply o).length ≤ B + 2 := by
  cases o with
  | none =>
    change (encSilentOption encAPAKEOutputBits none).length ≤ B + 2
    simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
  | some out =>
    have ho := length_encAPAKEOutputBits_le (o := out) (B := B) fun k hk => h k (congrArg some hk)
    change (encSilentOption encAPAKEOutputBits (some out)).length ≤ B + 2
    simp only [encSilentOption_some, List.length_cons]
    omega

/-- Cost-indexed `RepliesFitOn` induction for `corruptRouter C P` over `apakePartyPort` when `P`
ignores party inputs for `i ∈ C` (returning `(none, s)`). -/
theorem repliesFitOn_corruptRouter_of_cost {NQ NR α State : Type}
    (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 APAKEInput (APAKEOutput (List Bool)) NQ NR))
    (net : WordPort NQ NR) (c : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput NQ → ℕ)
    (b L : ℕ) (hL : 2 ≤ L)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (inv : ℕ → P.State → Prop) (hmono : ∀ {m₁ m₂ s}, m₁ ≤ m₂ → inv m₂ s → inv m₁ s)
    (hparty : ∀ i x rem s r s', i ∉ C → inv (rem + c (.inl (i, x))) s →
      (r, s') ∈ (Machine.closeEval ((P.handle (.inl (i, x))).run s)).support →
      (apakePartyPort.reply r).length ≤ L ∧ inv rem s')
    (hcorrupt : ∀ i x rem s, i ∈ C → inv rem s →
      Machine.closeEval ((P.handle (.inl (i, x))).run s) = PMF.pure (none, s))
    (hnet : ∀ nq rem s r s', inv (rem + c (.inr (.inr nq))) s →
      (r, s') ∈ (Machine.closeEval ((P.handle (.inr nq)).run s)).support →
      (net.reply r).length + 1 ≤ L ∧ inv rem s')
    {prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput NQ) (RoutedNetR (APAKEOutput (List Bool)) NR)) α} {rem : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) prog rem) :
    ∀ (s : P.State) sO, inv rem s → RepliesFitOn (corruptRouter C P) WordInterface.empty
      (WordInterface.exec apakePartyPort (WordPort.sum apakePartyPort net))
      b L oracle prog s sO := by
  let iE := WordInterface.exec apakePartyPort (WordPort.sum apakePartyPort net)
  have hnoneR : ((WordPort.sum apakePartyPort net).reply (.inl none)).length ≤ L := by
    change (false :: encSilentOption encAPAKEOutputBits none).length ≤ L
    simp only [encSilentOption_none, List.length_cons, List.length_nil]
    omega
  have hstep : ∀ q k s r s', inv (k + c q) s →
      (r, s') ∈ (Machine.closeEval (((corruptRouter C P).handle q).run s)).support →
      (iE.reply q r).length ≤ L ∧ inv k s' := by
    intro q k s r s' hs hr
    have hle := hmono (Nat.le_add_right k (c q)) hs
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | nq)
    · by_cases hi : i ∈ C
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff (none, s) (r, s')).mp
          (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
            ((congrArg (fun h => Machine.closeEval (h.run s))
              (corruptRouter_handle_inl_of_mem C P hi x)).trans (Machine.closeEval_pure _))) hr))
        exact ⟨(length_apakePartyPort_reply_le (o := none) (B := 0) fun _ h => nomatch h).trans hL,
          hle⟩
      · exact hparty i x k s r s' hi hs (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
          (congrArg (fun h => Machine.closeEval (h.run s))
            (corruptRouter_handle_inl_of_notMem C P hi x))) hr)
    · by_cases hi : i ∈ C
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff (.inl none, s) (r, s')).mp
          (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
            ((closeEval_corruptRouter_inr_inl_mem C P hi x s).trans
              ((congrArg (PMF.map _) (hcorrupt i x _ s hi hs)).trans (PMF.pure_map _ _)))) hr))
        exact ⟨hnoneR, hle⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff (.inl none, s) (r, s')).mp
          (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
            (closeEval_corruptRouter_inr_inl_notMem C P hi x s)) hr))
        exact ⟨hnoneR, hle⟩
    · rcases (PMF.mem_support_map_iff _ _ _).mp (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
        (closeEval_corruptRouter_inr_inr C P nq s)) hr) with ⟨⟨rn, sn⟩, hy, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hnet nq k s rn sn hs hy
  induction hcost with
  | pure a _ => exact fun s sO _ => RepliesFitOn.pure (m := corruptRouter C P) a s sO
  | liftBind op _ k _ ih =>
    intro s sO hs
    rcases op with _ | q
    · exact .coin fun a => ih a s sO hs
    · refine .query (fun x hx => ?_) (fun x hx => ?_) <;>
        rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx <;>
        rcases hx with ⟨⟨r, s'⟩, hr, rfl⟩
      · exact (hstep q k s r s' hs hr).1
      · exact ih r s' sO (hstep q k s r s' hs hr).2

private def partyOnlyCost (Q : Type) : ℕ ⊕ ((Fin 2 × APAKEInput) ⊕ Q) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun pq => (apakePartyPort.query pq).length + 1) (fun _ => 0))

private theorem isCostBounded_partyOnly_absorb {NQ NR Q R : Type}
    (S : Adversary 2 Q R NQ NR) (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {B : ℕ}
    (hZ : OracleComp.IsCostBounded (partyOnlyCost Q) (Z κ z) B) :
    OracleComp.IsCostBounded (partyOnlyCost NQ) (absorbAdversary C S Z κ z) B := by
  let LA := liftAdversary (n := 2) (In := APAKEInput) (Out := APAKEOutput (List Bool)) (S κ C)
  have hlr : ∀ {α : Type} (m : ProbOracleComp (netSpec NQ NR) α),
      OracleComp.IsCostBounded (partyOnlyCost NQ)
        (Machine.liftRightProgram (partySpec 2 APAKEInput (APAKEOutput (List Bool))) m) 0 := by
    intro α m
    induction m with
    | pure a => exact .pure a 0
    | liftBind op _ ih =>
      cases op with
      | inl k => exact .liftBind (Sum.inl k) _ 0 ih
      | inr r => exact .liftBind (Sum.inr (Sum.inr r)) _ 0 ih
  have hrun : ∀ s : LA.State,
      OracleComp.IsCostBounded (partyOnlyCost NQ) (LA.runFrom (Z κ z) s) B := fun s =>
    (LA.isCostBoundedWithPotential_runFrom (c := partyOnlyCost Q) (c' := partyOnlyCost NQ)
      (fun _ => le_rfl) (fun _ => 0) (fun q t =>
        OracleComp.IsCostBoundedWithPotential.zero_iff.mpr <| by
          cases q with
          | inl pq =>
            exact (OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl pq))
              (fun r => pure (r, t)) 0 fun _ => .pure _ 0).mono (by simp [partyOnlyCost])
          | inr qc => exact hlr (((S κ C).handle qc).run t)) hZ s).toIsCostBounded
  exact ((ProbOracleComp.isCostBounded_sample
    (Sum.elim (fun pq => (apakePartyPort.query pq).length + 1) (fun _ => 0)) LA.init).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hrun s)).mono (Nat.zero_add _).le

/-! ### 2. Metadata potential and reply-length bounds for `fapake` -/

private def apakeMetaPot {Key : Type} (s : APAKEState Key) : ℕ :=
  assocWeightSum (fun u _ => u.raw.length + 1) s.files +
    assocWeightSum (fun u r => (if r.delivered then 1 else 2) * (u.raw.length + 1)) s.pendingRegs +
    assocWeightSum (fun k r => k.sid.raw.length + r.uid.raw.length + 1) s.sessions

private theorem apakeMetaPot_setFile_some_eq {Key : Type} {s : APAKEState Key} {u : APAKEUserId}
    {f : APAKEFileRecord} (f' : APAKEFileRecord) (hf : s.getFile u = some f) :
    apakeMetaPot (s.setFile u f') = apakeMetaPot s := by
  have hw := assocWeightSum_upsertAssoc_of_some
    (fun (u : APAKEUserId) (_ : APAKEFileRecord) => u.raw.length + 1) f' hf
  simp only [apakeMetaPot, APAKEState.setFile]
  omega

private theorem apakeMetaPot_onInput_le {Key : Type} (allow : Bool) (i : Fin 2) (x : APAKEInput)
    (s : APAKEState Key) :
    apakeMetaPot (if allow then fapakeOnInput i x s else fapakeStaticOnInput i x s).2 ≤
      apakeMetaPot s + 2 * ((apakePartyPort.query (i, x)).length + 1) := by
  have hq := apakeInputSize_le_partyQuery i x
  suffices h : apakeMetaPot (fapakeOnInput i x s).2 ≤ apakeMetaPot s + 2 * (apakeInputSize x + 1) by
    cases allow <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases x <;> first | exact Nat.le_add_right _ _ | exact h.trans (by omega)
    · exact h.trans (by omega)
  dsimp only [fapakeOnInput]
  cases s.isCorrupt i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try omega
  cases x with
  | storePwdFile u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hf : s.getFile u <;> dsimp only <;> try omega
    have hw := assocWeightSum_upsertAssoc_of_none (fun (u : APAKEUserId) (_ : APAKEFileRecord) =>
      u.raw.length + 1) { password := pw, compromised := s.serverCorrupt } hf
    simp only [apakeMetaPot, APAKEState.setFile]
    omega
  | register u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hp : s.getPendingReg u <;> dsimp only <;> try omega
    have hw := assocWeightSum_upsertAssoc_of_none (fun (u : APAKEUserId) (r : APAKEPendingReg) =>
      (if r.delivered then 1 else 2) * (u.raw.length + 1)) { password := pw, delivered := false } hp
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    simp only [apakeMetaPot, APAKEState.setPendingReg]
    omega
  | compromiseFile u =>
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hf : s.getFile u <;> dsimp only <;> try omega
    rw [apakeMetaPot_setFile_some_eq _ hf]
    omega
  | serverSession sid u =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases s.getFile u <;> cases hr : s.getRecord 0 sid <;> dsimp only <;> try omega
    have hw := assocWeightSum_upsertAssoc_of_none
      (fun (k : PAKESessionKey) (r : APAKESessionRecord Key) =>
        k.sid.raw.length + r.uid.raw.length + 1) { uid := u, password := none } hr
    simp only [apakeMetaPot, APAKEState.setRecord] at hw ⊢
    omega
  | clientSession sid u pw =>
    dsimp only [apakeInputSize]
    by_cases hi : i = 1 <;> simp only [hi, ↓reduceIte] <;> try omega
    cases hr : s.getRecord 1 sid <;> dsimp only <;> try omega
    have hw := assocWeightSum_upsertAssoc_of_none
      (fun (k : PAKESessionKey) (r : APAKESessionRecord Key) =>
        k.sid.raw.length + r.uid.raw.length + 1) { uid := u, password := some pw } hr
    simp only [apakeMetaPot, APAKEState.setRecord] at hw ⊢
    omega
  | poll _ => exact Nat.le_add_right _ _

private theorem selectFapakeOnInput_post {keyLen : ℕ → ℕ} {κ : ℕ} (allow : Bool) (i : Fin 2)
    (x : APAKEInput) {s : APAKEState (List Bool)} (hinv : APAKECleanInv keyLen κ s) :
    let v := if allow then fapakeOnInput i x s else fapakeStaticOnInput i x s
    v.2.serverCorrupt = s.serverCorrupt ∧ v.2.clientCorrupt = s.clientCorrupt ∧
      APAKECleanInv keyLen κ v.2 ∧ ∀ k, v.1 = some (.key k) → k.length ≤ keyLen κ := by
  have hcor : (fapakeOnInput i x s).2.serverCorrupt = s.serverCorrupt ∧
      (fapakeOnInput i x s).2.clientCorrupt = s.clientCorrupt := by
    dsimp only [fapakeOnInput]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hout : ∀ k, (fapakeOnInput i x s).1 = some (.key k) → k.length ≤ keyLen κ := by
    intro k hk
    dsimp only [fapakeOnInput] at hk
    cases hic : s.isCorrupt i <;>
      simp only [hic, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hk
    cases x with
    | poll sid =>
      cases hrc : s.getRecord i sid <;>
        simp only [hrc, Option.bind_none, Option.bind_some, reduceCtorEq] at hk
      exact hinv.2 _ (List.mem_of_lookup_eq_some hrc) k hk
    | _ =>
      dsimp only at hk
      repeat' split at hk
      all_goals cases hk
  cases allow <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases x with
    | compromiseFile _ => exact ⟨rfl, rfl, hinv, fun _ h => nomatch h⟩
    | _ => exact ⟨hcor.1, hcor.2, fapakeOnInput_preserves_cleanInv i _ hinv, hout⟩
  · exact ⟨hcor.1, hcor.2, fapakeOnInput_preserves_cleanInv i x hinv, hout⟩

private theorem length_apakeBackPort_reply_le {Key : Type} (s : APAKEState Key) (r : APAKEBackR)
    (hf : ∀ vs, r = .fileList vs → vs = s.fileViews)
    (hp : ∀ vs, r = .pendingRegList vs → vs = s.pendingRegViews)
    (hs : ∀ vs, r = .sessionList vs → vs = s.sessionViews)
    (hv : ∀ v, r = .sessionView (some v) ∨ r = .keyDelivered (some v) →
      ∃ p sid rec, s.getRecord p sid = some rec ∧ v.uid = rec.uid) :
    (apakeBackPort.reply r).length ≤ 29 * apakeMetaPot s + 18 := by
  have hvl : ∀ v?, (∀ v, v? = some v →
        ∃ p sid rec, s.getRecord p sid = some rec ∧ v.uid = rec.uid) →
      (encSilentOption encAPAKESessionView v?).length ≤ 2 * apakeMetaPot s + 8 := by
    rintro (_ | v) h
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · obtain ⟨_, _, rec, hr, hu⟩ := h v rfl
      have h1 : rec.uid.raw.length ≤ assocWeightSum
          (fun (k : PAKESessionKey) (t : APAKESessionRecord Key) =>
            k.sid.raw.length + t.uid.raw.length + 1) s.sessions := by
        have hm := List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem (f := fun e : PAKESessionKey × APAKESessionRecord Key =>
            e.1.sid.raw.length + e.2.uid.raw.length + 1) (List.mem_of_lookup_eq_some hr))
        dsimp only [assocWeightSum] at hm ⊢
        omega
      have h2 := length_encAPAKESessionView_le v
      simp only [encSilentOption_some, List.length_cons, apakeMetaPot, hu] at h2 ⊢
      omega
  cases r with
  | fileList vs =>
    rw [hf vs rfl]
    have h := length_encAPAKEUserFlags_le s.fileViews
    change (false :: encAPAKEUserFlags s.fileViews).length ≤ _
    simp only [List.length_cons, apakeMetaPot, assocWeightSum, APAKEState.fileViews,
      List.map_map, Function.comp_def] at h ⊢
    omega
  | pendingRegList vs =>
    rw [hp vs rfl]
    have h := length_encAPAKEUserFlags_le s.pendingRegViews
    have hw : ∀ xs : List (APAKEUserId × APAKEPendingReg),
        assocWeightSum (fun u _ => u.raw.length + 1) (xs.map fun e => (e.1, e.2.delivered)) ≤
          assocWeightSum (fun u t => (if t.delivered then 1 else 2) * (u.raw.length + 1)) xs := by
      intro xs
      induction xs with
      | nil => simp [assocWeightSum]
      | cons hd tl ih =>
        simp only [assocWeightSum, List.map_cons, List.sum_cons] at ih ⊢
        cases hd.2.delivered <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hw' := hw s.pendingRegs
    change (true :: false :: encAPAKEUserFlags s.pendingRegViews).length ≤ _
    simp only [List.length_cons, apakeMetaPot, APAKEState.pendingRegViews] at h ⊢
    omega
  | sessionList vs =>
    rw [hs vs rfl]
    have h := length_encAPAKESessionViews_le s.sessionViews
    change (true :: true :: false :: encAPAKESessionViews s.sessionViews).length ≤ _
    simp only [List.length_cons, apakeMetaPot, assocWeightSum, APAKEState.sessionViews,
      List.map_map, Function.comp_def, APAKESessionRecord.toView] at h ⊢
    omega
  | sessionView v? =>
    have := hvl v? fun v he => hv v (.inl (congrArg _ he))
    change (encSilentOption encAPAKESessionView v?).length + 7 ≤ _
    omega
  | keyDelivered v? =>
    have := hvl v? fun v he => hv v (.inr (congrArg _ he))
    change (encSilentOption encAPAKESessionView v?).length + 8 ≤ _
    omega
  | fileStatus c | pendingRegStatus c =>
    cases c <;> simp [apakeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, apakeBackREquiv]
  | regDelivered _ | testResult _ =>
    simp [apakeBackPort, WordPort.ofEquiv, WordPort.ofDecoder, apakeBackREquiv]

private theorem fapakeOnBackdoor_reply_length_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (validKey : ℕ → Key → Bool) (bq : APAKEBackQ Key) (s : APAKEState Key)
    {y : APAKEBackR × APAKEState Key}
    (hy : y ∈ (fapakeOnBackdoor sampleKey bq s validKey).eval.support) :
    (apakeBackPort.reply y.1).length ≤ 29 * apakeMetaPot s + 18 := by
  have hp : ∀ {z}, y ∈ (pure z : ProbComp _).eval.support → y = z := fun h => by
    rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  have hkd : ∀ (v? : Option APAKESessionView),
      (∀ v, v? = some v → ∃ p sid rec, s.getRecord p sid = some rec ∧ v.uid = rec.uid) →
      (apakeBackPort.reply (.keyDelivered v?)).length ≤ 29 * apakeMetaPot s + 18 := fun v? h =>
    length_apakeBackPort_reply_le s _ (fun _ => nofun) (fun _ => nofun) (fun _ => nofun)
      fun v hv => by
        rcases hv with hv | hv <;> cases hv
        exact h v rfl
  cases bq with
  | listFiles =>
    rw [hp hy]
    exact length_apakeBackPort_reply_le s _ (fun _ h => (APAKEBackR.fileList.inj h).symm)
      (fun _ => nofun) (fun _ => nofun) fun _ h => by rcases h with h | h <;> cases h
  | listPendingRegs =>
    rw [hp hy]
    exact length_apakeBackPort_reply_le s _ (fun _ => nofun)
      (fun _ h => (APAKEBackR.pendingRegList.inj h).symm) (fun _ => nofun)
      fun _ h => by rcases h with h | h <;> cases h
  | listSessions =>
    rw [hp hy]
    exact length_apakeBackPort_reply_le s _ (fun _ => nofun) (fun _ => nofun)
      (fun _ h => (APAKEBackR.sessionList.inj h).symm)
      fun _ h => by rcases h with h | h <;> cases h
  | readSession sid p =>
    rw [hp hy]
    refine length_apakeBackPort_reply_le s _ (fun _ => nofun) (fun _ => nofun) (fun _ => nofun) ?_
    rintro v (hv | hv) <;> simp only [APAKEState.getView, reduceCtorEq,
      APAKEBackR.sessionView.injEq, Option.map_eq_some_iff] at hv
    rcases hv with ⟨rec, hr, rfl⟩
    exact ⟨p, sid, rec, hr, rfl⟩
  | abort sid p =>
    rw [hp hy]
    cases hr : s.getRecord p sid with
    | none => exact hkd none fun _ => nofun
    | some rec =>
      dsimp only
      split_ifs <;> exact hkd _ fun _ hv => ⟨p, sid, rec, hr, Option.some.inj hv ▸ rfl⟩
  | newKey sid p _ =>
    dsimp only [fapakeOnBackdoor] at hy
    cases hr : s.getRecord p sid <;> rw [hr] at hy <;> dsimp only at hy
    · exact hp hy ▸ hkd none fun _ => nofun
    · rename_i rec
      have h1 : ∀ v : APAKESessionView, v.uid = rec.uid →
          (apakeBackPort.reply (.keyDelivered (some v))).length ≤ 29 * apakeMetaPot s + 18 :=
        fun _ hu => hkd _ fun _ hv => ⟨p, sid, rec, hr, Option.some.inj hv ▸ hu⟩
      cases ho : rec.outcome.isSome <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at hy
      · split at hy
        · exact hp hy ▸ h1 _ rfl
        · supp_cases hy
          exact h1 _ rfl
      · exact hp hy ▸ h1 _ rfl
  | _ =>
    rw [hp hy]
    repeat' first | split | dsimp only
    all_goals
      exact length_apakeBackPort_reply_le s _ (fun _ => nofun) (fun _ => nofun) (fun _ => nofun)
        fun _ h => by rcases h with h | h <;> cases h

private theorem apakeMetaPot_onBackdoor_le {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (validKey : ℕ → Key → Bool) (bq : APAKEBackQ Key) (s : APAKEState Key)
    {y : APAKEBackR × APAKEState Key}
    (hy : y ∈ (fapakeOnBackdoor sampleKey bq s validKey).eval.support) :
    apakeMetaPot y.2 ≤ apakeMetaPot s ∧
      y.2.serverCorrupt = s.serverCorrupt ∧ y.2.clientCorrupt = s.clientCorrupt := by
  have hp : ∀ {z}, y ∈ (pure z : ProbComp _).eval.support → y = z := fun h => by
    rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  have hrec : ∀ {p sid r} (r' : APAKESessionRecord Key), s.getRecord p sid = some r →
      r'.uid = r.uid → apakeMetaPot (s.setRecord p sid r') ≤ apakeMetaPot s := fun r' hr hu => by
    have hw := assocWeightSum_upsertAssoc_of_some (fun (k : PAKESessionKey)
      (t : APAKESessionRecord Key) => k.sid.raw.length + t.uid.raw.length + 1) r' hr
    simp only [apakeMetaPot, APAKEState.setRecord, hu] at hw ⊢
    omega
  cases bq with
  | deliverRegister u =>
    rw [hp hy]
    cases hpr : s.getPendingReg u <;> dsimp only <;> try exact ⟨le_rfl, rfl, rfl⟩
    rename_i reg
    cases hd : reg.delivered <;> simp only [Bool.false_eq_true, ↓reduceIte, le_refl, and_self]
    set s₁ := s.setPendingReg u { reg with delivered := true } with hs₁
    have hwp := assocWeightSum_upsertAssoc_of_some (fun (u : APAKEUserId) (r : APAKEPendingReg) =>
      (if r.delivered then 1 else 2) * (u.raw.length + 1)) { reg with delivered := true } hpr
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hwp
    cases hf : s₁.getFile u <;> dsimp only <;> refine ⟨?_, rfl, rfl⟩
    · have hwf := assocWeightSum_upsertAssoc_of_none (fun (u : APAKEUserId) (_ : APAKEFileRecord) =>
        u.raw.length + 1) ⟨reg.password, s₁.serverCorrupt⟩ hf
      simp only [hs₁, apakeMetaPot, APAKEState.setFile, APAKEState.setPendingReg] at hwf ⊢
      omega
    · simp only [hs₁, apakeMetaPot, APAKEState.setPendingReg]
      omega
  | stealPwdFile u =>
    rw [hp hy]
    split_ifs <;> try exact ⟨le_rfl, rfl, rfl⟩
    cases hf : s.getFile u <;> dsimp only <;> try exact ⟨le_rfl, rfl, rfl⟩
    exact ⟨(apakeMetaPot_setFile_some_eq _ hf).le, rfl, rfl⟩
  | testPwd sid p _ =>
    rw [hp hy]
    cases hr : s.getRecord p sid <;> dsimp only <;> try exact ⟨le_rfl, rfl, rfl⟩
    split_ifs <;> try exact ⟨le_rfl, rfl, rfl⟩
    cases s.sessionPassword p _ <;>
      first | exact ⟨le_rfl, rfl, rfl⟩ | exact ⟨hrec _ hr rfl, rfl, rfl⟩
  | impersonate sid u =>
    rw [hp hy]
    cases s.getFile u <;> cases hr : s.getRecord 1 sid <;> dsimp only <;>
      try exact ⟨le_rfl, rfl, rfl⟩
    split_ifs <;> first | exact ⟨le_rfl, rfl, rfl⟩ | exact ⟨hrec _ hr rfl, rfl, rfl⟩
  | abort sid p =>
    rw [hp hy]
    cases hr : s.getRecord p sid <;> dsimp only <;> try exact ⟨le_rfl, rfl, rfl⟩
    split_ifs <;> first | exact ⟨hrec _ hr rfl, rfl, rfl⟩ | exact ⟨le_rfl, rfl, rfl⟩
  | newKey sid p _ =>
    dsimp only [fapakeOnBackdoor] at hy
    cases hr : s.getRecord p sid <;> rw [hr] at hy <;> dsimp only at hy <;>
      try exact hp hy ▸ ⟨le_rfl, rfl, rfl⟩
    rename_i rec
    cases ho : rec.outcome.isSome <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at hy <;>
      try exact hp hy ▸ ⟨le_rfl, rfl, rfl⟩
    split at hy
    · exact hp hy ▸ ⟨hrec _ hr rfl, rfl, rfl⟩
    · supp_cases hy
      exact ⟨hrec _ hr rfl, rfl, rfl⟩
  | _ => exact hp hy ▸ ⟨le_rfl, rfl, rfl⟩

/-! ### 3. Ideal `ProtocolCap` theorems -/

/-- Minimal-hypothesis `Computational.ProtocolCap` for `(selectFapake allowEnvCompromise keyLen)`
(`false` = `fapakeStaticUniform`, `true` = `fapakeUniform`): holds for **every** adversary `S`
(without `IsPPT`, `AdversaryRequestCostBounded`, or steadiness) assuming only
`PolynomiallyBounded keyLen` and `HasPolyRequestCost apakePartyPort control Z`. -/
theorem protocolCap_selectFapake (allowEnvCompromise : Bool) {keyLen : ℕ → ℕ}
    (hKey : PolynomiallyBounded keyLen) {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ProtocolCap apakePartyPort apakeBackPort
      (selectFapake allowEnvCompromise keyLen).toProtocol S C Z := by
  obtain ⟨cK, dK, hK⟩ := polynomiallyBounded_iff_le.mp hKey
  obtain ⟨B, hB, hZB⟩ := hZ
  let cap (e : EnvParam) : ℕ := 58 * B (e.secParam, e.aux) + cK * (e.secParam + 1) ^ dK + 20
  refine ⟨cap, by realize_ppt [cap], fun e State oracle sO s₀ hs₀ => ?_⟩
  have hcap : cap e = 58 * B (e.secParam, e.aux) + cK * (e.secParam + 1) ^ dK + 20 := rfl
  have hKe := hK e.secParam
  let sInit : APAKEState (List Bool) :=
    ⟨e.secParam, decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C), [], [], []⟩
  have hs0 : (s₀ : APAKEState (List Bool)) = sInit :=
    (PMF.mem_support_pure_iff sInit _).mp
      (Eq.mp (congrArg (fun p : PMF _ => s₀ ∈ p.support) (ProbComp.eval_pure sInit)) hs₀)
  have hpc := isCostBounded_partyOnly_absorb S C Z e.secParam e.aux
    ((hZB e.secParam e.aux).of_le fun op => by
      rcases op with _ | (_ | _) <;> first | exact le_rfl | exact Nat.zero_le _)
  let inv (rem : ℕ) (s : APAKEState (List Bool)) : Prop :=
    APAKECleanInv keyLen e.secParam s ∧ s.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧
      s.clientCorrupt = decide ((1 : Fin 2) ∈ C) ∧
      apakeMetaPot s + 2 * rem ≤ 2 * B (e.secParam, e.aux)
  refine repliesFitOn_corruptRouter_of_cost C
    ((selectFapake allowEnvCompromise keyLen).toProtocol e.secParam C) apakeBackPort
    (Sum.elim (fun pq => (apakePartyPort.query pq).length + 1) (fun _ => 0))
    e.replyBound (cap e) (by omega) oracle inv (fun hm ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩)
    ?_ ?_ ?_ hpc s₀ sO
    (hs0 ▸ ⟨⟨rfl, by simp [sInit]⟩, rfl, rfl, by simp [sInit, apakeMetaPot, assocWeightSum]⟩)
  · intro i x rem (s : APAKEState (List Bool)) r (s' : APAKEState (List Bool)) _
      ⟨hinv, hsc, hcc, hpot⟩ hr
    let v := if allowEnvCompromise then fapakeOnInput i x s else fapakeStaticOnInput i x s
    have heq : (r, s') = v := (PMF.mem_support_pure_iff v _).mp
      (Eq.mp (congrArg (fun p => (r, s') ∈ p.support)
        ((Machine.closeEval_sample (pure v)).trans (ProbComp.eval_pure v))) hr)
    have hpot' := apakeMetaPot_onInput_le allowEnvCompromise i x s
    obtain ⟨hsc', hcc', hinv', hout'⟩ := selectFapakeOnInput_post allowEnvCompromise i x hinv
    obtain ⟨rfl, rfl⟩ : r = v.1 ∧ s' = v.2 := ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    dsimp only [Sum.elim_inl, v] at hpot ⊢
    exact ⟨(length_apakePartyPort_reply_le hout').trans (by omega), hinv',
      hsc'.trans hsc, hcc'.trans hcc, by omega⟩
  · intro i x _ (s : APAKEState (List Bool)) hi ⟨_, hsc, hcc, _⟩
    have hic : s.isCorrupt i = true := by
      match i with
      | 0 => simp [APAKEState.isCorrupt, hsc, hi]
      | 1 => simp [APAKEState.isCorrupt, hcc, hi]
    have hv : (if allowEnvCompromise then fapakeOnInput i x s
        else fapakeStaticOnInput i x s) = (none, s) := by
      cases allowEnvCompromise <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · cases x <;> simp [fapakeStaticOnInput, fapakeOnInput, hic]
      · simp [fapakeOnInput, hic]
    exact ((Machine.closeEval_sample _).trans (ProbComp.eval_pure _)).trans (congrArg PMF.pure hv)
  · intro bq rem (s : APAKEState (List Bool)) r (s' : APAKEState (List Bool))
      ⟨hinv, hsc, hcc, hpot⟩ hr
    have hy : (r, s') ∈ (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) bq s
        (fun k key => decide (key.length = keyLen k))).eval.support :=
      Eq.mp (congrArg (fun p => (r, s') ∈ p.support) (Machine.closeEval_sample _)) hr
    have hrep := fapakeOnBackdoor_reply_length_le _ _ bq s hy
    obtain ⟨hpot', hsc', hcc'⟩ := apakeMetaPot_onBackdoor_le _ _ bq s hy
    dsimp only [Sum.elim_inr] at hpot hrep hpot'
    exact ⟨by omega, fapakeOnBackdoor_preserves_cleanInv bq hinv hy,
      hsc'.trans hsc, hcc'.trans hcc, by omega⟩

/-- `Computational.ProtocolCap` for the sanitized ideal proxy `fapakeCleanProto`, transported from
`protocolCap_selectFapake` via `eval_exec_fapakeCleanProto_eq`. -/
theorem protocolCap_fapakeCleanProto (allowEnvCompromise : Bool) {keyLen : ℕ → ℕ}
    (hKey : PolynomiallyBounded keyLen) {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost apakePartyPort control Z) :
    Computational.ProtocolCap apakePartyPort apakeBackPort
      (fapakeCleanProto allowEnvCompromise keyLen) S C Z :=
  Computational.protocolCap_of_eval_exec_eq
    (fun Z' κ => eval_exec_fapakeCleanProto_eq allowEnvCompromise keyLen _ C Z' κ [])
    (protocolCap_selectFapake allowEnvCompromise hKey control S C Z hZ)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
