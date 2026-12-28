/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Protocol Reply-Length Bridge for `HComMulWordOfHCom2OTExecCut`

Provides the `cap`-independent `RepliesFitOn` certificate for `hComMulWordProtocolOfHCom2OT`
along any cost-bounded `(A, Z)` composition, complementing `HComMulWordExecCutBridge`.

## Main results

* `Cslib.Crypto.Protocols.UC.exists_repliesFitOn_of_hComMulWordProtocolOfHCom2OT_empty`:
  `cap`-independent `RepliesFitOn` certificate for `hComMulWordProtocolOfHCom2OT` along any
  cost-bounded `(A, Z)` composition.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing Turing.MultiTapeTM

section CapIndepOTProtocol

private theorem lookup_cons_isSome {α β : Type} [BEq α] [LawfulBEq α]
    (a k : α) (v : β) (l : List (α × β))
    (h : (List.lookup k ((a, v) :: l)).isSome = true) :
    k = a ∨ (l.lookup k).isSome = true := by
  dsimp only [List.lookup] at h
  cases hk : (k == a)
  · simp only [hk] at h
    exact Or.inr h
  · exact Or.inl (beq_iff_eq.mp hk)

private theorem len_hcomParty_none_and_aborted :
    (hcomPartyPort.reply none).length ≤ 8 ∧
      (hcomPartyPort.reply (some .aborted)).length ≤ 8 ∧
      (hcomAndPartyPort.reply none).length ≤ 8 ∧
      (hcomAndPartyPort.reply (some .aborted)).length ≤ 8 := by
  decide

private theorem len_comAndNet_const :
    (comAndNetPort.reply .ack).length ≤ 16 ∧
      (comAndNetPort.reply (.challenge none)).length ≤ 16 ∧
      (comAndNetPort.reply (.proofAnn none)).length ≤ 16 := by
  decide

private theorem len_comAndNet_challenge (es : List Bool) :
    (comAndNetPort.reply (.challenge (some es))).length ≤ 2 * es.length + 16 := by
  change (encComAndNetR (.challenge (some es))).length ≤ _
  enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]

private theorem len_comAndNet_proofAnn (idA idB : ℕ) :
    (comAndNetPort.reply (.proofAnn (some (idA, idB)))).length ≤
      2 * ((encNat idA).length + (encNat idB).length) + 16 := by
  change (encComAndNetR (.proofAnn (some (idA, idB)))).length ≤ _
  enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]

private theorem len_hcomAndParty_verified (sender : Fin 2) (idA idB idD : ℕ) :
    (hcomAndPartyPort.reply (some (.andVerified sender idA idB idD))).length ≤
      2 * (hcomAndPartyPort.query (1 - sender, .queryAnd idA idB idD)).length + 16 := by
  have hs : (encFinEnum (Fin 2) sender).length ≤ 2 := by fin_cases sender <;> decide
  have hr : (encFinEnum (Fin 2) (1 - sender)).length ≤ 2 := by
    fin_cases sender <;> decide
  change (encSilentOption encHComAndOutput (some _)).length ≤
    2 * (encProd (encFinEnum (Fin 2)) encHComAndInput _).length + 16
  rw [encSilentOption_some, encHComAndOutput_apply]
  enc_len [encHComAndOutput_toSum, encHComAndInput_apply, encHComAndInput_toSum]

private theorem len_encHComInput_le_hcomAndQuery (i : Fin 2) (x : HComAndInput) :
    (match x with
      | .queryCommit id => (encHComInput (.queryCommit id)).length
      | .queryOpen ids => (encHComInput (.queryOpen ids)).length
      | _ => 0) ≤ (hcomAndPartyPort.query (i, x)).length := by
  cases x with
  | queryCommit id =>
    change (encHComInput (.queryCommit id)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
    enc_len [encHComInput_apply, encHComInput_toSum, encHComAndInput_apply,
      encHComAndInput_toSum]
  | queryOpen ids =>
    change (encHComInput (.queryOpen ids)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
    enc_len [encHComInput_apply, encHComInput_toSum, encHComAndInput_apply,
      encHComAndInput_toSum]
  | _ => simp

private theorem len_hcomMul_proveAnd_ids (i : Fin 2) (idA idB idD : ℕ) :
    (encNat idA).length + (encNat idB).length ≤
      (hcomMulPartyPort.query (i, .proveAnd idA idB idD)).length := by
  change (encNat idA).length + (encNat idB).length ≤
    (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
  enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]

private def HCom2SentinelInv (c : ℕ) (s : HCom2WordState) : Prop :=
  ∀ b : Fin 2, (s.bank b).cap = c ∧
    (∀ id ∈ (s.bank b).comDelivered, id < c) ∧
    (∀ id, ((s.bank b).bits.lookup id).isSome → id < c)

private theorem hcom2SentinelInv_stepInput {c : ℕ} {s : HCom2WordState}
    (hs : HCom2SentinelInv c s) (i : Fin 2) (x : HComInput) :
    HCom2SentinelInv c (s.stepInput i x).2 := by
  cases x with
  | commit id val =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
    by_cases hcond : (id < (s.bank i).cap && ((s.bank i).bits.lookup id).isNone) = true <;>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    · intro b
      rw [HCom2WordState.bank_setBank]
      by_cases hbi : b = i
      · subst hbi
        simp only [↓reduceIte]
        obtain ⟨hcap, hdel, hbits⟩ := hs b
        refine ⟨hcap, hdel, fun k hk => ?_⟩
        rcases lookup_cons_isSome id k val (s.bank b).bits hk with rfl | htail
        · exact lt_of_lt_of_eq (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1) hcap
        · exact hbits k htail
      · simp only [hbi, ↓reduceIte]
        exact hs b
    · rwa [HCom2WordState.setBank_self]
  | openLin ids =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
    by_cases hcond : (s.bank i).allCommitted ids = true <;>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    · intro b
      rw [HCom2WordState.bank_setBank]
      by_cases hbi : b = i
      · subst hbi
        simp only [↓reduceIte]
        exact hs b
      · simp only [hbi, ↓reduceIte]
        exact hs b
    · rwa [HCom2WordState.setBank_self]
  | queryCommit _ | queryOpen _ => exact hs

private theorem hcom2SentinelInv_stepBackdoor {c : ℕ} {s : HCom2WordState}
    (hs : HCom2SentinelInv c s) (bq : HCom2Backdoor) :
    HCom2SentinelInv c (s.stepBackdoor bq).2 := by
  intro b
  dsimp only [HCom2WordState.stepBackdoor]
  rw [HCom2WordState.bank_setBank]
  by_cases hbs : b = bq.sender
  · subst hbs
    obtain ⟨hcap, hdel, hbits⟩ := hs bq.sender
    simp only [↓reduceIte]
    cases bq.cmd <;> dsimp only [HComWordState.stepBackdoor]
    all_goals try split_ifs with hcond
    all_goals first
    | exact ⟨hcap, fun k hk => (List.mem_cons.mp hk).elim
        (fun h => h.symm ▸ hbits _ (Bool.and_eq_true _ _ |>.mp hcond).2) (hdel k), hbits⟩
    | exact ⟨hcap, hdel, hbits⟩
  · simpa only [hbs, ↓reduceIte] using hs b

private theorem fHCom2Word_closeEval_inl {cap' : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComInput) (s : HCom2WordState) :
    Machine.closeEval
        (((fHCom2Word cap').toProtocol κ C).handle (.inl (i, x)) |>.run s) =
      PMF.pure (HCom2WordState.stepInput i x s) := by
  change Machine.closeEval (ProbOracleComp.sample (pure (s.stepInput i x))) = _
  rw [Machine.closeEval_sample, ProbComp.eval_pure]

private theorem fHCom2Word_closeEval_inr {cap' : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (bq : HCom2Backdoor) (s : HCom2WordState) :
    Machine.closeEval (((fHCom2Word cap').toProtocol κ C).handle (.inr bq) |>.run s) =
      PMF.pure (HCom2WordState.stepBackdoor bq s) := by
  change Machine.closeEval (ProbOracleComp.sample (pure (s.stepBackdoor bq))) = _
  rw [Machine.closeEval_sample, ProbComp.eval_pure]

private theorem fHCom2Word_routed_step {cap' : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HCom2Backdoor}
    {s s' : HCom2WordState} {r : protocolSpec 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)) q}
    (hs : HCom2SentinelInv (cap' κ) s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle q).run s)).support) :
    HCom2SentinelInv (cap' κ) s' ∧ match q with
      | .inl _ => True
      | .inr subQ => (hCom2IdealNetPort.reply r).length ≤
          2 * (hCom2IdealNetPort.query subQ).length + 12 := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C _ hi, Machine.closeEval_pure,
        _root_.PMF.mem_support_pure_iff] at hq
      obtain ⟨-, rfl⟩ := Prod.mk.inj hq
      exact ⟨hs, trivial⟩
    · erw [corruptRouter_handle_inl_of_notMem C _ hi, fHCom2Word_closeEval_inl,
        _root_.PMF.mem_support_pure_iff] at hq
      obtain ⟨-, rfl⟩ := Prod.mk.inj hq
      exact ⟨hcom2SentinelInv_stepInput hs i x, trivial⟩
  · by_cases hi : i ∈ C
    · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
        (closeEval_corruptRouter_inr_inl_mem C ((fHCom2Word cap').toProtocol κ C) hi x s ▸ hq)
      erw [fHCom2Word_closeEval_inl, _root_.PMF.mem_support_pure_iff] at hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨hcom2SentinelInv_stepInput hs i x, ?_⟩
      have hlen := length_encHCom2WordState_reply_stepInput_le i x s
      have hx : (encHComInput x).length ≤
          (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length := by enc_len
      change (encSum (encOption encHComOutput) _ (.inl _)).length ≤
        2 * (encSum (encProd (encFinEnum (Fin 2)) encHComInput) _ (.inl (i, x))).length + 12
      rw [encSum_inl, encSum_inl, List.length_cons, List.length_cons]
      dsimp only [HCom2WordState.stepInput] at hlen
      dsimp only
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ (r, s')).mp
        (closeEval_corruptRouter_inr_inl_notMem C
          ((fHCom2Word cap').toProtocol κ C) hi x s ▸ hq))
      have h0 := len_hcomParty_none_and_aborted.1
      refine ⟨hs, ?_⟩
      change (encSum _ _ (.inl none)).length ≤ _
      rw [encSum_inl, List.length_cons]
      omega
  · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
      (closeEval_corruptRouter_inr_inr C ((fHCom2Word cap').toProtocol κ C) bq s ▸ hq)
    erw [fHCom2Word_closeEval_inr, _root_.PMF.mem_support_pure_iff] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨hcom2SentinelInv_stepBackdoor hs bq, ?_⟩
    have hlen := length_encHCom2WordState_reply_stepBackdoor_le bq s
    change (encSum _ (encOption encHComOutput) (.inr _)).length ≤
      2 * (encSum _ encHCom2Backdoor (.inr bq)).length + 12
    rw [encSum_inr, encSum_inr, List.length_cons, List.length_cons]
    dsimp only [HCom2WordState.stepBackdoor] at hlen
    dsimp only
    omega

private theorem fHCom2Word_sentinel_reply {cap' : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} {s s' : HCom2WordState} {r : Option HComOutput}
    (hs : HCom2SentinelInv (cap' κ) s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle
        (.inl (i, .queryCommit (cap' κ)))).run s)).support) :
    (hcomPartyPort.reply r).length ≤ 8 := by
  by_cases hi : i ∈ C
  · have hpure : Machine.closeEval (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle
        (.inl (i, .queryCommit (cap' κ)))).run s) = PMF.pure (none, s) := by
      rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff (none, s) (r, s')).mp
      (hpure ▸ hq))
    exact len_hcomParty_none_and_aborted.1
  · have hstep : Machine.closeEval (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle
        (.inl (i, .queryCommit (cap' κ)))).run s) =
        PMF.pure (HCom2WordState.stepInput i (.queryCommit (cap' κ)) s) := by
      rw [corruptRouter_handle_inl_of_notMem C _ hi]
      change Machine.closeEval
        (ProbOracleComp.sample (pure (s.stepInput i (.queryCommit (cap' κ))))) = _
      rw [Machine.closeEval_sample, ProbComp.eval_pure]
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ (r, s')).mp (hstep ▸ hq))
    have hnot : (s.bank (1 - i)).comDelivered.contains (cap' κ) = false := by
      rw [Bool.eq_false_iff, ne_eq]
      intro hc
      have hlt := (hs (1 - i)).2.1 (cap' κ) (List.contains_iff_mem.mp hc)
      omega
    dsimp only [HCom2WordState.stepInput, HComWordState.stepReceiver]
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact len_hcomParty_none_and_aborted.2.1
    · exact len_hcomParty_none_and_aborted.1

private theorem fHCom2Word_party_reply {cap' : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} {x : HComInput} {s s' : HCom2WordState} {r : Option HComOutput}
    (hq : (r, s') ∈ (Machine.closeEval (((corruptRouter C
      ((fHCom2Word cap').toProtocol κ C)).handle (.inl (i, x))).run s)).support) :
    (hcomPartyPort.reply r).length ≤ 2 * (encHComInput x).length + 8 := by
  by_cases hi : i ∈ C
  · have hpure : Machine.closeEval (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle
        (.inl (i, x))).run s) = PMF.pure (none, s) := by
      rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff (none, s) (r, s')).mp
      (hpure ▸ hq))
    exact len_hcomParty_none_and_aborted.1.trans (Nat.le_add_left _ _)
  · have hstep : Machine.closeEval (((corruptRouter C ((fHCom2Word cap').toProtocol κ C)).handle
        (.inl (i, x))).run s) = PMF.pure (HCom2WordState.stepInput i x s) := by
      rw [corruptRouter_handle_inl_of_notMem C _ hi]
      change Machine.closeEval (ProbOracleComp.sample (pure (s.stepInput i x))) = _
      rw [Machine.closeEval_sample, ProbComp.eval_pure]
    obtain ⟨rfl, _⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ (r, s')).mp (hstep ▸ hq))
    exact length_encHCom2WordState_reply_stepInput_le i x s

private def SafeComAndProg (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (P : α → Prop) (prog : ProbOracleComp ComAndProtocolWord.HCom2PartySpec α) : Prop :=
  ∀ sF : (corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)).State,
    HCom2SentinelInv (extCap (mulExtCap cap) κ) sF →
    ∀ x ∈ (Machine.closeEval
      ((corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)).runFrom
        (liftParty prog) sF)).support,
      P x.1 ∧ HCom2SentinelInv (extCap (mulExtCap cap) κ) x.2

private theorem safeComAndProg_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} {a : α} (ha : P a) : SafeComAndProg cap κ C P (pure a) := by
  intro sF hsF x hx
  rw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    _root_.PMF.mem_support_pure_iff] at hx
  exact hx ▸ ⟨ha, hsF⟩

private theorem safeComAndProg_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    {Q : α → Prop} {P : β → Prop} {p : ProbOracleComp ComAndProtocolWord.HCom2PartySpec α}
    {k : α → ProbOracleComp ComAndProtocolWord.HCom2PartySpec β}
    (hp : SafeComAndProg cap κ C Q p) (hk : ∀ a, Q a → SafeComAndProg cap κ C P (k a)) :
    SafeComAndProg cap κ C P (p >>= k) := by
  intro sF hsF x hx
  rw [liftParty_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    _root_.PMF.mem_support_bind_iff] at hx
  obtain ⟨⟨a, sMid⟩, ha, hx'⟩ := hx
  obtain ⟨hQa, hsMid⟩ := hp sF hsF (a, sMid) ha
  exact hk a hQa sMid hsMid x hx'

private theorem safeComAndProg_sample {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} (d : ProbComp α) (hd : ∀ a ∈ d.eval.support, P a) :
    SafeComAndProg cap κ C P (ProbOracleComp.sample d) := by
  intro sF hsF x hx
  rw [liftParty_sample, Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample,
    _root_.PMF.mem_support_map_iff] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨hd a ha, hsF⟩

private theorem safeComAndProg_ite {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} {c : Prop} [Decidable c]
    {t e : ProbOracleComp ComAndProtocolWord.HCom2PartySpec α}
    (ht : c → SafeComAndProg cap κ C P t) (he : ¬ c → SafeComAndProg cap κ C P e) :
    SafeComAndProg cap κ C P (if c then t else e) := by
  split_ifs with h
  · exact ht h
  · exact he h

private theorem safeComAndProg_queryAny {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (subq : HComInput) :
    SafeComAndProg cap κ C (fun _ => True)
      (ProbOracleComp.query (spec := ComAndProtocolWord.HCom2PartySpec) (i, subq)) := by
  intro sF hsF x hx
  rw [liftParty_query] at hx
  dsimp only [queryParty] at hx
  rw [Machine.runFrom_query] at hx
  exact ⟨trivial, (fHCom2Word_routed_step hsF hx).1⟩

private theorem safeComAndProg_querySentinel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) :
    SafeComAndProg cap κ C (fun o => (hcomPartyPort.reply o).length ≤ 8)
      (ProbOracleComp.query (spec := ComAndProtocolWord.HCom2PartySpec)
        (i, .queryCommit (extCap (mulExtCap cap) κ))) := by
  intro sF hsF x hx
  rw [liftParty_query] at hx
  dsimp only [queryParty] at hx
  rw [Machine.runFrom_query] at hx
  exact ⟨fHCom2Word_sentinel_reply hsF hx, (fHCom2Word_routed_step hsF hx).1⟩

private theorem safeComAndProg_queryInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (subq : HComInput) :
    SafeComAndProg cap κ C
      (fun o => (hcomPartyPort.reply o).length ≤ 2 * (encHComInput subq).length + 8)
      (ProbOracleComp.query (spec := ComAndProtocolWord.HCom2PartySpec) (i, subq)) := by
  intro sF hsF x hx
  rw [liftParty_query] at hx
  dsimp only [queryParty] at hx
  rw [Machine.runFrom_query] at hx
  exact ⟨fHCom2Word_party_reply hx, (fHCom2Word_routed_step hsF hx).1⟩

private theorem safeComAndProg_indexedLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    (body : ℕ → α → ProbOracleComp ComAndProtocolWord.HCom2PartySpec α)
    (hbody : ∀ k acc, SafeComAndProg cap κ C (fun _ => True) (body k acc)) (init : α) (m : ℕ) :
    SafeComAndProg cap κ C (fun _ => True) (ComAndProtocolWord.indexedLoop body init m) := by
  have hit : ∀ n st, SafeComAndProg cap κ C (fun _ => True)
      (OracleComp.iterate n (ComAndProtocolWord.indexedStep body) st) := by
    intro n
    induction n with
    | zero => intro st; exact safeComAndProg_pure trivial
    | succ n ih =>
      intro st
      rw [OracleComp.iterate_succ_bind]
      refine safeComAndProg_bind (Q := fun _ => True) ?_ (fun st' _ => ih st')
      dsimp only [ComAndProtocolWord.indexedStep]
      rw [map_eq_bind_pure_comp]
      exact safeComAndProg_bind (Q := fun _ => True) (hbody st.1 st.2)
        (fun _ _ => safeComAndProg_pure trivial)
  dsimp only [ComAndProtocolWord.indexedLoop]
  rw [map_eq_bind_pure_comp]
  exact safeComAndProg_bind (Q := fun _ => True) (hit m (0, init))
    (fun _ _ => safeComAndProg_pure trivial)

private theorem safeComAndProg_senderPairLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (p : Fin 2) (q₁ q₂ : ℕ → HComInput) (m : ℕ) :
    SafeComAndProg cap κ C (fun _ => True)
      (ComAndProtocolWord.senderPairLoopWord p q₁ q₂ m) :=
  safeComAndProg_indexedLoop _ (fun k _ =>
    safeComAndProg_bind (safeComAndProg_queryAny p (q₁ k)) fun _ _ =>
      safeComAndProg_bind (safeComAndProg_queryAny p (q₂ k)) fun _ _ =>
        safeComAndProg_pure trivial) () m

private theorem safeComAndProg_checkAuxComLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (v : Fin 2) (c idD m : ℕ) :
    SafeComAndProg cap κ C (fun _ => True)
      (ComAndProtocolWord.checkAuxComLoopWord v c κ idD m) := by
  dsimp only [ComAndProtocolWord.checkAuxComLoopWord]
  exact safeComAndProg_indexedLoop _ (fun _ ok => by
    dsimp only [ComAndProtocolWord.checkAuxComBody]
    cases ok
    · simp only [Bool.not_false, ↓reduceIte]
      exact safeComAndProg_pure trivial
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact safeComAndProg_bind (Q := fun _ => True) (safeComAndProg_queryAny v _) fun _ _ =>
        safeComAndProg_bind (Q := fun _ => True) (safeComAndProg_queryAny v _) fun _ _ =>
          safeComAndProg_pure trivial) true m

private theorem safeComAndProg_verifyAuxLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (v : Fin 2) (c idD idA idB : ℕ) (es : List Bool) (m : ℕ) :
    SafeComAndProg cap κ C (fun _ => True)
      (ComAndProtocolWord.verifyAuxLoopWord v c κ idD idA idB es m) := by
  dsimp only [ComAndProtocolWord.verifyAuxLoopWord]
  refine safeComAndProg_indexedLoop (α := VerifyStatus)
    (ComAndProtocolWord.verifyAuxBody v c κ idD idA idB es) (fun _ st => ?_) .accepted m
  dsimp only [ComAndProtocolWord.verifyAuxBody]
  by_cases hst : (st == .rejected) = true <;>
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
  · exact safeComAndProg_pure trivial
  · refine safeComAndProg_bind (Q := fun _ => True)
      (safeComAndProg_queryAny v _) fun o1 _ => ?_
    cases ComAndProtocolWord.openedBit? o1
    · exact safeComAndProg_pure trivial
    · exact safeComAndProg_bind (Q := fun _ => True)
        (safeComAndProg_queryAny v _) fun _ _ => safeComAndProg_pure trivial

private def ComAndProverBound (B : ℕ) (s : ComAndHybridWordState) : Prop :=
  ∀ (j : Fin 2) idD st, (idD, st) ∈ s.proverList j → match st with
    | .idle => True
    | .committed idA idB _ | .responded idA idB =>
      (encNat idA).length + (encNat idB).length ≤ B

private theorem comAndProverBound_setBit {B : ℕ} {s : ComAndHybridWordState}
    (hs : ComAndProverBound B s) (i : Fin 2) (id : ℕ) (b : Bool) :
    ComAndProverBound B (s.setBit i id b) := by
  intro j idD st hmem
  have hsame : (s.setBit i id b).proverList j = s.proverList j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsame] at hmem
  exact hs j idD st hmem

private theorem comAndProverBound_setVerifier {B : ℕ} {s : ComAndHybridWordState}
    (hs : ComAndProverBound B s) (sender : Fin 2) (idD : ℕ) (st : VerifierProofState) :
    ComAndProverBound B (s.setVerifier sender idD st) := by
  intro j idD' st' hmem
  have hsame : (s.setVerifier sender idD st).proverList j = s.proverList j := by
    fin_cases sender <;> fin_cases j <;> rfl
  rw [hsame] at hmem
  exact hs j idD' st' hmem

private theorem comAndProverBound_setProver {B : ℕ} {s : ComAndHybridWordState}
    (hs : ComAndProverBound B s) (p : Fin 2) (idD : ℕ) (st : ProverProofState)
    (hst : match st with
      | .idle => True
      | .committed idA idB _ | .responded idA idB =>
        (encNat idA).length + (encNat idB).length ≤ B) :
    ComAndProverBound B (s.setProver p idD st) := by
  intro j idD' st' hmem
  by_cases hjp : j = p
  · subst hjp
    have hcons : (idD', st') ∈ (idD, st) :: s.proverList j := by
      fin_cases j <;> simpa [ComAndHybridWordState.setProver, ComAndHybridWordState.proverList]
        using hmem
    rcases List.mem_cons.mp hcons with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hst
    · exact hs j idD' st' htail
  · have hsame : (s.setProver p idD st).proverList j = s.proverList j := by
      fin_cases p <;> fin_cases j <;> first | contradiction | rfl
    rw [hsame] at hmem
    exact hs j idD' st' hmem

private theorem comAndProverBound_proverAt_ann {c B : ℕ} {s : ComAndHybridWordState}
    (hs : ComAndProverBound B s) (sender : Fin 2) (idD idA idB : ℕ)
    (hann : (s.proverAt c sender idD).ann? = some (idA, idB)) :
    (encNat idA).length + (encNat idB).length ≤ B := by
  dsimp only [ComAndHybridWordState.proverAt] at hann
  split_ifs at hann with hok
  · cases hl : (s.proverList sender).lookup idD with
    | none => simp [hl, ProverProofState.ann?] at hann
    | some st =>
      have hmem := List.mem_of_lookup_eq_some hl
      have hst := hs sender idD st hmem
      rw [hl] at hann
      dsimp only [Option.getD] at hann
      cases st with
      | idle => simp [ProverProofState.ann?] at hann
      | committed a b _ | responded a b =>
        simp only [ProverProofState.ann?, Option.some.injEq, Prod.mk.injEq] at hann
        obtain ⟨rfl, rfl⟩ := hann
        exact hst
  · simp [ProverProofState.ann?] at hann

private def ComAndWordInv (cap : ℕ → ℕ) (B κ : ℕ) (s : ComAndHybridWordState × HCom2WordState) :
    Prop :=
  ComAndProverBound B s.1 ∧ HCom2SentinelInv (extCap (mulExtCap cap) κ) s.2

private theorem comAnd_pollHCom_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (subq : HComInput) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res : Option HComAndOutput × ComAndHybridWordState =>
        ComAndProverBound B res.2 ∧
          (hcomAndPartyPort.reply res.1).length ≤ 2 * (encHComInput subq).length + 12)
      (ComAndProtocolWord.pollHComWord i subq sC) := by
  dsimp only [ComAndProtocolWord.pollHComWord]
  refine safeComAndProg_bind (safeComAndProg_queryInput i subq) fun o ho =>
    safeComAndProg_pure ⟨hsC, ?_⟩
  exact (len_toAnd_opt_le o).trans (by omega)

private theorem comAnd_pollHCom_sentinel (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res : Option HComAndOutput × ComAndHybridWordState =>
        ComAndProverBound B res.2 ∧ (hcomAndPartyPort.reply res.1).length ≤ 12)
      (ComAndProtocolWord.pollHComWord i (.queryCommit (extCap (mulExtCap cap) κ)) sC) := by
  dsimp only [ComAndProtocolWord.pollHComWord]
  refine safeComAndProg_bind (safeComAndProg_querySentinel i) fun o ho =>
    safeComAndProg_pure ⟨hsC, ?_⟩
  exact (len_toAnd_opt_le o).trans (by omega)

private theorem comAnd_party_proveAnd_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (idA idB idD : ℕ) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC)
    (hid : (encNat idA).length + (encNat idB).length ≤ B) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧ (hcomAndPartyPort.reply res.1).length ≤ 12)
      (ComAndProtocolWord.partyHandleWord (mulExtCap cap) κ C i (.proveAnd idA idB idD) sC) := by
  dsimp only [ComAndProtocolWord.partyHandleWord]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · exact safeComAndProg_pure ⟨hsC, len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩
  · by_cases hcond : (decide (sC.proverAt (mulExtCap cap κ) i idD = .idle) &&
        bitsAndHolds (sC.bitAt (mulExtCap cap κ) i) idA idB idD) = true <;>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    · refine safeComAndProg_bind (safeComAndProg_sample _ fun _ _ => trivial) fun rBits _ =>
        safeComAndProg_bind (safeComAndProg_senderPairLoop i _ _ κ) fun _ _ =>
          safeComAndProg_pure ⟨comAndProverBound_setProver hsC i idD
            (.committed idA idB rBits) hid, len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩
    · exact safeComAndProg_pure ⟨hsC, len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩

private theorem comAnd_party_queryAnd_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (idA idB idD : ℕ) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (hcomAndPartyPort.reply res.1).length ≤
          2 * (hcomAndPartyPort.query (i, .queryAnd idA idB idD)).length + 16)
      (ComAndProtocolWord.partyHandleWord (mulExtCap cap) κ C i (.queryAnd idA idB idD) sC) := by
  dsimp only [ComAndProtocolWord.partyHandleWord]
  refine safeComAndProg_ite (fun _ => safeComAndProg_pure
    ⟨hsC, len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩) fun _ => ?_
  cases hvf : sC.verifierAt (mulExtCap cap κ) κ (1 - i) idD with
  | aborted =>
    exact safeComAndProg_pure ⟨hsC, len_hcomParty_none_and_aborted.2.2.2.trans (by omega)⟩
  | verified idA' idB' =>
    refine safeComAndProg_ite (fun _ => safeComAndProg_pure ⟨hsC, ?_⟩) fun _ => ?_
    · have hs1 := len_hcomAndParty_verified (1 - i) idA idB idD
      rwa [show (1 : Fin 2) - (1 - i) = i by fin_cases i <;> decide] at hs1
    · exact fun sF hsF x hx => let h := comAnd_pollHCom_sentinel cap B κ C i sC hsC sF hsF x hx
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
  | idle | challenged _ _ _ => exact fun sF hsF x hx =>
      let h := comAnd_pollHCom_sentinel cap B κ C i sC hsC sF hsF x hx
      ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩

private theorem comAnd_partyHandle_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC)
    (hprove : i ∉ C → ∀ idA idB idD, x = .proveAnd idA idB idD →
      (encNat idA).length + (encNat idB).length ≤ B) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (hcomAndPartyPort.reply res.1).length ≤
          2 * (hcomAndPartyPort.query (i, x)).length + 16)
      (ComAndProtocolWord.partyHandleWord (mulExtCap cap) κ C i x sC) := by
  have hNone : SafeComAndProg cap κ C (fun res => ComAndProverBound B res.2 ∧
      (hcomAndPartyPort.reply res.1).length ≤ 2 * (hcomAndPartyPort.query (i, x)).length + 16)
      (pure (none, sC)) :=
    safeComAndProg_pure ⟨hsC, len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩
  cases x with
  | commit id b =>
    dsimp only [ComAndProtocolWord.partyHandleWord]
    exact safeComAndProg_ite (fun _ => hNone) fun _ => safeComAndProg_ite
      (fun _ => safeComAndProg_bind (safeComAndProg_queryAny i _) fun _ _ =>
        safeComAndProg_pure ⟨comAndProverBound_setBit hsC i id b,
          len_hcomParty_none_and_aborted.2.2.1.trans (by omega)⟩) fun _ => hNone
  | openLin ids =>
    dsimp only [ComAndProtocolWord.partyHandleWord]
    exact safeComAndProg_ite (fun _ => hNone) fun _ => safeComAndProg_ite
      (fun _ => safeComAndProg_bind (safeComAndProg_queryAny i _) fun _ _ => hNone)
      fun _ => hNone
  | queryCommit id =>
    dsimp only [ComAndProtocolWord.partyHandleWord]
    have hq := len_encHComInput_le_hcomAndQuery i (.queryCommit id)
    dsimp only at hq
    split_ifs <;> try exact hNone
    · exact fun sF hsF y hy =>
        let h := comAnd_pollHCom_step cap B κ C i (.queryCommit id) sC hsC sF hsF y hy
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
    · exact fun sF hsF y hy => let h := comAnd_pollHCom_sentinel cap B κ C i sC hsC sF hsF y hy
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
  | queryOpen ids =>
    dsimp only [ComAndProtocolWord.partyHandleWord]
    have hq := len_encHComInput_le_hcomAndQuery i (.queryOpen ids)
    dsimp only at hq
    split_ifs <;> try exact hNone
    · exact fun sF hsF y hy =>
        let h := comAnd_pollHCom_step cap B κ C i (.queryOpen ids) sC hsC sF hsF y hy
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
    · exact fun sF hsF y hy => let h := comAnd_pollHCom_sentinel cap B κ C i sC hsC sF hsF y hy
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
  | proveAnd idA idB idD =>
    by_cases hi : i ∈ C
    · simpa only [ComAndProtocolWord.partyHandleWord, hi, ↓reduceIte] using hNone
    · exact fun sF hsF y hy =>
        let h := comAnd_party_proveAnd_step cap B κ C i idA idB idD sC hsC
          (hprove hi idA idB idD rfl) sF hsF y hy
        ⟨⟨h.1.1, h.1.2.trans (by omega)⟩, h.2⟩
  | queryAnd idA idB idD => exact comAnd_party_queryAnd_step cap B κ C i idA idB idD sC hsC

private theorem comAnd_net_sendChallenge_idle (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sC : ComAndHybridWordState)
    (hsC : ComAndProverBound B sC)
    (hnone : SafeComAndProg cap κ C (fun (res : ComAndNetR × ComAndHybridWordState) =>
      ComAndProverBound B res.2 ∧ (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (pure (ComAndNetR.challenge none, sC)))
    (hvf : sC.verifierAt (mulExtCap cap κ) κ sender idD = .idle) (hv : 1 - sender ∉ C) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (ComAndProtocolWord.netHandleWord (mulExtCap cap) κ C
        (.sendChallenge sender idA idB idD) sC) := by
  dsimp only [ComAndProtocolWord.netHandleWord]
  simp only [hv, ↓reduceIte, hvf]
  exact safeComAndProg_ite (fun _ => safeComAndProg_bind (safeComAndProg_queryAny _ _)
    fun ab _ => safeComAndProg_ite (fun _ => hnone) fun _ =>
    safeComAndProg_bind (safeComAndProg_queryAny _ _) fun _ _ =>
    safeComAndProg_bind (safeComAndProg_queryAny _ _) fun _ _ =>
    safeComAndProg_bind (safeComAndProg_queryAny _ _) fun _ _ =>
    safeComAndProg_bind (safeComAndProg_checkAuxComLoop _ _ _ κ) fun _ _ =>
    safeComAndProg_ite (fun _ => safeComAndProg_bind
      (safeComAndProg_sample _ fun _ hes => length_sampleBits_of_mem_eval_support hes) fun es hes =>
      safeComAndProg_pure ⟨comAndProverBound_setVerifier hsC sender idD _,
        ((len_comAndNet_challenge es).trans (by rw [hes])).trans (by omega)⟩)
      fun _ => hnone) fun _ => hnone

private theorem comAnd_net_sendChallenge_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idA idB idD : ℕ) (sC : ComAndHybridWordState)
    (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (ComAndProtocolWord.netHandleWord (mulExtCap cap) κ C
        (.sendChallenge sender idA idB idD) sC) := by
  let hnone : SafeComAndProg cap κ C (fun res => ComAndProverBound B res.2 ∧
      (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (pure (ComAndNetR.challenge none, sC)) :=
    safeComAndProg_pure ⟨hsC, len_comAndNet_const.2.1.trans (Nat.le_add_left _ _)⟩
  by_cases hv : 1 - sender ∈ C
  · simpa only [ComAndProtocolWord.netHandleWord, hv, ↓reduceIte] using hnone
  · cases hvf : sC.verifierAt (mulExtCap cap κ) κ sender idD with
    | idle =>
      exact comAnd_net_sendChallenge_idle cap B κ C sender idA idB idD sC hsC hnone hvf hv
    | verified _ _ | aborted =>
      simpa only [ComAndProtocolWord.netHandleWord, hv, ↓reduceIte, hvf] using hnone
    | challenged idA' idB' es =>
      dsimp only [ComAndProtocolWord.netHandleWord]
      simp only [hv, ↓reduceIte, hvf]
      refine safeComAndProg_ite (fun _ => safeComAndProg_pure ⟨hsC, ?_⟩) fun _ => hnone
      have hvb := ComAndProtocolWord.verifierAt_inBounds (by rw [hvf]; simp)
      rw [hvf] at hvb
      simp only [ComAndProtocolWord.verifierInBounds, Bool.and_eq_true, decide_eq_true_eq] at hvb
      exact ((len_comAndNet_challenge es).trans (by rw [hvb.2.2])).trans (by omega)

private theorem comAnd_net_finishVerify_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (sender : Fin 2) (idD : ℕ) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (ComAndProtocolWord.netHandleWord (mulExtCap cap) κ C (.finishVerify sender idD) sC) := by
  have hack : SafeComAndProg cap κ C (fun res => ComAndProverBound B res.2 ∧
      (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16) (pure (.ack, sC)) :=
    safeComAndProg_pure ⟨hsC, len_comAndNet_const.1.trans (Nat.le_add_left _ _)⟩
  dsimp only [ComAndProtocolWord.netHandleWord]
  refine safeComAndProg_ite (fun _ => hack) fun _ => ?_
  cases sC.verifierAt (mulExtCap cap κ) κ sender idD with
  | idle | verified _ _ | aborted => exact hack
  | challenged idA idB es =>
    refine safeComAndProg_bind (safeComAndProg_queryAny _ _) fun ab _ => safeComAndProg_ite
      (fun _ => hack) fun _ =>
      safeComAndProg_bind (safeComAndProg_verifyAuxLoop _ _ idD idA idB es κ) fun st _ => by
        cases st <;> exact safeComAndProg_pure ⟨by
          first | exact comAndProverBound_setVerifier hsC _ _ _ | exact hsC,
          len_comAndNet_const.1.trans (Nat.le_add_left _ _)⟩

private theorem comAnd_netHandle_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (sC : ComAndHybridWordState) (hsC : ComAndProverBound B sC) :
    SafeComAndProg cap κ C
      (fun res => ComAndProverBound B res.2 ∧
        (comAndNetPort.reply res.1).length ≤ 2 * B + 2 * κ + 16)
      (ComAndProtocolWord.netHandleWord (mulExtCap cap) κ C nq sC) := by
  have hack : (comAndNetPort.reply .ack).length ≤ 2 * B + 2 * κ + 16 :=
    len_comAndNet_const.1.trans (Nat.le_add_left _ _)
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact comAnd_net_sendChallenge_step cap B κ C sender idA idB idD sC hsC
  | finishVerify sender idD =>
    exact comAnd_net_finishVerify_step cap B κ C sender idD sC hsC
  | readProof sender idD =>
    dsimp only [ComAndProtocolWord.netHandleWord]
    refine safeComAndProg_ite (fun _ => safeComAndProg_pure
      ⟨hsC, len_comAndNet_const.2.2.trans (Nat.le_add_left _ _)⟩) fun _ => ?_
    cases hann : (sC.proverAt (mulExtCap cap κ) sender idD).ann? with
    | none => exact safeComAndProg_pure ⟨hsC, len_comAndNet_const.2.2.trans (Nat.le_add_left _ _)⟩
    | some p => exact safeComAndProg_pure ⟨hsC, (len_comAndNet_proofAnn p.1 p.2).trans (by
        have hb := comAndProverBound_proverAt_ann hsC sender idD p.1 p.2 hann
        omega)⟩
  | deliverChallenge sender idD es =>
    dsimp only [ComAndProtocolWord.netHandleWord]
    refine safeComAndProg_ite (fun _ => safeComAndProg_pure ⟨hsC, hack⟩) fun _ => ?_
    cases hpr : sC.proverAt (mulExtCap cap κ) sender idD with
    | idle | responded _ _ => exact safeComAndProg_pure ⟨hsC, hack⟩
    | committed idA idB _ =>
      exact safeComAndProg_ite (fun _ => safeComAndProg_bind
        (safeComAndProg_senderPairLoop sender _ _ κ) fun _ _ =>
        safeComAndProg_pure ⟨comAndProverBound_setProver hsC sender idD (.responded idA idB)
          (comAndProverBound_proverAt_ann hsC sender idD idA idB (by rw [hpr]; rfl)), hack⟩)
        fun _ => safeComAndProg_pure ⟨hsC, hack⟩

private theorem comAnd_hybridWrap_comp_step {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × HComAndInput) ⊕ ComAndFullNetQ}
    {sC s'1 : ComAndHybridWordState}
    {sF s'2 : (corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)).State}
    {out : protocolSpec 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR q}
    (h : (out, (s'1, s'2)) ∈ (Machine.closeEval
      (((comAndWordProtocol (mulExtCap cap) κ C).handle q).run (sC, sF))).support) :
    ((out, s'1), s'2) ∈ (Machine.closeEval
      ((corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)).runFrom
        (((hybridWrap (comAndHybridWord (mulExtCap cap) κ C)).handle q).run sC) sF)).support := by
  have hce := Machine.closeEval_comp_handle (hybridWrap (comAndHybridWord (mulExtCap cap) κ C))
    (corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)) q sC sF
  change (out, (s'1, s'2)) ∈ (Machine.closeEval
    ((((hybridWrap (comAndHybridWord (mulExtCap cap) κ C)).comp
      (corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C))).handle q).run
      (sC, sF))).support at h
  obtain ⟨⟨w, sF'⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hce ▸ h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  obtain ⟨h21, h22⟩ := Prod.mk.inj h2
  exact (Prod.ext (Prod.ext h1 h21) h22 : (w, sF') = ((out, s'1), s'2)) ▸ hw

private theorem comAnd_routed_inr_inr_unwrap {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2Backdoor}
    {sC s'1 : ComAndHybridWordState} {sF s'2 : HCom2WordState}
    {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hq : (r, (s'1, s'2)) ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
        (.inr (.inr nq))).run (sC, sF))).support) :
    ∃ out, r = .inr out ∧ ((out, s'1), s'2) ∈ (Machine.closeEval
      ((corruptRouter C ((fHCom2Word (extCap (mulExtCap cap))).toProtocol κ C)).runFrom
        (((hybridWrap (comAndHybridWord (mulExtCap cap) κ C)).handle (.inr nq)).run sC)
        sF)).support := by
  obtain ⟨⟨out, s1', s2'⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
    (closeEval_corruptRouter_inr_inr C (comAndWordProtocol (mulExtCap cap) κ C) nq (sC, sF) ▸ hq)
  obtain ⟨rfl, hp⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨out, rfl, comAnd_hybridWrap_comp_step hw⟩

private theorem comAnd_routed_honestParty_step (cap : ℕ → ℕ) (BState Bq κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (hqLen : (hcomAndPartyPort.query (i, x)).length ≤ Bq)
    (hprove : ∀ idA idB idD, x = .proveAnd idA idB idD →
      (encNat idA).length + (encNat idB).length ≤ BState)
    {s s' : (corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).State}
    {r : Option HComAndOutput}
    (hs : ComAndWordInv cap BState κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
        (.inl (i, x))).run s)).support) :
    ComAndWordInv cap BState κ s' ∧
      (hcomAndPartyPort.reply r).length ≤ 2 * Bq + 16 := by
  by_cases hi : i ∈ C
  · have hpure : Machine.closeEval (((corruptRouter C
        (comAndWordProtocol (mulExtCap cap) κ C)).handle (.inl (i, x))).run s) =
        PMF.pure (none, s) := by rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
    obtain ⟨rfl, rfl⟩ := (_root_.PMF.mem_support_pure_iff (none, s) (r, s')).mp (hpure ▸ hq)
    exact ⟨hs, len_hcomParty_none_and_aborted.2.2.1.trans (Nat.le_add_left _ _)⟩
  · rcases s with ⟨sC, sF⟩
    rcases s' with ⟨s'1, s'2⟩
    rw [corruptRouter_handle_inl_of_notMem C _ hi] at hq
    have hres := comAnd_partyHandle_step cap BState κ C i x sC hs.1 (fun _ => hprove) sF hs.2
      ((r, s'1), s'2) (comAnd_hybridWrap_comp_step hq)
    exact ⟨⟨hres.1.1, hres.2⟩, hres.1.2.trans (by omega)⟩

private theorem comAnd_routed_corruptParty_step (cap : ℕ → ℕ) (BState κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    {s s' : (corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).State}
    {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hs : ComAndWordInv cap BState κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
        (.inr (.inl (i, x)))).run s)).support) :
    ComAndWordInv cap BState κ s' ∧
      ((WordPort.sum hcomAndPartyPort comAndFullNetPort).reply r).length ≤ 16 := by
  have h0 := len_hcomParty_none_and_aborted.2.2.1
  by_cases hi : i ∈ C
  · obtain ⟨⟨out, s'1, s'2⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
      (closeEval_corruptRouter_inr_inl_mem C (comAndWordProtocol (mulExtCap cap) κ C) hi x s ▸ hq)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hw' := comAnd_hybridWrap_comp_step hw
    have hres := comAnd_partyHandle_step cap BState κ C i x s.1 hs.1 (fun h => absurd hi h)
      s.2 hs.2 ((out, s'1), s'2) hw'
    dsimp only [hybridWrap, hybridWrapWith, comAndHybridWord, StateT.run,
      ComAndProtocolWord.partyHandleWord] at hw'
    simp only [hi, ↓reduceIte, liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure] at hw'
    erw [_root_.PMF.mem_support_pure_iff] at hw'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Prod.mk.inj hw').1
    refine ⟨⟨hres.1.1, hres.2⟩, ?_⟩
    change (encSum _ _ (.inl none)).length ≤ 16
    enc_len
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ (r, s')).mp
      (closeEval_corruptRouter_inr_inl_notMem C
        (comAndWordProtocol (mulExtCap cap) κ C) hi x s ▸ hq))
    refine ⟨hs, ?_⟩
    change (encSum _ _ (.inl none)).length ≤ 16
    enc_len

private theorem comAnd_routed_outerNet_step (cap : ℕ → ℕ) (BState κ : ℕ)
    (C : Finset (Fin 2)) (nq : ComAndNetQ)
    {s s' : (corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).State}
    {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hs : ComAndWordInv cap BState κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
        (.inr (.inr (.inl nq)))).run s)).support) :
    ComAndWordInv cap BState κ s' ∧
      (WordPort.sum hcomAndPartyPort comAndFullNetPort |>.reply r).length ≤
        2 * BState + 2 * κ + 24 := by
  rcases s with ⟨sC, sF⟩
  rcases s' with ⟨s'1, s'2⟩
  obtain ⟨out, rfl, hw1⟩ := comAnd_routed_inr_inr_unwrap hq
  erw [hybridWrap_handle_inr_inl, Machine.runFrom_map, Machine.closeEval_map,
    _root_.PMF.mem_support_map_iff] at hw1
  obtain ⟨⟨res, sMid⟩, hres, hpair⟩ := hw1
  obtain ⟨hp1, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
  have hnet := comAnd_netHandle_step cap BState κ C nq sC hs.1 sF hs.2 (res, sMid) hres
  refine ⟨⟨hnet.1.1, hnet.2⟩, ?_⟩
  change (encSum _ (encSum encComAndNetR _) (.inr (.inl res.1))).length ≤ 2 * BState + 2 * κ + 24
  rw [encSum_inr, encSum_inl, List.length_cons, List.length_cons]
  have hrep : (encComAndNetR res.1).length ≤ 2 * BState + 2 * κ + 16 := hnet.1.2
  omega

private theorem comAnd_routed_subNet_step (cap : ℕ → ℕ) (BState Bq κ : ℕ)
    (C : Finset (Fin 2)) (subQ : RoutedNetQ 2 HComInput HCom2Backdoor)
    (hqLen : (hCom2IdealNetPort.query subQ).length ≤ Bq)
    {s s' : (corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).State}
    {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hs : ComAndWordInv cap BState κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
        (.inr (.inr (.inr subQ)))).run s)).support) :
    ComAndWordInv cap BState κ s' ∧
      (WordPort.sum hcomAndPartyPort comAndFullNetPort |>.reply r).length ≤ 2 * Bq + 20 := by
  change ComAndHybridWordState × HCom2WordState at s s'
  rcases s with ⟨sC, sF⟩
  rcases s' with ⟨s'1, s'2⟩
  obtain ⟨out, rfl, hw'⟩ := comAnd_routed_inr_inr_unwrap hq
  erw [hybridWrap_handle_inr_inr, Machine.runFrom_map, Machine.closeEval_map,
    _root_.PMF.mem_support_map_iff] at hw'
  obtain ⟨⟨rSub, sF''⟩, hrSub, heq''⟩ := hw'
  obtain ⟨h1', h2'⟩ := Prod.mk.inj heq''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
  erw [Machine.runFrom_query] at hrSub
  have hstep := fHCom2Word_routed_step hs.2 hrSub
  refine ⟨⟨hs.1, h2' ▸ (hstep.1 : HCom2SentinelInv _ (id sF''))⟩, ?_⟩
  change (encSum _ (encSum encComAndNetR hCom2IdealNetPort.reply) (.inr (.inr rSub))).length ≤
    2 * Bq + 20
  rw [encSum_inr, encSum_inr, List.length_cons, List.length_cons]
  have hrep := hstep.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hqLen) 12)
  omega

private theorem comAndWordProtocol_routed_step (cap : ℕ → ℕ) (BState Bq κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (hqLen : ((WordInterface.protocol hcomAndPartyPort
      (WordPort.sum hcomAndPartyPort comAndFullNetPort)).request q).length ≤ Bq)
    (hprove : ∀ i idA idB idD, q = .inl (i, .proveAnd idA idB idD) →
      (encNat idA).length + (encNat idB).length ≤ BState)
    {s s' : (corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).State}
    {r : protocolSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) q}
    (hs : ComAndWordInv cap BState κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle q).run s)).support) :
    ComAndWordInv cap BState κ s' ∧
      ((WordInterface.protocol hcomAndPartyPort
        (WordPort.sum hcomAndPartyPort comAndFullNetPort)).reply q r).length ≤
        2 * BState + 2 * Bq + 2 * κ + 24 := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | subQ
  · have h := comAnd_routed_honestParty_step cap BState Bq κ C i x hqLen
      (fun idA idB idD hx => hprove i idA idB idD (hx ▸ rfl)) hs hq
    exact ⟨h.1, h.2.trans (by omega)⟩
  · have h := comAnd_routed_corruptParty_step cap BState κ C i x hs hq
    exact ⟨h.1, h.2.trans (by omega)⟩
  · have h := comAnd_routed_outerNet_step cap BState κ C nq hs hq
    exact ⟨h.1, h.2.trans (by omega)⟩
  · have hlen : (hCom2IdealNetPort.query subQ).length ≤ Bq := by
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.sum, comAndFullNetPort, Sum.elim_inr, encSum_inr, List.length_cons] at hqLen
      change ((encSum hcomPartyPort.query hcom2BackPort.query) subQ).length ≤ Bq
      omega
    have h := comAnd_routed_subNet_step cap BState Bq κ C subQ hlen hs hq
    exact ⟨h.1, h.2.trans (by omega)⟩

/-! ### Part B: `hComMulWordProtocolOfHCom2OT` state invariant and reply bounds -/

private abbrev MulHetRouter (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  hetSessionRouter C
    (twoSlotProto (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
      (comAndWordProtocol (mulExtCap cap))
      (dynStringOTWordProtocol MulOTSID mulOTLen) · κ C)

private def ChalLenInv (κ : ℕ) (s : HComMulHybridWordState) : Prop :=
  (∀ p ∈ s.p0.chal2, p.2.length = mulCheckReps κ) ∧
    (∀ p ∈ s.p1.chal1, p.2.length = mulCheckReps κ)

private def OTProtoInv (cap : ℕ → ℕ) (BState κ : ℕ) {C : Finset (Fin 2)}
    (s : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State) : Prop :=
  ComAndWordInv cap BState κ (s.2 0) ∧ ChalLenInv κ s.1

private structure SafeMulProg (cap : ℕ → ℕ) (BState κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (P : α → Prop) (prog : ProbOracleComp MulPartySpec α) : Prop where
  run : ∀ st : (MulHetRouter cap κ C).State, ComAndWordInv cap BState κ (st 0) →
    ∀ x ∈ (Machine.closeEval
      ((MulHetRouter cap κ C).runFrom (liftHetMultiParty prog) st)).support,
      P x.1 ∧ ComAndWordInv cap BState κ (x.2 0)

private theorem liftHetMultiParty_pure {NQ NR : Fin 2 → Type} {α : Type} (a : α) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
      (Pure.pure a : ProbOracleComp MulPartySpec α) = _root_.Pure.pure a :=
  OracleComp.interpret_pure _ a

private theorem liftHetMultiParty_qHComAnd {NQ NR : Fin 2 → Type} (i : Fin 2) (x : HComAndInput) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (qHComAnd i x) =
      ProbOracleComp.query (spec := hetSessionSpec 2 HComMulSubIn HComMulSubOut NQ NR)
        ⟨(0 : Fin 2), Sum.inl (i, x)⟩ := by
  dsimp only [qHComAnd]
  have h := liftHetMultiParty_query_inr (m := 2) (n := 2)
    (SubIn := HComMulSubIn) (SubOut := HComMulSubOut) (NQ := NQ) (NR := NR)
    (⟨0, i, x⟩ : HetSubSessionCall 2 2 HComMulSubIn)
  dsimp only [HComMulSubIn, HComMulSubOut] at h
  exact h

private theorem liftHetMultiParty_qOT {NQ NR : Fin 2 → Type}
    (i : Fin 2) (sid : MulOTSID) (x : OTInput (List Bool)) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (qOT i sid x) =
      ProbOracleComp.query (spec := hetSessionSpec 2 HComMulSubIn HComMulSubOut NQ NR)
        ⟨(1 : Fin 2), Sum.inl (i, ⟨sid, x⟩)⟩ := by
  dsimp only [qOT]
  have h := liftHetMultiParty_query_inr (m := 2) (n := 2)
    (SubIn := HComMulSubIn) (SubOut := HComMulSubOut) (NQ := NQ) (NR := NR)
    (⟨1, i, ⟨sid, x⟩⟩ : HetSubSessionCall 2 2 HComMulSubIn)
  dsimp only [HComMulSubIn, HComMulSubOut] at h
  exact h

private theorem SafeMulProg.pure {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} (a : α) (ha : P a) : SafeMulProg cap BState κ C P (Pure.pure a) := ⟨by
  intro st hst x hx
  rw [liftHetMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    _root_.PMF.mem_support_pure_iff] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  exact ⟨ha, hst⟩⟩

private theorem SafeMulProg.bind {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    {α β : Type} {P : α → Prop} {Q : β → Prop}
    {p : ProbOracleComp MulPartySpec α}
    {k : α → ProbOracleComp MulPartySpec β}
    (hp : SafeMulProg cap BState κ C P p) (hk : ∀ a, P a → SafeMulProg cap BState κ C Q (k a)) :
    SafeMulProg cap BState κ C Q (p >>= k) := ⟨by
  intro st hst x hx
  rw [liftHetMultiParty_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    _root_.PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx'⟩ := hx
  have hy' := hp.run st hst y hy
  exact (hk y.1 hy'.1).run y.2 hy'.2 x hx'⟩

private theorem SafeMulProg.ite {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} {PropCond : Prop} [Decidable PropCond]
    {t e : ProbOracleComp MulPartySpec α}
    (ht : SafeMulProg cap BState κ C P t)
    (he : SafeMulProg cap BState κ C P e) :
    SafeMulProg cap BState κ C P (if PropCond then t else e) := ⟨by
  by_cases h : PropCond <;> simp only [h, ↓reduceIte]
  · exact ht.run
  · exact he.run⟩

private theorem SafeMulProg.mono {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P Q : α → Prop} (h : ∀ a, P a → Q a)
    {prog : ProbOracleComp MulPartySpec α}
    (hp : SafeMulProg cap BState κ C P prog) :
    SafeMulProg cap BState κ C Q prog :=
  ⟨fun st hst x hx => ⟨h x.1 (hp.run st hst x hx).1, (hp.run st hst x hx).2⟩⟩

private theorem SafeMulProg.sample {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {P : α → Prop} (comp : ProbComp α) (h : ∀ a ∈ comp.eval.support, P a) :
    SafeMulProg cap BState κ C P (ProbOracleComp.sample comp) := ⟨by
  intro st hst x hx
  rw [liftHetMultiParty_sample, Machine.runFrom_sample, Machine.closeEval_map,
    Machine.closeEval_sample, _root_.PMF.mem_support_map_iff] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨h a ha, hst⟩⟩

private theorem mem_support_closeEval_map {α β : Type}
    (f : α → β) (p : ProbOracleComp OracleSpec.empty α) {y : β}
    (hy : y ∈ (Machine.closeEval (f <$> p)).support) :
    ∃ x ∈ (Machine.closeEval p).support, f x = y :=
  (_root_.PMF.mem_support_map_iff _ _ _).mp (Machine.closeEval_map f p ▸ hy)

private theorem safeMulProg_qHComAnd {cap : ℕ → ℕ} {BState Bq κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComAndInput)
    (hq : (hcomAndPartyPort.query (i, x)).length ≤ Bq)
    (hp : ∀ idA idB idD, x = .proveAnd idA idB idD →
      (encNat idA).length + (encNat idB).length ≤ BState) :
    SafeMulProg cap BState κ C
      (fun out => (hcomAndPartyPort.reply out).length ≤ 2 * BState + 2 * Bq + 2 * κ + 24)
      (qHComAnd i x) := ⟨by
  intro st hst y hy
  have hrun : (MulHetRouter cap κ C).runFrom (liftHetMultiParty (qHComAnd i x)) st =
      (fun p => (p.1, Function.update st 0 p.2)) <$>
        ((corruptRouter C (comAndWordProtocol (mulExtCap cap) κ C)).handle
          (.inl (i, x))).run (st 0) := by
    rw [liftHetMultiParty_qHComAnd]
    refine (Machine.runFrom_query (MulHetRouter cap κ C) _ st).trans ?_
    exact SSP.parFinDep_handle (fun j => corruptRouter C (twoSlotProto (SubIn := HComMulSubIn)
      (SubOut := HComMulSubOut) (comAndWordProtocol (mulExtCap cap))
      (dynStringOTWordProtocol MulOTSID mulOTLen) j κ C)) (0 : Fin 2) (.inl (i, x)) st
  rw [hrun] at hy
  obtain ⟨⟨r, s0'⟩, hr, heq⟩ := mem_support_closeEval_map _ _ hy
  subst heq
  have hstep := comAndWordProtocol_routed_step cap BState Bq κ C (.inl (i, x)) hq
    (fun j idA idB idD hj => hp idA idB idD (Prod.ext_iff.mp (Sum.inl.inj hj)).2) hst hr
  refine ⟨hstep.2, ?_⟩
  exact Eq.mpr (congrArg (ComAndWordInv cap BState κ)
    (Function.update_self (0 : Fin 2) s0' st)) hstep.1⟩

private theorem safeMulProg_qHComAnd_safe {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComAndInput)
    (hp : ∀ idA idB idD, x = .proveAnd idA idB idD →
      (encNat idA).length + (encNat idB).length ≤ BState) :
    SafeMulProg cap BState κ C (fun _ => True) (qHComAnd i x) :=
  (safeMulProg_qHComAnd i x le_rfl hp).mono fun _ _ => trivial

private theorem safeMulProg_qHComAnd_any {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComAndInput)
    (hp : ∀ idA idB idD, x = .proveAnd idA idB idD → False := by rintro _ _ _ ⟨⟩) :
    SafeMulProg cap BState κ C (fun _ => True) (qHComAnd i x) :=
  safeMulProg_qHComAnd_safe i x fun idA idB idD h => absurd h (hp idA idB idD)

private theorem safeMulProg_qOT {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (sid : MulOTSID) (x : OTInput (List Bool)) :
    SafeMulProg cap BState κ C (fun _ => True) (qOT i sid x) := ⟨by
  intro st hst y hy
  have hrun : (MulHetRouter cap κ C).runFrom (liftHetMultiParty (qOT i sid x)) st =
      (fun p => (p.1, Function.update st 1 p.2)) <$>
        ((corruptRouter C (dynStringOTWordProtocol MulOTSID mulOTLen κ C)).handle
          (.inl (i, ⟨sid, x⟩))).run (st 1) := by
    rw [liftHetMultiParty_qOT]
    refine (Machine.runFrom_query (MulHetRouter cap κ C) _ st).trans ?_
    exact SSP.parFinDep_handle (fun j => corruptRouter C (twoSlotProto (SubIn := HComMulSubIn)
      (SubOut := HComMulSubOut) (comAndWordProtocol (mulExtCap cap))
      (dynStringOTWordProtocol MulOTSID mulOTLen) j κ C)) (1 : Fin 2) (.inl (i, ⟨sid, x⟩)) st
  rw [hrun] at hy
  obtain ⟨⟨r, s1'⟩, _, heq⟩ := mem_support_closeEval_map _ _ hy
  subst heq
  refine ⟨trivial, ?_⟩
  exact Eq.mpr (congrArg (ComAndWordInv cap BState κ)
    (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) s1' st)) hst⟩

private theorem safeMulProg_commitListLoop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True) (commitListLoop party slotFn bs k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun _ _ => (safeMulProg_qHComAnd_safe party _ ?_).bind fun _ _ =>
      .pure _ trivial
    rintro _ _ _ ⟨⟩

private theorem safeMulProg_pollCommitsLoop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (party : Fin 2) (slotFn : ℕ → ℕ) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True) (pollCommitsLoop party slotFn k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun ok _ => ?_
    cases ok
    · simp only [Bool.not_false, ↓reduceIte]; exact .pure _ trivial
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine (safeMulProg_qHComAnd_safe party _ ?_).bind fun _ _ => .pure _ trivial
      rintro _ _ _ ⟨⟩

private theorem safeMulProg_openCheckPairLoop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (fY fA : ℕ → Bool → List ℕ) (es : List Bool) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True) (openCheckPairLoop fY fA es k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun _ _ => (safeMulProg_qHComAnd_safe 0 _ ?_).bind fun _ _ =>
      (safeMulProg_qHComAnd_safe 0 _ ?_).bind fun _ _ => .pure _ trivial
    all_goals rintro _ _ _ ⟨⟩

private theorem safeMulProg_checkRecvLoop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (fY fA : ℕ → Bool → List ℕ) (v0 : ℕ) (es vs : List Bool) (ch : Bool) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True) (checkRecvLoop fY fA v0 es vs ch k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun res _ => ?_
    cases res <;> try exact .pure _ trivial
    refine (safeMulProg_qHComAnd_safe 1 _ ?_).bind fun o0 _ =>
      (safeMulProg_qHComAnd_safe 1 _ ?_).bind fun o1 _ => ?_
    · rintro _ _ _ ⟨⟩
    · rintro _ _ _ ⟨⟩
    · rcases o0 with _ | (_ | ⟨_ | ⟨_, _ | _⟩, _ | _⟩ | _ | _) <;> dsimp only
      all_goals try exact .pure _ trivial
      all_goals rcases o1 with _ | (_ | ⟨_ | ⟨_, _ | _⟩, _ | _⟩ | _ | _) <;> dsimp only
      all_goals first
        | exact .pure _ trivial
        | exact .ite (.pure _ trivial) (.pure _ trivial)

private theorem safeMulProg_openB2Loop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (c κ' mId j : ℕ) (es ys : List Bool) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True) (openB2Loop c κ' mId j es ys k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun _ _ => (safeMulProg_qHComAnd_safe 1 _ ?_).bind fun _ _ => .pure _ trivial
    rintro _ _ _ ⟨⟩

private theorem safeMulProg_verifyB2Loop {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (c κ' mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool) (k : ℕ) :
    SafeMulProg cap BState κ C (fun _ => True)
      (verifyB2Loop c κ' mId j R rMasks uMasks es k) := by
  induction k with
  | zero => exact .pure _ trivial
  | succ k ih =>
    refine ih.bind fun res _ => ?_
    cases res <;> try exact .pure _ trivial
    refine (safeMulProg_qHComAnd_safe 0 _ ?_).bind fun o0 _ => ?_
    · rintro _ _ _ ⟨⟩
    · rcases o0 with _ | (_ | ⟨_, _⟩ | _ | _) <;> dsimp only
      · exact .pure _ trivial
      · exact .pure _ trivial
      · exact .ite (.pure _ trivial) (.pure _ trivial)
      · exact .pure _ trivial
      · exact .pure _ trivial

private def MulNetOutOk (κ : ℕ) (x : MulNetR × HComMulHybridWordState) : Prop :=
  ChalLenInv κ x.2 ∧ (HComMulSimWord.encMulNetR x.1).length ≤ κ + 12

private theorem mulNetOut_ack {κ : ℕ} {s : HComMulHybridWordState} (h : ChalLenInv κ s) :
    MulNetOutOk κ (.ack, s) :=
  ⟨h, (by decide : (HComMulSimWord.encMulNetR .ack).length ≤ 12).trans (Nat.le_add_left _ _)⟩

private theorem mulNetOut_none {κ : ℕ} {s : HComMulHybridWordState} (h : ChalLenInv κ s) :
    MulNetOutOk κ (.challenge none, s) :=
  ⟨h, (by decide : (HComMulSimWord.encMulNetR (.challenge none)).length ≤ 12).trans
    (Nat.le_add_left _ _)⟩

private theorem length_encMulNetR_challenge_some {κ : ℕ} {es : List Bool}
    (hes : es.length = mulCheckReps κ) :
    (HComMulSimWord.encMulNetR (.challenge (some es))).length ≤ κ + 12 := by
  change (encSum (encOption encBits) encUnit (.inl (some es))).length ≤ κ + 12
  have hreps : mulCheckReps κ = κ + 1 := rfl
  enc_len

private theorem length_uniformBits_mem {n : ℕ} {es : List Bool}
    (hes : es ∈ (BitString.uniformBits n).eval.support) : es.length = n := by
  rw [BitString.uniformBits, ProbComp.eval_map, _root_.PMF.mem_support_map_iff] at hes
  obtain ⟨k, _, rfl⟩ := hes
  exact BitString.length_lowBits n k.val

private theorem safeMulProg_mulNetP0_sendChal2 {cap : ℕ → ℕ} {capMax BState κ mId j : ℕ}
    {C : Finset (Fin 2)} {s : HComMulHybridWordState} (hChal : ChalLenInv κ s) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (hComMulNetP0Word capMax κ C (.sendChal2 mId j) s) := by
  dsimp only [hComMulNetP0Word, mulNetSendChal2Word]
  refine .ite (SafeMulProg.pure _ (mulNetOut_none hChal)) ?_
  refine .ite ?_ (SafeMulProg.pure _ (mulNetOut_none hChal))
  cases hlu : s.p0.chal2.lookup (mId, j) with
  | some es => exact .pure _ ⟨hChal, length_encMulNetR_challenge_some
      (hChal.1 ((mId, j), es) (List.mem_of_lookup_eq_some hlu))⟩
  | none =>
    exact .ite ((safeMulProg_qHComAnd_any 0 _).bind fun _ _ =>
      (safeMulProg_pollCommitsLoop 0 _ _).bind fun _ _ => .ite
        ((SafeMulProg.sample _ fun _ hes => length_uniformBits_mem hes).bind fun es hes =>
          (safeMulProg_openCheckPairLoop _ _ es _).bind fun _ _ => .pure _
            ⟨⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hes) (hChal.1 p),
              hChal.2⟩, length_encMulNetR_challenge_some hes⟩)
        (.pure _ (mulNetOut_none hChal))) (.pure _ (mulNetOut_none hChal))

private theorem safeMulProg_q1Ack {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (q₁ : HComAndInput) {s' : HComMulHybridWordState} (hChal' : ChalLenInv κ s')
    (hp₁ : ∀ idA idB idD, q₁ = .proveAnd idA idB idD → False := by rintro _ _ _ ⟨⟩) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (qHComAnd i q₁ >>= fun _ => pure (.ack, s')) :=
  (safeMulProg_qHComAnd_any i q₁ hp₁).bind fun _ _ => .pure _ (mulNetOut_ack hChal')

private theorem safeMulProg_q2Ack {cap : ℕ → ℕ} {BState κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (q₁ q₂ : HComAndInput) {s' : HComMulHybridWordState} (hChal' : ChalLenInv κ s')
    (hp₁ : ∀ idA idB idD, q₁ = .proveAnd idA idB idD → False := by rintro _ _ _ ⟨⟩)
    (hp₂ : ∀ idA idB idD, q₂ = .proveAnd idA idB idD → False := by rintro _ _ _ ⟨⟩) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (qHComAnd i q₁ >>= fun _ => qHComAnd i q₂ >>= fun _ => pure (.ack, s')) :=
  (safeMulProg_qHComAnd_any i q₁ hp₁).bind fun _ _ => safeMulProg_q1Ack i q₂ hChal' hp₂

private theorem safeMulProg_mulNetP0Word {cap : ℕ → ℕ} {capMax BState κ : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) (s : HComMulHybridWordState) (hChal : ChalLenInv κ s) :
    SafeMulProg cap BState κ C (MulNetOutOk κ) (hComMulNetP0Word capMax κ C q s) := by
  let hAck := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.ack : MulNetR), s) (mulNetOut_ack hChal)
  let hNone := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.challenge none : MulNetR), s) (mulNetOut_none hChal)
  by_cases h0 : (0 : Fin 2) ∈ C
  · dsimp only [hComMulNetP0Word]; simp only [h0, ↓reduceIte]
    cases q <;> first | exact hNone | exact hAck
  dsimp only [hComMulNetP0Word]; simp only [h0, ↓reduceIte]
  cases q with
  | initR mId =>
    exact .ite ((SafeMulProg.sample _ fun _ _ => trivial).bind fun _ _ =>
      (safeMulProg_qHComAnd_any 0 _).bind fun _ _ => .pure _ (mulNetOut_ack hChal)) hAck
  | startOT0 mId j =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p0.req mId <;> cases s.p0.rBit.lookup mId <;>
      dsimp only <;> try exact hAck
    exact (SafeMulProg.sample _ fun _ _ => trivial).bind fun _ _ =>
      (SafeMulProg.sample _ fun _ _ => trivial).bind fun _ _ =>
      (safeMulProg_commitListLoop 0 _ _ _).bind fun _ _ =>
      (safeMulProg_commitListLoop 0 _ _ _).bind fun _ _ =>
      (safeMulProg_qOT 0 _ _).bind fun _ _ => .pure _ (mulNetOut_ack hChal)
  | respondChal1 mId j es =>
    exact .ite ((safeMulProg_openCheckPairLoop _ _ es _).bind fun _ _ =>
      .pure _ (mulNetOut_ack hChal)) hAck
  | sendChal2 mId j =>
    have hsc := safeMulProg_mulNetP0_sendChal2 (cap := cap) (capMax := capMax)
      (BState := BState) (mId := mId) (j := j) (C := C) hChal
    dsimp only [hComMulNetP0Word, mulNetSendChal2Word] at hsc
    simp only [h0, ↓reduceIte] at hsc
    exact hsc
  | verifyChal2 mId j =>
    refine .ite ?_ hAck
    cases s.p0.rBit.lookup mId <;> rcases s.p0.otData.lookup (mId, j) with _ | ⟨_, _⟩ <;>
      cases s.p0.chal2.lookup (mId, j) <;> dsimp only <;> try exact hAck
    exact (safeMulProg_verifyB2Loop _ _ _ _ _ _ _ _ _).bind fun res _ => by
      cases res <;> exact .pure _ (mulNetOut_ack hChal)
  | openD mId =>
    refine .ite ?_ hAck
    rcases lookupMulReq capMax s.p0.req mId with _ | sp <;> cases s.p0.rBit.lookup mId <;>
      dsimp only <;> try exact hAck
    cases s.p0.bits.lookup sp.idA <;> dsimp only <;>
      first | exact safeMulProg_q1Ack 0 _ (by exact hChal) | exact hAck
  | commitU mId =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p0.req mId <;> cases s.p0.rBit.lookup mId <;>
      cases s.p0.beaverD.lookup mId <;> dsimp only <;> try exact hAck
    refine .ite ((safeMulProg_qHComAnd_any 0 _).bind fun oe _ => ?_) hAck
    rcases oe with _ | (_ | _ | _ | _) <;> dsimp only <;>
      first | exact safeMulProg_q2Ack 0 _ _ (by exact hChal) | exact .pure _ (mulNetOut_ack hChal)
  | finish0 mId =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
      cases s.p0.beaverU.lookup mId <;> dsimp only <;> try exact hAck
    refine (safeMulProg_qHComAnd_any 0 _).bind fun ov _ => ?_
    rcases ov with _ | (_ | ⟨_, _ | _⟩ | _ | _) <;> exact .pure _ (mulNetOut_ack hChal)
  | abortParty mId _ => exact .ite (.ite (.pure _ (mulNetOut_ack hChal)) hAck) hAck
  | _ => exact hAck

private theorem safeMulProg_mulNetP1_sendChal1 {cap : ℕ → ℕ} {capMax BState κ mId j : ℕ}
    {C : Finset (Fin 2)} {s : HComMulHybridWordState} (hChal : ChalLenInv κ s)
    (h1 : (1 : Fin 2) ∉ C) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (hComMulNetP1Word capMax κ C (.sendChal1 mId j) s) := by
  let hNone := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.challenge none : MulNetR), s) (mulNetOut_none hChal)
  dsimp only [hComMulNetP1Word]; simp only [h1, ↓reduceIte]
  refine .ite ?_ hNone
  cases hlu : s.p1.chal1.lookup (mId, j) with
  | some es => exact .pure _ ⟨hChal, length_encMulNetR_challenge_some
      (hChal.2 ((mId, j), es) (List.mem_of_lookup_eq_some hlu))⟩
  | none =>
    exact .ite ((SafeMulProg.sample _ fun _ hes => length_uniformBits_mem hes).bind fun es hes =>
      .pure _ ⟨⟨hChal.1, fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hes)
        (hChal.2 p)⟩, length_encMulNetR_challenge_some hes⟩) hNone

private theorem safeMulProg_mulNetP1_finish1 {cap : ℕ → ℕ} {capMax BState κ mId : ℕ}
    {C : Finset (Fin 2)} {s : HComMulHybridWordState} (hChal : ChalLenInv κ s)
    (h1 : (1 : Fin 2) ∉ C) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (hComMulNetP1Word capMax κ C (.finish1 mId) s) := by
  let hAck := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.ack : MulNetR), s) (mulNetOut_ack hChal)
  dsimp only [hComMulNetP1Word]; simp only [h1, ↓reduceIte]
  refine .ite ?_ hAck
  cases lookupMulReq capMax s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
    cases s.p1.beaverV.lookup mId <;> dsimp only <;> try exact hAck
  refine (safeMulProg_qHComAnd_any 1 _).bind fun od _ =>
    (safeMulProg_qHComAnd_any 1 _).bind fun ou _ => ?_
  rcases od with _ | (_ | _ | _ | _) <;> rcases ou with _ | (_ | _ | _ | _) <;>
    (dsimp only; first
    | exact .ite (.pure _ (mulNetOut_ack hChal)) (.pure _ (mulNetOut_ack hChal))
    | exact .pure _ (mulNetOut_ack hChal))

private theorem safeMulProg_mulNetP1_respondChal2 {cap : ℕ → ℕ}
    {capMax BState κ mId j : ℕ} {es : List Bool} {C : Finset (Fin 2)}
    {s : HComMulHybridWordState} (hChal : ChalLenInv κ s) (h1 : (1 : Fin 2) ∉ C) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (hComMulNetP1Word capMax κ C (.respondChal2 mId j es) s) := by
  let hAck := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.ack : MulNetR), s) (mulNetOut_ack hChal)
  dsimp only [hComMulNetP1Word]; simp only [h1, ↓reduceIte]
  refine .ite ?_ hAck
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    dsimp only <;> try exact hAck
  refine (safeMulProg_checkRecvLoop _ _ _ _ _ _ _).bind fun res _ => ?_
  rcases res with _ | ys | _ <;> dsimp only
  · exact hAck
  · exact (safeMulProg_openB2Loop _ _ _ _ _ _ _).bind fun _ _ => .pure _ (mulNetOut_ack hChal)
  · exact .pure _ (mulNetOut_ack hChal)

private theorem safeMulProg_mulNetP1Word {cap : ℕ → ℕ} {capMax BState κ : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) (s : HComMulHybridWordState) (hChal : ChalLenInv κ s) :
    SafeMulProg cap BState κ C (MulNetOutOk κ) (hComMulNetP1Word capMax κ C q s) := by
  let hAck := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.ack : MulNetR), s) (mulNetOut_ack hChal)
  let hNone := SafeMulProg.pure (cap := cap) (BState := BState) (κ := κ) (C := C)
    ((.challenge none : MulNetR), s) (mulNetOut_none hChal)
  by_cases h1 : (1 : Fin 2) ∈ C
  · dsimp only [hComMulNetP1Word]
    simp only [h1, ↓reduceIte]
    cases q <;> first | exact hNone | exact hAck
  dsimp only [hComMulNetP1Word]
  simp only [h1, ↓reduceIte]
  cases q with
  | sendChal1 mId j =>
    simpa only [hComMulNetP1Word, h1, ↓reduceIte] using
      safeMulProg_mulNetP1_sendChal1 (cap := cap) (capMax := capMax) hChal h1
  | respondChal2 mId j es =>
    simpa only [hComMulNetP1Word, h1, ↓reduceIte] using
      safeMulProg_mulNetP1_respondChal2 (cap := cap) (capMax := capMax) hChal h1
  | finish1 mId =>
    simpa only [hComMulNetP1Word, h1, ↓reduceIte] using
      safeMulProg_mulNetP1_finish1 (cap := cap) (capMax := capMax) hChal h1
  | startOT1 mId j =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p1.req mId <;> dsimp only <;> try exact hAck
    exact (SafeMulProg.sample _ fun _ _ => trivial).bind fun _ _ =>
      (safeMulProg_qOT 1 _ _).bind fun _ _ => .pure _ (mulNetOut_ack hChal)
  | commitOT1 mId j =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p1.req mId <;> cases s.p1.choice.lookup (mId, j) <;>
      dsimp only <;> try exact hAck
    refine (safeMulProg_qOT 1 _ _).bind fun out _ => ?_
    rcases out with _ | (_ | _) <;> dsimp only <;> try exact .pure _ (mulNetOut_ack hChal)
    exact .ite ((safeMulProg_qHComAnd_any 1 _).bind fun _ _ =>
      (safeMulProg_commitListLoop 1 _ _ _).bind fun _ _ => .pure _ (mulNetOut_ack hChal)) hAck
  | check0Com mId j =>
    exact .ite ((safeMulProg_qHComAnd_any 1 _).bind fun _ _ =>
      (safeMulProg_pollCommitsLoop 1 _ _).bind fun _ _ =>
      (safeMulProg_pollCommitsLoop 1 _ _).bind fun _ _ =>
      .ite (.pure _ (mulNetOut_ack hChal)) hAck) hAck
  | verifyChal1 mId j =>
    refine .ite ?_ hAck
    cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
      cases s.p1.chal1.lookup (mId, j) <;> dsimp only <;> try exact hAck
    exact (safeMulProg_checkRecvLoop _ _ _ _ _ _ _).bind fun res _ => by
      cases res <;> exact .pure _ (mulNetOut_ack hChal)
  | openE mId =>
    refine .ite ?_ hAck
    rcases lookupMulReq capMax s.p1.req mId with _ | sp <;> dsimp only <;> try exact hAck
    cases s.p1.bits.lookup sp.idB <;> dsimp only <;>
      first | exact safeMulProg_q1Ack 1 _ (by exact hChal) | exact hAck
  | commitV mId =>
    refine .ite ?_ hAck
    cases lookupMulReq capMax s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
      dsimp only <;> try exact hAck
    refine .ite ((safeMulProg_qHComAnd_any 1 _).bind fun od _ => ?_) hAck
    rcases od with _ | (_ | _ | _ | _) <;> dsimp only <;>
      first | exact safeMulProg_q2Ack 1 _ _ (by exact hChal) | exact .pure _ (mulNetOut_ack hChal)
  | abortParty mId _ => exact .ite (.ite (.pure _ (mulNetOut_ack hChal)) hAck) hAck
  | _ => exact hAck

private theorem safeMulProg_hComMulNetHandleWord {cap : ℕ → ℕ} {capMax BState κ : ℕ}
    {C : Finset (Fin 2)} (q : MulNetQ) (s : HComMulHybridWordState) (hChal : ChalLenInv κ s) :
    SafeMulProg cap BState κ C (MulNetOutOk κ)
      (hComMulNetHandleWord capMax κ C q s) := by
  dsimp only [hComMulNetHandleWord]
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ =>
    exact safeMulProg_mulNetP0Word _ s hChal
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
    exact safeMulProg_mulNetP1Word _ s hChal
  | abortParty mId p =>
    fin_cases p
    · exact safeMulProg_mulNetP0Word _ s hChal
    · exact safeMulProg_mulNetP1Word _ s hChal

private theorem length_hcomMulParty_toMul_le (out : Option HComAndOutput) :
    (hcomMulPartyPort.reply (out.map HComAndOutput.toMul)).length ≤
      (hcomAndPartyPort.reply out).length + 8 := by
  rcases out with _ | (id | ⟨ids, b⟩ | ⟨j, idA, idB, idD⟩ | _) <;>
    change (encSilentOption encHComMulOutput _).length ≤
      (encSilentOption encHComAndOutput _).length + 8
  · exact Nat.zero_le _
  all_goals simp only [Option.map_some, HComAndOutput.toMul]
  all_goals enc_len [encHComMulOutput_apply, encHComMulOutput_toSum, encHComMulOutputPayload,
    encHComAndOutput_apply, encHComAndOutput_toSum, encHComAndOutputPayload]

private theorem safeMulProg_qHComAnd_toMul {cap : ℕ → ℕ} {B κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (sub : HComAndInput) (s : HComMulHybridWordState) (hChal : ChalLenInv κ s)
    (hq' : (hcomAndPartyPort.query (i, sub)).length ≤ B + 8)
    (hn : ∀ idA idB idD, sub = .proveAnd idA idB idD →
      (encNat idA).length + (encNat idB).length ≤ B) :
    SafeMulProg cap B κ C
      (fun res => ChalLenInv κ res.2 ∧
        (hcomMulPartyPort.reply res.1).length ≤ 4 * B + 2 * κ + 48)
      (qHComAnd i sub >>= fun out => pure (out.map HComAndOutput.toMul, s)) :=
  (safeMulProg_qHComAnd i sub hq' hn).bind fun out _ =>
    .pure _ ⟨hChal, (length_hcomMulParty_toMul_le out).trans (by omega)⟩

private theorem safeMulProg_hComMulPartyHandleWord {cap : ℕ → ℕ} {capMax B κ : ℕ}
    {C : Finset (Fin 2)} (i : Fin 2) (x : HComMulInput)
    (hq : (hcomMulPartyPort.query (i, x)).length ≤ B)
    (s : HComMulHybridWordState) (hChal : ChalLenInv κ s) :
    SafeMulProg cap B κ C
      (fun res => ChalLenInv κ res.2 ∧
        (hcomMulPartyPort.reply res.1).length ≤ 4 * B + 2 * κ + 48)
      (hComMulPartyHandleWord capMax C i x s) := by
  have hNone : (hcomMulPartyPort.reply none).length ≤ 4 * B + 2 * κ + 48 :=
    (by decide : (hcomMulPartyPort.reply none).length ≤ 48).trans (by omega)
  have hAbort : (hcomMulPartyPort.reply (some .aborted)).length ≤ 4 * B + 2 * κ + 48 :=
    (by decide : (hcomMulPartyPort.reply (some .aborted)).length ≤ 48).trans (by omega)
  by_cases hi : i ∈ C
  · simp only [hComMulPartyHandleWord, hi, ↓reduceIte]; exact .pure _ ⟨hChal, hNone⟩
  dsimp only [hComMulPartyHandleWord]; simp only [hi, ↓reduceIte]
  cases x with
  | commit _ _ =>
    refine .ite ((safeMulProg_qHComAnd_safe i _ ?_).bind fun _ _ =>
      .ite (.pure _ ⟨hChal, hNone⟩) (.pure _ ⟨hChal, hNone⟩)) (.pure _ ⟨hChal, hNone⟩)
    rintro _ _ _ ⟨⟩
  | openLin _ =>
    refine .ite ((safeMulProg_qHComAnd_safe i _ ?_).bind fun _ _ => .pure _ ⟨hChal, hNone⟩)
      (.pure _ ⟨hChal, hNone⟩)
    rintro _ _ _ ⟨⟩
  | proveAnd idA idB idD =>
    exact .ite ((safeMulProg_qHComAnd_safe i (.proveAnd idA idB idD) fun _ _ _ h => by
      cases h; exact (len_hcomMul_proveAnd_ids i idA idB idD).trans hq).bind fun _ _ =>
      .pure _ ⟨hChal, hNone⟩) (.pure _ ⟨hChal, hNone⟩)
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    refine .ite (safeMulProg_qHComAnd_toMul i _ s hChal ?_ ?_) (.pure _ ⟨hChal, hNone⟩)
    · change (encProd (encFinEnum (Fin 2)) encHComAndInput _).length ≤ B + 8
      change (encProd (encFinEnum (Fin 2)) encHComMulInput _).length ≤ B at hq
      enc_len [encHComAndInput_apply, encHComAndInput_toSum, encHComAndInputPayload,
        encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload] at hq ⊢
    · rintro _ _ _ ⟨⟩
  | reqMul _ _ =>
    exact .ite (.ite (.ite (.pure _ ⟨hChal, hNone⟩) (.pure _ ⟨hChal, hNone⟩))
      (.ite (.pure _ ⟨hChal, hNone⟩) (.pure _ ⟨hChal, hNone⟩))) (.pure _ ⟨hChal, hNone⟩)
  | queryMul mId =>
    refine .ite (.ite ?_ ?_) (.pure _ ⟨hChal, hNone⟩)
    all_goals first
      | (cases s.p0.outShare.lookup mId with
        | some u =>
          refine .pure _ ⟨hChal, ?_⟩
          change (encSilentOption encHComMulOutput (some (.mulShare mId u))).length ≤ _
          change (encProd (encFinEnum (Fin 2)) encHComMulInput (i, .queryMul mId)).length ≤ B
            at hq
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload,
            encHComMulOutput_apply, encHComMulOutput_toSum, encHComMulOutputPayload] at hq ⊢
        | none => exact .pure _ ⟨hChal, by cases s.p0.aborted.contains mId <;> assumption⟩)
      | (cases s.p1.outShare.lookup mId with
        | some v =>
          refine .pure _ ⟨hChal, ?_⟩
          change (encSilentOption encHComMulOutput (some (.mulShare mId v))).length ≤ _
          change (encProd (encFinEnum (Fin 2)) encHComMulInput (i, .queryMul mId)).length ≤ B
            at hq
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload,
            encHComMulOutput_apply, encHComMulOutput_toSum, encHComMulOutputPayload] at hq ⊢
        | none => exact .pure _ ⟨hChal, by cases s.p1.aborted.contains mId <;> assumption⟩)

/-! ### Part C: `cap`-independent `RepliesFitOn` for `hComMulWordProtocolOfHCom2OT` -/

private theorem ot_sub1_reply_bound :
    ∃ c₁ d₁ : ℕ, ∀ {κ : ℕ} {C : Finset (Fin 2)}
      (nq : RoutedNetQ 2 (HComMulSubIn 1) (HComMulOfHCom2OTNQ 1))
      {s s' : (corruptRouter C (dynStringOTWordProtocol MulOTSID mulOTLen κ C)).State}
      {r : RoutedNetR (HComMulSubOut 1) (HComMulOfHCom2OTNR 1)},
      (r, s') ∈ (Machine.closeEval
        (((corruptRouter C (dynStringOTWordProtocol MulOTSID mulOTLen κ C)).handle
          (.inr nq)).run s)).support →
      ((WordPort.sum (dynStringOTPartyPort mulOTSIDDecoder)
        (dynStringOTRealNetPort mulOTSIDDecoder)).reply r).length ≤ c₁ * (4 * κ + 26) ^ d₁ := by
  obtain ⟨bound, hpoly, hle⟩ := (dynStringOTWordProtocol_isReplyBounded mulOTSIDDecoder
    (computable_mulOTLen_unary .id').polynomiallyBounded).routeCorrupt
  obtain ⟨c₁, d₁, hcd⟩ := hpoly.exists_le
  refine ⟨c₁, d₁, fun {κ C} nq {s s' r} hr => ?_⟩
  have h1 := hle ⟨κ, 0, C⟩ (.inr nq) s (r, s')
    (mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hr)
  have hlen : (encPPTParam 2 ⟨κ, 0, C⟩).length + 1 ≤ 4 * κ + 26 := by
    have hcor := length_encFinite_lt C
    have hcard : Nat.card (Finset (Fin 2)) = 4 := by simp
    enc_len [encPPTParam_apply, encPPTParamFields]
  exact h1.trans ((hcd ⟨κ, 0, C⟩).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hlen d₁)))

private theorem hComMul_routed_partyHandle_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (hqLen : (hcomMulPartyPort.query (i, x)).length ≤ B)
    {s s' : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    {r : Option HComMulOutput} (hs : OTProtoInv cap B κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      ((((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
          (hComMulHybridWord cap κ C)).comp (MulHetRouter cap κ C)).handle
        (.inl (i, x))).run s)).support) :
    OTProtoInv cap B κ s' ∧ (hcomMulPartyPort.reply r).length ≤ 4 * B + 2 * κ + 48 := by
  rcases s with ⟨sH, sR⟩
  have hce := Machine.closeEval_comp_handle
    (pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
      (hComMulHybridWord cap κ C)) (MulHetRouter cap κ C) (.inl (i, x)) sH sR
  obtain ⟨⟨w, sR'⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hce ▸ hq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  dsimp only [pkgMultiHybridWrap, hComMulHybridWord, StateT.run] at hw
  have hres := (safeMulProg_hComMulPartyHandleWord i x hqLen sH hs.2).run sR hs.1 (w, sR') hw
  exact ⟨⟨hres.2, hres.1.1⟩, hres.1.2⟩

private theorem corruptRouter_pkgMultiHybridWrap_inr_step (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : HComMulOfHCom2OTCompNetQ)
    (sH : HComMulHybridWordState) (sR : (MulHetRouter cap κ C).State)
    {r : RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR}
    {s' : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle
        (.inr (.inr nq))).run (sH, sR))).support) :
    ∃ (out : HComMulOfHCom2OTCompNetR) (w : HComMulOfHCom2OTCompNetR × HComMulHybridWordState)
      (sR' : (MulHetRouter cap κ C).State),
      r = .inr out ∧ s' = (w.2, sR') ∧ out = w.1 ∧
      (w, sR') ∈ (Machine.closeEval
        (((MulHetRouter cap κ C).runFrom
          (((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
            (hComMulHybridWord cap κ C)).handle (.inr nq)).run sH)) sR)).support := by
  have hce := closeEval_corruptRouter_inr_inr C (hComMulWordProtocolOfHCom2OT cap κ C) nq (sH, sR)
  obtain ⟨⟨out, st⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hce ▸ hq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hce2 := Machine.closeEval_comp_handle
    (pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
      (hComMulHybridWord cap κ C)) (MulHetRouter cap κ C) (.inr nq) sH sR
  change (out, st) ∈ (Machine.closeEval
    ((((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
        (hComMulHybridWord cap κ C)).comp (MulHetRouter cap κ C)).handle
      (.inr nq)).run (sH, sR))).support at hw
  obtain ⟨⟨w, sR'⟩, hw', heq'⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hce2 ▸ hw)
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq'
  exact ⟨out, w, sR', rfl, h2.symm, h1.symm, hw'⟩

private theorem hComMul_routed_subNet_unwrap (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (nq : RoutedNetQ 2 (HComMulSubIn j) (HComMulOfHCom2OTNQ j))
    {sH : (pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj
      (hComMulHybridWord cap κ C)).State} {sR : (MulHetRouter cap κ C).State}
    {s' : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    {r : RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR}
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle
        (.inr (.inr (.sub j nq)))).run (sH, sR))).support) :
    ∃ rJ sJ', (rJ, sJ') ∈ (Machine.closeEval (((corruptRouter C (twoSlotProto
      (SubIn := HComMulSubIn) (SubOut := HComMulSubOut) (comAndWordProtocol (mulExtCap cap))
      (dynStringOTWordProtocol MulOTSID mulOTLen) j κ C)).handle (.inr nq)).run
        (sR j))).support ∧
      r = .inr (.inr ((hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj j rJ)) ∧
      s' = (sH, Function.update sR j sJ') := by
  obtain ⟨out, w, sR', rfl, rfl, rfl, hw'⟩ :=
    corruptRouter_pkgMultiHybridWrap_inr_step cap κ C (.sub j nq) sH sR hq
  dsimp only [pkgMultiHybridWrap, hComMulHybridWord, StateT.lift, StateT.run,
    protocolSpec] at hw'
  rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind] at hw'
  erw [_root_.PMF.mem_support_bind_iff] at hw'
  obtain ⟨⟨rSub, sR''⟩, hrSub, hw''⟩ := hw'
  rw [Machine.runFrom_pure, Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff] at hw''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw''
  dsimp only [MulHetRouter, hetSessionRouter] at hrSub
  rw [SSP.parFinDep_handle _ j (.inr nq) sR] at hrSub
  obtain ⟨⟨rJ, sJ'⟩, hrJ, heqJ⟩ := mem_support_closeEval_map _ _ hrSub
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqJ
  exact ⟨rJ, sJ', hrJ, rfl, rfl⟩

private theorem hComMul_subNet0_query_le (B : ℕ)
    (nq : RoutedNetQ 2 (HComMulSubIn 0) (HComMulOfHCom2OTNQ 0))
    (hqLen : (hComMulOfHCom2OTRealNetPort.query (.inr (.sub 0 nq))).length ≤ B) :
    ((WordPort.sum hcomAndPartyPort comAndFullNetPort).query nq).length ≤ B := by
  let subNetPort : (j : Fin 2) → WordPort (HComMulOfHCom2OTNQ j) (HComMulOfHCom2OTNR j) :=
    Fin.cases comAndFullNetPort fun _ => dynStringOTRealNetPort mulOTSIDDecoder
  have hfc0Q : (subNetPort 0).query = comAndFullNetPort.query :=
    congrArg (fun p : WordPort (HComMulOfHCom2OTNQ 0) (HComMulOfHCom2OTNR 0) => p.query)
      Fin.cases_zero
  dsimp only [subNetPort, hComMulOfHCom2OTRealNetPort, hComMulOfHCom2OTCompNetPort, WordPort.sum,
    WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
    singleSlotPort, HComMulSimWord.hcomMulSubPartyPort] at hfc0Q hqLen
  simp only [Cslib.Encoding.encSum_inr, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, List.length_cons,
    Cslib.Encoding.length_encProd, Cslib.Encoding.encBits_apply, id_eq, hfc0Q] at hqLen
  change 2 * ((encFinite (Fin 2)) 0).length + 1 +
      ((WordPort.sum hcomAndPartyPort comAndFullNetPort).query nq).length + 1 + 1 ≤ B at hqLen
  omega

private noncomputable def hComMulSubNetPort :
    (j : Fin 2) → WordPort (HComMulOfHCom2OTNQ j) (HComMulOfHCom2OTNR j) :=
  Fin.cases comAndFullNetPort fun _ => dynStringOTRealNetPort mulOTSIDDecoder

private theorem hComMul_encFin2_len (j : Fin 2) : (encFinite (Fin 2) j).length < 2 :=
  Nat.lt_of_lt_of_eq (length_encFinite_lt j) (Nat.card_fin 2)

private theorem hComMul_subNet0_reply_le (c₁ d₁ B κ : ℕ)
    (nq : RoutedNetQ 2 (HComMulSubIn 0) (HComMulOfHCom2OTNQ 0))
    (rJ : RoutedNetR (HComMulSubOut 0) (HComMulOfHCom2OTNR 0))
    (hrep : (((WordInterface.protocol hcomAndPartyPort
      (WordPort.sum hcomAndPartyPort comAndFullNetPort)).reply (.inr nq)) rJ).length ≤
        2 * B + 2 * B + 2 * κ + 24) :
    (hComMulOfHCom2OTRealNetPort.reply
      (.inr (.inr ((hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj 0 rJ)))).length ≤
        4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56 := by
  have hj0 := hComMul_encFin2_len 0
  have hfc0R : (hComMulSubNetPort 0).reply = comAndFullNetPort.reply :=
    congrArg (fun p : WordPort (HComMulOfHCom2OTNQ 0) (HComMulOfHCom2OTNR 0) => p.reply)
      Fin.cases_zero
  dsimp only [hComMulSubNetPort, hComMulOfHCom2OTRealNetPort, hComMulOfHCom2OTCompNetPort,
    WordPort.sum, WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
    singleSlotPort, HComMulSimWord.hcomMulSubPartyPort, hetReplyPkg] at hfc0R ⊢
  simp only [Cslib.Encoding.encSum_inr, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Function.Embedding.coeFn_mk, List.length_cons,
    Cslib.Encoding.length_encProd, Cslib.Encoding.encBits_apply, id_eq, hfc0R]
  change 2 * ((encFinite (Fin 2)) 0).length + 1 + (((WordInterface.protocol hcomAndPartyPort
    (WordPort.sum hcomAndPartyPort comAndFullNetPort)).reply (.inr nq)) rJ).length + 1 + 1 ≤ _
  omega

private theorem hComMul_subNet1_reply_le (c₁ d₁ B κ : ℕ)
    (rJ : RoutedNetR (HComMulSubOut 1) (HComMulOfHCom2OTNR 1))
    (hrep : ((WordPort.sum (dynStringOTPartyPort mulOTSIDDecoder)
      (dynStringOTRealNetPort mulOTSIDDecoder)).reply rJ).length ≤ c₁ * (4 * κ + 26) ^ d₁) :
    (hComMulOfHCom2OTRealNetPort.reply
      (.inr (.inr ((hetReplyPkg 2 HComMulSubOut HComMulOfHCom2OTNR).inj 1 rJ)))).length ≤
        4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56 := by
  have hj1 := hComMul_encFin2_len 1
  have hfc1R : (hComMulSubNetPort 1).reply = (dynStringOTRealNetPort mulOTSIDDecoder).reply :=
    congrArg (fun p : WordPort (HComMulOfHCom2OTNQ 1) (HComMulOfHCom2OTNR 1) => p.reply)
      (Fin.cases_succ (0 : Fin 1))
  dsimp only [hComMulSubNetPort, hComMulOfHCom2OTRealNetPort, hComMulOfHCom2OTCompNetPort,
    WordPort.sum, WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
    singleSlotPort, HComMulSimWord.hcomMulSubPartyPort, dynStringOTPartyPort, WordPort.party,
    mulOTPartyPort, hetReplyPkg] at hfc1R ⊢
  simp only [Cslib.Encoding.encSum_inr, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Function.Embedding.coeFn_mk, List.length_cons,
    Cslib.Encoding.length_encProd, Cslib.Encoding.encBits_apply, id_eq, hfc1R]
  change 2 * ((encFinite (Fin 2)) 1).length + 1 + ((WordPort.sum (dynStringOTPartyPort
    mulOTSIDDecoder) (dynStringOTRealNetPort mulOTSIDDecoder)).reply rJ).length + 1 + 1 ≤ _
  omega

private theorem hComMul_routed_subNet_step (cap : ℕ → ℕ) (c₁ d₁ B κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (nq : RoutedNetQ 2 (HComMulSubIn j) (HComMulOfHCom2OTNQ j))
    (hqLen : (hComMulOfHCom2OTRealNetPort.query (.inr (.sub j nq))).length ≤ B)
    (hc₁ : ∀ {κ' : ℕ} {C' : Finset (Fin 2)}
      (nq1 : RoutedNetQ 2 (HComMulSubIn 1) (HComMulOfHCom2OTNQ 1))
      {s s' : (corruptRouter C' (dynStringOTWordProtocol MulOTSID mulOTLen κ' C')).State}
      {r : RoutedNetR (HComMulSubOut 1) (HComMulOfHCom2OTNR 1)},
      (r, s') ∈ (Machine.closeEval
        (((corruptRouter C' (dynStringOTWordProtocol MulOTSID mulOTLen κ' C')).handle
          (.inr nq1)).run s)).support →
      ((WordPort.sum (dynStringOTPartyPort mulOTSIDDecoder)
        (dynStringOTRealNetPort mulOTSIDDecoder)).reply r).length ≤ c₁ * (4 * κ' + 26) ^ d₁)
    {s s' : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    {r : RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR} (hs : OTProtoInv cap B κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle
        (.inr (.inr (.sub j nq)))).run s)).support) :
    OTProtoInv cap B κ s' ∧
      (hComMulOfHCom2OTRealNetPort.reply r).length ≤
        4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56 := by
  rcases s with ⟨sH, sR⟩
  obtain ⟨rJ, sJ', hrJ, rfl, rfl⟩ := hComMul_routed_subNet_unwrap cap κ C j nq hq
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have hstep := comAndWordProtocol_routed_step cap B B κ C (.inr nq)
      (hComMul_subNet0_query_le B nq hqLen) (fun _ _ _ _ h => by cases h) hs.1 hrJ
    exact ⟨⟨Eq.mpr (congrArg (ComAndWordInv cap B κ)
      (Function.update_self (0 : Fin 2) sJ' sR)) hstep.1, hs.2⟩,
      hComMul_subNet0_reply_le c₁ d₁ B κ nq rJ hstep.2⟩
  · exact ⟨⟨Eq.mpr (congrArg (ComAndWordInv cap B κ)
      (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) sJ' sR)) hs.1, hs.2⟩,
      hComMul_subNet1_reply_le c₁ d₁ B κ rJ (hc₁ nq hrJ)⟩

private theorem hComMulWordProtocolOfHCom2OT_step_bound (cap : ℕ → ℕ) (c₁ d₁ B κ : ℕ)
    (C : Finset (Fin 2))
    (hc₁ : ∀ {κ' : ℕ} {C' : Finset (Fin 2)}
      (nq1 : RoutedNetQ 2 (HComMulSubIn 1) (HComMulOfHCom2OTNQ 1))
      {s s' : (corruptRouter C' (dynStringOTWordProtocol MulOTSID mulOTLen κ' C')).State}
      {r : RoutedNetR (HComMulSubOut 1) (HComMulOfHCom2OTNR 1)},
      (r, s') ∈ (Machine.closeEval
        (((corruptRouter C' (dynStringOTWordProtocol MulOTSID mulOTLen κ' C')).handle
          (.inr nq1)).run s)).support →
      ((WordPort.sum (dynStringOTPartyPort mulOTSIDDecoder)
        (dynStringOTRealNetPort mulOTSIDDecoder)).reply r).length ≤ c₁ * (4 * κ' + 26) ^ d₁)
    (q : (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulOfHCom2OTCompNetQ)
    (hqLen : ((WordInterface.protocol hcomMulPartyPort hComMulOfHCom2OTRealNetPort).request
      q).length ≤ B)
    {s s' : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    {r : protocolSpec 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulOfHCom2OTCompNetQ)
      (RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR) q} (hs : OTProtoInv cap B κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle q).run s)).support) :
    OTProtoInv cap B κ s' ∧
      ((WordInterface.protocol hcomMulPartyPort hComMulOfHCom2OTRealNetPort).reply q r).length ≤
        4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56 := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | mq | ⟨j, nq⟩
  · by_cases hi : i ∈ C
    · have hpure : Machine.closeEval (((corruptRouter C
          (hComMulWordProtocolOfHCom2OT cap κ C)).handle (.inl (i, x))).run s) =
          PMF.pure (none, s) := by rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
      obtain ⟨rfl, rfl⟩ := (_root_.PMF.mem_support_pure_iff (none, s) (r, s')).mp (hpure ▸ hq)
      exact ⟨hs, (by decide : (hcomMulPartyPort.reply none).length ≤ 56).trans (by omega)⟩
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hq
      have h := hComMul_routed_partyHandle_step cap B κ C i x hqLen hs hq
      exact ⟨h.1, h.2.trans (by omega)⟩
  · by_cases hi : i ∈ C
    · obtain ⟨⟨out, st⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
        (closeEval_corruptRouter_inr_inl_mem C (hComMulWordProtocolOfHCom2OT cap κ C) hi x s ▸ hq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hq' : (hcomMulPartyPort.query (i, x)).length ≤ B := by
        change (encSum hcomMulPartyPort.query
          hComMulOfHCom2OTCompNetPort.query (.inl (i, x))).length ≤ B at hqLen
        rw [encSum_inl, List.length_cons] at hqLen
        omega
      have h := hComMul_routed_partyHandle_step cap B κ C i x hq' hs hw
      refine ⟨h.1, ?_⟩
      change (encSum hcomMulPartyPort.reply hComMulOfHCom2OTCompNetPort.reply (.inl out)).length ≤ _
      have hrep := h.2; enc_len at hrep ⊢
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ (r, s')).mp
        (closeEval_corruptRouter_inr_inl_notMem C (hComMulWordProtocolOfHCom2OT cap κ C) hi x s ▸
          hq))
      have h0 : (hcomMulPartyPort.reply none).length = 0 := by decide
      refine ⟨hs, ?_⟩
      change (encSum hcomMulPartyPort.reply
        hComMulOfHCom2OTCompNetPort.reply (.inl none)).length ≤ _
      enc_len
  · rcases s with ⟨sH, sR⟩
    obtain ⟨out, w, sR', rfl, rfl, rfl, hw'⟩ :=
      corruptRouter_pkgMultiHybridWrap_inr_step cap κ C (.outer mq) sH sR hq
    dsimp only [pkgMultiHybridWrap, hComMulHybridWord, StateT.run, Functor.map, StateT.map,
      protocolSpec] at hw'
    rw [liftHetMultiParty_bind, Machine.runFrom_bind, Machine.closeEval_bind] at hw'
    erw [_root_.PMF.mem_support_bind_iff] at hw'
    obtain ⟨⟨res, sR''⟩, hnet, hw''⟩ := hw'
    rw [liftHetMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      _root_.PMF.mem_support_pure_iff] at hw''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw''
    have hres :=
      (safeMulProg_hComMulNetHandleWord mq sH hs.2).run sR hs.1 (res, sR') hnet
    refine ⟨⟨hres.2, hres.1.1⟩, ?_⟩
    have hlen : (HComMulSimWord.encMulNetR res.1).length ≤ κ + 12 := hres.1.2
    change (encSum (encSilentOption encHComMulOutput)
      hComMulOfHCom2OTCompNetPort.reply (.inr (.inl res.1))).length ≤ _
    rw [encSum_inr, List.length_cons]
    have hsum : (hComMulOfHCom2OTCompNetPort.reply (.inl res.1)).length =
        (HComMulSimWord.encMulNetR res.1).length + 1 := rfl
    omega
  · have hq' : (hComMulOfHCom2OTRealNetPort.query (.inr (.sub j nq))).length ≤ B := by
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.sum] at hqLen
      exact hqLen
    exact hComMul_routed_subNet_step cap c₁ d₁ B κ C j nq hq' hc₁ hs hq

private theorem mem_support_comp_init {ι₁ ι₂ ι₃ : Type}
    {s₁ : ι₁ → Type} {s₂ : ι₂ → Type} {s₃ : ι₃ → Type}
    (M₁ : Machine s₂ s₃) (M₂ : Machine s₁ s₂)
    {st₁ : M₁.State} {st₂ : M₂.State}
    (h : (st₁, st₂) ∈ (M₁.comp M₂).init.eval.support) :
    st₁ ∈ M₁.init.eval.support ∧ st₂ ∈ M₂.init.eval.support := by
  change (st₁, st₂) ∈ (M₂.init >>= fun b => M₁.init >>= fun a => pure (a, b)).eval.support at h
  rw [ProbComp.eval_bind, _root_.PMF.mem_support_bind_iff] at h
  obtain ⟨b, hb, h1⟩ := h
  rw [ProbComp.eval_bind, _root_.PMF.mem_support_bind_iff] at h1
  obtain ⟨a, ha, h2⟩ := h1
  rw [ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨ha, hb⟩

private theorem otProtoInv_init (cap : ℕ → ℕ) (B κ : ℕ) {C : Finset (Fin 2)}
    {s₀ : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).init.eval.support) :
    OTProtoInv cap B κ s₀ := by
  rcases s₀ with ⟨sH, sR⟩
  change (sH, sR) ∈ (Machine.init ((pkgMultiHybridWrap _ _).comp
    (MulHetRouter cap κ C))).eval.support at hs₀
  obtain ⟨hsH, hsR⟩ := mem_support_comp_init (pkgMultiHybridWrap _ _) (MulHetRouter cap κ C) hs₀
  dsimp only [MulHetRouter, hetSessionRouter, SSP.parFinDep] at hsR
  obtain ⟨hsC, hsF⟩ := mem_support_comp_init (hybridWrap _) _
    ((ProbComp.mem_support_pi_iff _ sR).mp hsR 0)
  have hsH_eq : sH = {} := (_root_.PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hsH)
  have hsC_eq : (sR 0).1 = {} :=
    (_root_.PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hsC)
  have hsF_eq : (sR 0).2 = HCom2WordState.init (extCap (mulExtCap cap) κ) :=
    (_root_.PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hsF)
  exact ⟨⟨Eq.mpr (congrArg (ComAndProverBound B) hsC_eq) fun j idD st hmem => by
      fin_cases j <;> simp [ComAndHybridWordState.proverList] at hmem,
    Eq.mpr (congrArg (HCom2SentinelInv (extCap (mulExtCap cap) κ)) hsF_eq) fun i => by
      simp [HCom2WordState.init, HCom2WordState.bank, HComWordState.init]⟩,
    Eq.mpr (congrArg (ChalLenInv κ) hsH_eq) (by simp [ChalLenInv])⟩

/-- Schedule-independent empty-oracle `RepliesFitOn` certificate for
`hComMulWordProtocolOfHCom2OT cap`: for every capacity schedule `cap : ℕ → ℕ` (without any
computability assumption), any `IsCostBounded B` program receives replies of length at most
`4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56`. -/
public theorem exists_repliesFitOn_of_hComMulWordProtocolOfHCom2OT_empty (cap : ℕ → ℕ) :
    ∃ c₁ d₁ : ℕ, ∀ {κ b B : ℕ} {C : Finset (Fin 2)} {State : Type}
      {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
      {α : Type}
      (prog : ProbOracleComp
        (protocolSpec 2 HComMulInput HComMulOutput
          (RoutedNetQ 2 HComMulInput HComMulOfHCom2OTCompNetQ)
          (RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR)) α)
      {s₀ : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State},
      s₀ ∈ (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).init.eval.support →
      OracleComp.IsCostBounded
        (WordInterface.protocol hcomMulPartyPort hComMulOfHCom2OTRealNetPort).requestCost
        prog B →
      ∀ sO : State,
        RepliesFitOn (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)) WordInterface.empty
          (WordInterface.protocol hcomMulPartyPort hComMulOfHCom2OTRealNetPort)
          b (4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56) oracle prog s₀ sO := by
  obtain ⟨c₁, d₁, hc₁⟩ := ot_sub1_reply_bound
  refine ⟨c₁, d₁, fun {κ b B C State oracle α} prog {s₀} hs₀ hprog sO => ?_⟩
  let iE := WordInterface.protocol hcomMulPartyPort hComMulOfHCom2OTRealNetPort
  have hrec : ∀ {k : ℕ} (p : ProbOracleComp
        (protocolSpec 2 HComMulInput HComMulOutput
          (RoutedNetQ 2 HComMulInput HComMulOfHCom2OTCompNetQ)
          (RoutedNetR HComMulOutput HComMulOfHCom2OTCompNetR)) α)
      (s_cur : (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).State) (sO' : State),
      k ≤ B → OTProtoInv cap B κ s_cur → OracleComp.IsCostBounded iE.requestCost p k →
      RepliesFitOn (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)) WordInterface.empty
        iE b (4 * B + 2 * κ + c₁ * (4 * κ + 26) ^ d₁ + 56) oracle p s_cur sO' := by
    intro k p
    induction p generalizing k with
    | pure a => intro s_cur sO' _ _ _; exact .pure a s_cur sO'
    | liftBind op cont ih =>
      intro s_cur sO' hk hinv hp
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
      cases op with
      | inl _ =>
        exact .coin fun a => ih a s_cur sO' (by omega) hinv ((hcont a).mono (Nat.sub_le _ _))
      | inr q =>
        have hqLen : (iE.request q).length ≤ B := by
          change (iE.request q).length + 1 ≤ k at hle; omega
        refine .query (fun x hx => ?_) (fun x hx => ?_)
        · rcases x with ⟨⟨reply, s_next⟩, sO''⟩
          rw [runWith_lowerWith_empty, _root_.PMF.mem_support_map_iff] at hx
          obtain ⟨⟨r, s_next'⟩, hr, hxeq⟩ := hx
          obtain ⟨h1, _⟩ := Prod.mk.inj hxeq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact (hComMulWordProtocolOfHCom2OT_step_bound cap c₁ d₁ B κ C hc₁ q hqLen hinv hr).2
        · rcases x with ⟨⟨reply, s_next⟩, sO''⟩
          rw [runWith_lowerWith_empty, _root_.PMF.mem_support_map_iff] at hx
          obtain ⟨⟨r, s_next'⟩, hr, hxeq⟩ := hx
          obtain ⟨h1, _⟩ := Prod.mk.inj hxeq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact ih r s_next' sO'' (by omega)
            (hComMulWordProtocolOfHCom2OT_step_bound cap c₁ d₁ B κ C hc₁ q hqLen hinv hr).1
            (hcont r)
  exact hrec prog s₀ sO le_rfl (otProtoInv_init cap B κ hs₀) hprog

end CapIndepOTProtocol

end Cslib.Crypto.Protocols.UC
