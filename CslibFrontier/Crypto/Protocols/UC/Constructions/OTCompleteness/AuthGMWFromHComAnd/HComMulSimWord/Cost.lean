/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Bounds
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen

/-!
# Outgoing Request-Cost Bounds for `hComMulSimWord`

Proves the per-activation outgoing `WordInterface.requestCost` bound `isCostBounded_simHandleWord`
for `hComMulSimWord` (`HComMulSimWord.Core`, #1212) over `hcomMulIdealNetPort`, reusing the slot
and wire-length lemmas from `HComMulSimWord.Bounds`. Because `lookupMulReq` filters `MulSpec`
entries by `MulSpec.inBounds c`, the cost bound depends only on the incoming query length and
`slotBits (cap κ) κ`, not on the current simulator state or on untruncated oracle replies.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.isCostBounded_simHandleWord`: outgoing
  `WordInterface.requestCost` bound for `simHandleWord` over `hcomMulIdealNetPort`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.BitString Cslib.ProbOracleComp

/-! ### Costs of single ideal-network requests -/

private abbrev idealCost := (WordInterface.net hcomMulIdealNetPort).requestCost

private theorem cost_sampleOrPure (K : ℕ) (o : Option (List Bool)) :
    (sampleOrPure K o).IsCostBounded idealCost 0 := by
  cases o with
  | some bs => exact .pure bs 0
  | none => exact isCostBounded_sample _ _

/-- Conditional rule keeping the guard as a hypothesis of the first branch. -/
private theorem cost_ite {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComMulIdealNetSpec α} {B : ℕ}
    (ha : P → a.IsCostBounded idealCost B) (hb : b.IsCostBounded idealCost B) :
    (if P then a else b).IsCostBounded idealCost B :=
  iteInduction (motive := (OracleComp.IsCostBounded idealCost · B)) ha fun _ => hb

private theorem cost_qIdealParty (i : Fin 2) (x : HComMulInput) :
    (qIdealParty i x).IsCostBounded idealCost ((encHComMulInput x).length + 6) := by
  refine ((isCostBounded_query (spec := HComMulIdealNetSpec) _ (.inl (i, x))).bind_zero_right
    fun r => by cases r <;> exact .pure _ 0).mono ?_
  change (false :: encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length + 1 ≤ _
  enc_len [encFinEnum_fin_apply]

private theorem cost_qIdealBack (bq : HComMulBackdoor) :
    (qIdealBack bq).IsCostBounded idealCost ((encHComMulBackdoor bq).length + 2) :=
  (isCostBounded_query (spec := HComMulIdealNetSpec) _ (.inr bq)).bind_zero_right fun r => by
    cases r <;> exact .pure _ 0

private theorem cost_qIdealHComBack (bq : HComAndBackdoor) :
    (qIdealHComBack bq).IsCostBounded idealCost ((encHComAndBackdoor bq).length + 3) := by
  refine ((cost_qIdealBack (.hcomAnd bq)).bind_zero_right fun r => by
    cases r <;> exact .pure _ 0).mono ?_
  rw [encHComMulBackdoor_apply]
  enc_len [encHComMulBackdoor_toSum]

private theorem cost_qCommit_le {c κ id : ℕ} (p : Fin 2) (hid : id < c) :
    (qIdealHComBack (.hcom ⟨p, .queryCommit id⟩)).IsCostBounded idealCost (slotBits c κ + 12) := by
  have := length_lt_c_le_slotBits (κ := κ) hid
  refine (cost_qIdealHComBack _).mono ?_
  rw [encHComAndBackdoor_apply]
  enc_len [encFinEnum_fin_apply, encHComAndBackdoor_toSum, encHCom2Backdoor_apply,
    encHComBackdoor_apply, encHComBackdoor_toSum]

/-- Every multiplication-slot backdoor request at an in-range `mId` costs at most
`2 * slotBits c κ + 12`. -/
private theorem cost_mulBack_le {c κ mId : ℕ} (hm : mId < c) (p : Fin 2) (b : Bool) :
    ∀ bq ∈ [HComMulBackdoor.queryMul mId, .computeMul mId b, .commitMulOut mId p,
      .deliverMul mId p, .abortMul mId p],
      (qIdealBack bq).IsCostBounded idealCost (2 * slotBits c κ + 12) := by
  intro bq hbq
  have := length_lt_c_le_slotBits (κ := κ) hm
  refine (cost_qIdealBack _).mono ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbq
  rcases hbq with rfl | rfl | rfl | rfl | rfl <;> rw [encHComMulBackdoor_apply] <;>
    enc_len [encFinEnum_fin_apply, encHComMulBackdoor_toSum]

private theorem cost_reqMul_le {c κ mId : ℕ} {sp : MulSpec} (p : Fin 2)
    (hm : mId < c) (hsp : sp.inBounds c = true) :
    (qIdealParty p (.reqMul mId sp)).IsCostBounded idealCost (9 * slotBits c κ + 24) := by
  have := length_lt_c_le_slotBits (κ := κ) hm
  have := length_encMulSpec_of_inBounds (κ := κ) hsp
  refine (cost_qIdealParty _ _).mono ?_
  rw [encHComMulInput_apply]
  enc_len [encHComMulInput_toSum]

/-! ### Subroutine request costs -/

private theorem cost_sub0Party (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) :
    (simSub0PartyWord c C i x s).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length + 64 * (slotBits c κ + 1)) := by
  have hx : (encHComAndInput x).length ≤
      ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length := by
    change _ ≤ (false :: encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length
    enc_len
  have hfwd (x' : HComMulInput) (hle : (encHComMulInput x').length ≤
      (encHComAndInput x).length + 1) :
      (qIdealParty i x').IsCostBounded idealCost
        (((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length + 64 * (slotBits c κ + 1)) :=
    (cost_qIdealParty i x').mono (by omega)
  dsimp only [simSub0PartyWord]
  refine cost_ite (fun _ => .pure _ _) ?_
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ | queryCommit _ | queryOpen _ =>
    refine cost_ite (fun _ => (hfwd _ ?_).bind_pure) (.pure _ _)
    rw [encHComMulInput_apply, encHComAndInput_apply]
    enc_len [encHComMulInput_toSum, encHComAndInput_toSum]
  | queryAnd _ _ idD =>
    refine cost_ite (fun hg => cost_ite (fun _ => (hfwd _ ?_).bind_pure) ?_) (.pure _ _)
    · rw [encHComMulInput_apply, encHComAndInput_apply]
      enc_len [encHComMulInput_toSum, encHComAndInput_toSum]
    · have := length_lt_c_le_slotBits (κ := κ) (by simp_all : idD < c)
      refine ((cost_qIdealHComBack (.queryAnd (1 - i) idD)).bind_zero_right fun _ =>
        cost_ite (fun _ => .pure _ 0) (.pure _ 0)).mono ?_
      rw [encHComAndBackdoor_apply]
      enc_len [encFinEnum_fin_apply, encHComAndBackdoor_toSum]

private theorem cost_sub0Back (c κ : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) :
    (simSub0BackWord c C bq s).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) := by
  have hbq : ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length =
    (encHComAndBackdoor bq).length + 1 := rfl
  have hB1 : (qIdealHComBack bq).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) :=
    (cost_qIdealHComBack bq).mono (by omega)
  have hB2 : (qIdealBack (.hcomAnd bq)).IsCostBounded idealCost
      (((hcomMulSubRoutedNetPort 0).query (.inr bq)).length + 64 * (slotBits c κ + 1)) := by
    refine (cost_qIdealBack _).mono ?_
    rw [encHComMulBackdoor_apply]
    enc_len [encHComMulBackdoor_toSum]
  rcases bq with ⟨_, _ | _ | _ | _ | _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals first
    | exact cost_ite (fun _ => hB1.bind_pure) (.pure _ _)
    | exact cost_ite (fun _ => hB2.bind_pure) (.pure _ _)
    | exact hB2.bind_pure

private theorem cost_sub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimWordState) :
    (simSub1Word c κ C subQ s).IsCostBounded idealCost 0 := by
  rcases subQ with ⟨i, x⟩ | bq
  · exact cost_ite (fun _ => .pure _ 0) (.pure _ 0)
  · dsimp only [simSub1Word, simSub1BackWord]
    refine cost_ite (fun _ => ?_) (.pure _ 0)
    cases s.ot.choice.lookup bq.ssid with
    | none => exact .pure _ 0
    | some _ =>
      exact isCostBounded_sample_bind fun _ => (cost_sampleOrPure _ _).bind_zero_left fun _ =>
        (cost_sampleOrPure _ _).bind_pure

/-! ### Outer `MulNetQ` request costs -/

/-- Outgoing request budget of one outer `MulNetQ` activation. -/
private abbrev NetCost {α : Type} (c κ : ℕ) (p : ProbOracleComp HComMulIdealNetSpec α) : Prop :=
  p.IsCostBounded idealCost (64 * (slotBits c κ + 1))

private theorem netCost_abortMul {β : Type} {c κ mId : ℕ} (hm : mId < c) (p : Fin 2) (v : β) :
    NetCost c κ (qIdealBack (.abortMul mId p) >>= fun _ => pure v) :=
  ((cost_mulBack_le (κ := κ) hm p false _ (by simp)).bind_pure).mono (by omega)

private theorem netCost_deliverMul {β : Type} {c κ mId : ℕ} (hm : mId < c) (p : Fin 2) (v : β) :
    NetCost c κ (qIdealBack (.deliverMul mId p) >>= fun _ => pure v) :=
  ((cost_mulBack_le (κ := κ) hm p false _ (by simp)).bind_pure).mono (by omega)

private theorem netCost_queryMul {β : Type} {c κ mId n : ℕ} (hm : mId < c)
    {f : HComMulBackR → ProbOracleComp HComMulIdealNetSpec β}
    (hf : ∀ r, (f r).IsCostBounded idealCost n) (hn : n ≤ 62 * slotBits c κ + 52) :
    NetCost c κ (qIdealBack (.queryMul mId) >>= f) :=
  ((cost_mulBack_le (κ := κ) hm 0 false _ (by simp)).bind hf).mono (by omega)

/-- Shared request pattern of `initR` and `startOT1`: one `queryMul`, whose reply only selects the
returned value. -/
private theorem netCost_recordReq {β : Type} {c κ mId : ℕ} {P : Prop} [Decidable P]
    (hP : P → mId < c) (i : Fin 2) (f : MulSpec → β) (v : β) :
    NetCost c κ (if P then qIdealBack (.queryMul mId) >>= fun r => match extractMulReq r i with
      | some sp => if sp.inBounds c then pure (f sp) else pure v
      | none => pure v else pure v) := by
  refine cost_ite (fun h => netCost_queryMul (n := 0) (hP h) (fun r => ?_) (by omega)) (.pure _ _)
  cases extractMulReq r i with
  | none => exact .pure _ 0
  | some _ => exact cost_ite (fun _ => .pure _ 0) (.pure _ 0)

/-- Shared request pattern of `openD` and `openE`: one `queryCommit` on a request field, followed
by a private coin. -/
private theorem netCost_openMask {β : Type} {c κ mId : ℕ} {P : Prop} [Decidable P]
    {l : List (ℕ × MulSpec)} (i : Fin 2) {fld : MulSpec → ℕ}
    (hfld : ∀ sp, sp.inBounds c = true → fld sp < c) {Q : MulSpec → Option HComAndOutput → Prop}
    [∀ sp o, Decidable (Q sp o)] (f : MulSpec → Bool → β) (v : β) :
    NetCost c κ (if P then match lookupMulReq c l mId with
      | some sp => qIdealHComBack (.hcom ⟨i, .queryCommit (fld sp)⟩) >>= fun o =>
          if Q sp o then sample unifBool >>= fun d => pure (f sp d) else pure v
      | none => pure v else pure v) :=
  reqGuard_induction (motive := NetCost c κ) (fun _ sp hsp =>
    ((cost_qCommit_le (κ := κ) i (hfld sp hsp)).bind_zero_right fun _ =>
      cost_ite (fun _ => isCostBounded_sample_bind fun _ => .pure _ 0) (.pure _ 0)).mono
      (by omega)) (.pure _ _)

/-- Shared output-share emission of `commitU` and `commitV`: an optional corrupt-party `reqMul`
followed by `computeMul` and `commitMulOut`. -/
private theorem cost_emitShare {β : Type} {c κ mId : ℕ} {sp : MulSpec} (hm : mId < c)
    (hsp : sp.inBounds c = true) (i j : Fin 2) (b : Bool) (v : β) {P : Prop} [Decidable P] :
    (if P then do
      let _ ← qIdealParty i (.reqMul mId sp)
      let _ ← qIdealBack (.computeMul mId b)
      let _ ← qIdealBack (.commitMulOut mId j)
      return v
    else do
      let _ ← qIdealBack (.computeMul mId false)
      let _ ← qIdealBack (.commitMulOut mId j)
      return v : ProbOracleComp HComMulIdealNetSpec β).IsCostBounded idealCost
      (13 * slotBits c κ + 48) := by
  have htail (b' : Bool) : (qIdealBack (.computeMul mId b') >>= fun _ =>
      qIdealBack (.commitMulOut mId j) >>= fun _ => (pure v : ProbOracleComp _ β)).IsCostBounded
      idealCost (4 * slotBits c κ + 24) :=
    ((cost_mulBack_le (κ := κ) hm j b' _ (by simp)).bind fun _ =>
      (cost_mulBack_le (κ := κ) hm j b' _ (by simp)).bind_pure).mono (by omega)
  exact cost_ite (fun _ => ((cost_reqMul_le (κ := κ) i hm hsp).bind fun _ => htail b).mono
    (by omega)) ((htail false).mono (by omega))

private theorem cost_commitU (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simCommitUWord c κ C mId s) := by
  dsimp only [simCommitUWord]
  exact reqGuard_induction₂ (motive := NetCost c κ) (fun hg sp _ hsp =>
    ((cost_qCommit_le (κ := κ) 0 (mulSpec_bounds hsp).2.2.1).bind (m := 13 * slotBits c κ + 48)
      fun _ => cost_ite (fun _ =>
        openPoll_induction (motive := (OracleComp.IsCostBounded idealCost · _))
          (fun _ => cost_emitShare (by simp_all) hsp 1 0 _ _)
          (((cost_mulBack_le (κ := κ) (by simp_all : mId < c) 0 false _ (by simp)).bind_pure).mono
            (by omega)) (.pure _ _)) (.pure _ _)).mono (by omega)) (.pure _ _)

private theorem cost_commitV (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simCommitVWord c κ C mId s) := by
  dsimp only [simCommitVWord]
  exact reqGuard_induction₂ (motive := NetCost c κ) (fun hg sp _ hsp =>
    ((cost_qCommit_le (κ := κ) 1 (mulSpec_bounds hsp).2.2.2).bind (m := 13 * slotBits c κ + 48)
      fun _ => cost_ite (fun _ =>
        openPoll_induction (motive := (OracleComp.IsCostBounded idealCost · _))
          (fun _ => cost_emitShare (by simp_all) hsp 0 1 _ _)
          (((cost_mulBack_le (κ := κ) (by simp_all : mId < c) 1 false _ (by simp)).bind_pure).mono
            (by omega)) (.pure _ _)) (.pure _ _)).mono (by omega)) (.pure _ _)

private theorem cost_initR (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetCost c κ (simInitRWord c κ C mId s) :=
  netCost_recordReq (by simp_all) 0 _ _

private theorem cost_startOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simStartOT1Word c κ C mId j s) :=
  netCost_recordReq (by simp_all) 1 _ _

private theorem cost_commitOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simCommitOT1Word c κ C mId j s) := by
  dsimp only [simCommitOT1Word]
  refine cost_ite (fun hg => ?_) (.pure _ _)
  cases lookupMulReq c s.p1.req mId with
  | none => exact .pure _ _
  | some sp =>
    dsimp only
    rcases classifyOT (mulOTLen κ) (s.ot.recvOut (mulOTLen κ) ⟨sp, mId, j⟩) with _ | (_ | _) | _
    · exact .pure _ _
    · exact .pure _ _
    · exact .pure _ _
    · exact netCost_abortMul (by simp_all) 1 _

private theorem cost_check0Com (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simCheck0ComWord c κ C mId j s) := by
  dsimp only [simCheck0ComWord]
  refine cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => ?_) (.pure _ _)) (.pure _ _))
    (.pure _ _)
  cases lookupMulReq c s.p1.req mId with
  | none => exact .pure _ _
  | some _ => exact isCostBounded_sample_bind fun _ => .pure _ _

private theorem cost_sendChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simSendChal1Word c κ C mId j s) := by
  dsimp only [simSendChal1Word]
  refine cost_ite (fun _ => ?_) (.pure _ _)
  cases s.p1.chal1.lookup (mId, j) with
  | some _ => exact .pure _ _
  | none => exact cost_ite (fun _ => isCostBounded_sample_bind fun _ => .pure _ _) (.pure _ _)

private theorem cost_respondChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) : NetCost c κ (simRespondChal1Word c κ C mId j es s) := by
  dsimp only [simRespondChal1Word]
  refine cost_ite (fun _ => ?_) (.pure _ _)
  cases lookupMulReq c s.p0.req mId with
  | none => exact .pure _ _
  | some _ =>
    exact isCostBounded_sample_bind fun _ => (cost_sampleOrPure _ _).bind_zero_left fun _ =>
      .pure _ _

private theorem cost_verifyChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simVerifyChal1Word c κ C mId j s) := by
  dsimp only [simVerifyChal1Word]
  refine cost_ite (fun hg => ?_) (.pure _ _)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only
  case some.some.some ch vs es =>
    cases check1Outcome c κ C mId j ch vs es s.hcom with
    | waiting | opened _ => exact .pure _ _
    | aborted => exact netCost_abortMul (by simp_all) 1 _
  all_goals exact .pure _ _

private theorem cost_sendChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simSendChal2Word c κ C mId j s) := by
  dsimp only [simSendChal2Word]
  refine cost_ite (fun _ => ?_) (.pure _ _)
  cases s.p0.chal2.lookup (mId, j) with
  | some _ => exact .pure _ _
  | none =>
    refine cost_ite (fun _ => ?_) (.pure _ _)
    cases lookupMulReq c s.p0.req mId with
    | none => exact .pure _ _
    | some _ =>
      exact cost_ite (fun _ => isCostBounded_sample_bind fun _ => isCostBounded_sample_bind
        fun _ => (cost_sampleOrPure _ _).bind_zero_left fun _ => .pure _ _) (.pure _ _)

private theorem cost_respondChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) : NetCost c κ (simRespondChal2Word c κ C mId j es s) := by
  dsimp only [simRespondChal2Word]
  refine cost_ite (fun hg => ?_) (.pure _ _)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> dsimp only
  case some.some ch vs =>
    cases (check2Outcome c κ C mId j ch vs es s.hcom).1 with
    | waiting | opened _ => exact .pure _ _
    | aborted => exact netCost_abortMul (by simp_all) 1 _
  all_goals exact .pure _ _

private theorem cost_verifyChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetCost c κ (simVerifyChal2Word c κ C mId j s) := by
  dsimp only [simVerifyChal2Word]
  refine cost_ite (fun hg => ?_) (.pure _ _)
  cases s.chal2Data.lookup (mId, j) with
  | none => exact .pure _ _
  | some tr =>
    dsimp only
    cases verifyB2SimWord c κ mId j tr (mulCheckReps κ) s.hcom with
    | waiting | passed _ => exact .pure _ _
    | failed => exact netCost_abortMul (by simp_all) 0 _

private theorem cost_openD (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetCost c κ (simOpenDWord c κ C mId s) :=
  netCost_openMask 0 (fun _ hsp => (mulSpec_bounds hsp).1) _ _

private theorem cost_openE (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetCost c κ (simOpenEWord c κ C mId s) :=
  netCost_openMask 1 (fun _ hsp => (mulSpec_bounds hsp).2.1) _ _

private theorem cost_finish0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetCost c κ (simFinish0Word c κ C mId s) := by
  dsimp only [simFinish0Word]
  refine reqGuard_induction₃ (motive := NetCost c κ) (fun hg sp d _ _ => ?_) (.pure _ _)
  rcases classifyOpen (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
    _ | (_ | _) | _
  · exact .pure _ _
  · exact netCost_deliverMul (by simp_all) 0 _
  · exact netCost_abortMul (by simp_all) 0 _
  · exact netCost_abortMul (by simp_all) 0 _

private theorem cost_finish1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetCost c κ (simFinish1Word c κ C mId s) := by
  dsimp only [simFinish1Word]
  exact reqGuard_induction₃ (motive := NetCost c κ) (fun hg _ _ _ _ =>
    openPoll_induction (motive := NetCost c κ) (fun _ => netCost_deliverMul (by simp_all) 1 _)
      (netCost_abortMul (by simp_all) 1 _) (.pure _ _)) (.pure _ _)

private theorem cost_abortParty (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) : NetCost c κ (simAbortPartyWord c C mId p s) := by
  dsimp only [simAbortPartyWord]
  have hab (hm : mId < c) (i : Fin 2) (v : MulNetR × HComMulSimWordState) :=
    (cost_mulBack_le (κ := κ) hm i false (.abortMul mId i) (by simp)).bind_pure (f := fun _ => v)
  refine cost_ite (fun _ => cost_ite (fun hg => ?_) (.pure _ _))
    (cost_ite (fun hg => ?_) (.pure _ _)) <;>
  · have hm : mId < c := by simp_all
    refine netCost_queryMul hm (fun r => ?_) (by omega : 2 * slotBits c κ + 12 ≤ _)
    cases r <;> first | exact .pure _ _ | exact cost_ite (fun _ => hab hm _ _) (.pure _ _)

private theorem cost_simNetWord (c κ : ℕ) (C : Finset (Fin 2)) (nq : MulNetQ)
    (s : HComMulSimWordState) : NetCost c κ (simNetWord c κ C nq s) := by
  cases nq with
  | initR m => exact cost_initR c κ C m s
  | startOT0 _ _ => exact .pure _ _
  | startOT1 m j => exact cost_startOT1 c κ C m j s
  | commitOT1 m j => exact cost_commitOT1 c κ C m j s
  | check0Com m j => exact cost_check0Com c κ C m j s
  | sendChal1 m j => exact cost_sendChal1 c κ C m j s
  | respondChal1 m j es => exact cost_respondChal1 c κ C m j es s
  | verifyChal1 m j => exact cost_verifyChal1 c κ C m j s
  | sendChal2 m j => exact cost_sendChal2 c κ C m j s
  | respondChal2 m j es => exact cost_respondChal2 c κ C m j es s
  | verifyChal2 m j => exact cost_verifyChal2 c κ C m j s
  | openD m => exact cost_openD c κ C m s
  | openE m => exact cost_openE c κ C m s
  | commitU m => exact cost_commitU c κ C m s
  | commitV m => exact cost_commitV c κ C m s
  | finish0 m => exact cost_finish0 c κ C m s
  | finish1 m => exact cost_finish1 c κ C m s
  | abortParty m p => exact cost_abortParty c κ C m p s

/-! ### Activation-level request cost -/

/-- Outgoing `WordInterface.requestCost` bound for one activation of `simHandleWord` over
`hcomMulIdealNetPort`, independent of the current state and of untruncated oracle replies. -/
theorem isCostBounded_simHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) :
    OracleComp.IsCostBounded (WordInterface.net hcomMulIdealNetPort).requestCost
      (simHandleWord cap κ C q s)
      ((hcomMulRealNetPort.query q).length + 64 * (slotBits (cap κ) κ + 1)) := by
  match q with
  | .inl _ => exact .pure _ _
  | .inr (.outer nq) =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((cost_simNetWord (cap κ) κ C nq s).mono (Nat.le_add_left _ _))
  | .inr (.sub 0 subQ) =>
    have hq := length_realQuery_sub_ge 0 subQ
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rcases subQ with ⟨i, x⟩ | bq
    · exact (cost_sub0Party (cap κ) κ C i x s).mono (by omega)
    · exact (cost_sub0Back (cap κ) κ C bq s).mono (by omega)
  | .inr (.sub 1 subQ) =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((cost_sub1 (cap κ) κ C subQ s).mono (Nat.zero_le _))

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
