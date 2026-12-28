/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimKernel

/-!
# Opening-Pad Request Invariant for `authGMWBCRelay`

Tracks the exact correspondence (`PadReqInv`) between each honest party's local
`OpenState.openStarted` log and the presence of its `HComMulInput.reqMul` request at
`mpGMWMulId κ w (.pad rRole)` in every incident pairwise `fHComMul` session (`#1212`). Together with
`exists_openProbe`, this justifies detecting whether an honest `AuthGMWNetQ.startOpen` fired for
`n ≥ 2` via a single read-only `HComMulBackdoor.queryMul` probe.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.SamePadReqs`: preservation of pairwise capacities and
  honest-role opening-pad multiplication requests.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.NoPadInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.PreservesPad`: syntactic/semantic predicate for
  subroutine programs issuing no opening-pad `reqMul`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.PadReqInv`: `openStarted` ↔ pad-`reqMul` invariant.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.markOpenStarted`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.startOpenProg`: party update and subroutine calls of an
  honest `startOpen`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.samePadReqs_of_subNet`: arbitrary adversarial routed
  subroutine activations preserve `SamePadReqs`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSubs_startOpenProg`: deterministic evaluation and
  `PadReqInv` preservation of `startOpenProg`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.exists_openProbe`: `openProbe?` succeeds for all `n ≥ 2`
  with endpoints matching `(i, r)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState AuthGMWSim

/-! ### `HComMulState` capacity and `mulSlots.req` preservation -/

private theorem hcomMul_stepInput_cap (i : Fin 2) (x : HComMulInput) (s : HComMulState) :
    (s.stepInput i x).2.cap = s.cap := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ =>
    exact HComAndState.stepInput_cap s.hcomAnd i _ 0
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    dsimp only [HComMulState.stepInput]
    split_ifs
    · exact HComAndState.stepInput_cap s.hcomAnd i _ 0
    · rfl
  | reqMul _ _ =>
    dsimp only [HComMulState.stepInput]
    split_ifs <;> rfl
  | queryMul mId => rw [HComMulState.stepInput_queryMul_snd]

private theorem hcomMul_stepInput_req_of_ne (i role : Fin 2) (x : HComMulInput) (s : HComMulState)
    (mId : ℕ) (h : ∀ m sp, x = .reqMul m sp → m ≠ mId ∨ role ≠ i) :
    ((s.stepInput i x).2.mulSlots mId).req role = (s.mulSlots mId).req role := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ => rfl
  | queryCommit _ | queryOpen _ | queryAnd _ _ _ =>
    dsimp only [HComMulState.stepInput]
    split_ifs <;> rfl
  | queryMul _ => rw [HComMulState.stepInput_queryMul_snd]
  | reqMul m sp =>
    dsimp only [HComMulState.stepInput]
    split_ifs
    · dsimp only [HComMulState.setMul]
      rcases h m sp rfl with hm | hr
      · rw [Function.update_of_ne hm.symm]
      · by_cases hm : mId = m
        · subst hm
          rw [Function.update_self]
          exact Function.update_of_ne hr _ _
        · rw [Function.update_of_ne hm]
    · rfl

private theorem setMul_sameReq (s : HComMulState) (m : ℕ) (slot : MulSlot)
    (hr : slot.req = (s.mulSlots m).req) (mId : ℕ) :
    ((s.setMul m slot).mulSlots mId).req = (s.mulSlots mId).req := by
  dsimp only [HComMulState.setMul]
  by_cases hm : mId = m
  · subst hm
    rw [Function.update_self, hr]
  · rw [Function.update_of_ne hm]

private theorem hcomMul_stepBackdoor_frame (bq : HComMulBackdoor) (s : HComMulState)
    {y : HComMulBackR × HComMulState} (hy : y ∈ (s.stepBackdoor bq).eval.support) :
    y.2.cap = s.cap ∧ ∀ mId, (y.2.mulSlots mId).req = (s.mulSlots mId).req := by
  have hpure : ∀ {r s'}, y ∈ (pure (r, s') : ProbComp _).eval.support →
      s'.cap = s.cap → (∀ mId, (s'.mulSlots mId).req = (s.mulSlots mId).req) →
      y.2.cap = s.cap ∧ ∀ mId, (y.2.mulSlots mId).req = (s.mulSlots mId).req := by
    intro r s' h hc hr
    rw [ProbComp.eval_pure] at h
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact ⟨hc, hr⟩
  cases bq with
  | hcomAnd q => exact hpure hy (HComAndState.stepBackdoor_cap s.hcomAnd q 0) (fun _ => rfl)
  | queryMul _ =>
    dsimp only [HComMulState.stepBackdoor] at hy
    split_ifs at hy <;> exact hpure hy rfl (fun _ => rfl)
  | abortMul mId i =>
    dsimp only [HComMulState.stepBackdoor, HComMulState.abortMulSlot] at hy
    split_ifs at hy
    · exact hpure hy rfl (setMul_sameReq s mId _ rfl)
    all_goals exact hpure hy rfl (fun _ => rfl)
  | computeMul mId _ =>
    dsimp only [HComMulState.stepBackdoor] at hy
    repeat' split at hy
    all_goals first
      | exact hpure hy rfl (fun _ => rfl)
      | exact hpure hy rfl (setMul_sameReq s mId _ rfl)
      | (rw [ProbComp.eval_bind] at hy
         obtain ⟨_, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
         exact hpure hy rfl (setMul_sameReq s mId _ rfl))
  | commitMulOut mId i =>
    dsimp only [HComMulState.stepBackdoor] at hy
    repeat' split at hy
    all_goals first
      | exact hpure hy rfl (fun _ => rfl)
      | exact hpure hy (HComMulState.setBankBit_bank_cap _ i _ _ 0) (setMul_sameReq _ mId _ rfl)
  | deliverMul mId _ =>
    dsimp only [HComMulState.stepBackdoor] at hy
    repeat' split at hy
    all_goals first
      | exact hpure hy rfl (fun _ => rfl)
      | exact hpure hy rfl (setMul_sameReq s mId _ rfl)

/-! ### `SamePadReqs` and `PreservesPad` -/

/-- `sub'` agrees with `sub` on every pairwise `fHComMul` capacity and every honest party's
opening-pad `reqMul` slot. -/
@[expose] def SamePadReqs {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (C : Finset (Fin n))
    (sub sub' : AuthGMWSubState n cap κ C) : Prop :=
  ∀ e : Fin (pairCount n),
    (pairState sub' e).cap = (pairState sub e).cap ∧
    ∀ (role rRole : Fin 2) (w : ℕ), edgeParty e role ∉ C →
      ((pairState sub' e).mulSlots (mpGMWMulId κ w (.pad rRole))).req role =
        ((pairState sub e).mulSlots (mpGMWMulId κ w (.pad rRole))).req role

/-- `SamePadReqs` is reflexive. -/
theorem SamePadReqs.refl {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (sub : AuthGMWSubState n cap κ C) : SamePadReqs κ C sub sub :=
  fun _ => ⟨rfl, fun _ _ _ _ => rfl⟩

/-- `SamePadReqs` is transitive. -/
theorem SamePadReqs.trans {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ s₃ : AuthGMWSubState n cap κ C}
    (h₁ : SamePadReqs κ C s₁ s₂) (h₂ : SamePadReqs κ C s₂ s₃) : SamePadReqs κ C s₁ s₃ :=
  fun e => ⟨(h₂ e).1.trans (h₁ e).1, fun rl rr w hC => ((h₂ e).2 rl rr w hC).trans
    ((h₁ e).2 rl rr w hC)⟩

private theorem samePadReqs_update_pair {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (sub : AuthGMWSubState n cap κ C) (e : Fin (pairCount n)) (s' : HComMulState)
    (hc : s'.cap = (pairState sub e).cap)
    (hr : ∀ (role rRole : Fin 2) (w : ℕ), edgeParty e role ∉ C →
      (s'.mulSlots (mpGMWMulId κ w (.pad rRole))).req role =
        ((pairState sub e).mulSlots (mpGMWMulId κ w (.pad rRole))).req role) :
    SamePadReqs κ C sub (Function.update sub e.succ s') := by
  intro e'
  rw [pairState_update_succ]
  by_cases h : e' = e
  · subst h
    rw [ite_eq_left rfl]
    exact ⟨hc, hr⟩
  · rw [ite_eq_right h]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- An `HComMulInput` never calls `reqMul` on an opening-pad session `mpGMWMulId κ w (.pad r)`. -/
@[expose] def NoPadInput (κ : ℕ) : HComMulInput → Prop
  | .reqMul mId _ => ∀ w rRole, mId ≠ mpGMWMulId κ w (.pad rRole)
  | _ => True

/-- Every supported run of `prog` over `authGMWSubFamily` preserves `SamePadReqs`. -/
@[expose] def PreservesPad {n : ℕ} (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (AuthGMWSubSpec n) α) : Prop :=
  ∀ (cap : ℕ → ℕ) (C : Finset (Fin n)) (sub : AuthGMWSubState n cap κ C),
    ∀ y ∈ (runSubs cap κ C prog sub).support, SamePadReqs κ C sub y.2

section Combinators

variable {n κ : ℕ} {α β : Type}

/-- Pure programs preserve opening-pad requests. -/
theorem preservesPad_pure (a : α) : PreservesPad (n := n) κ (pure a) := by
  intro cap C sub y hy
  rw [runSubs_pure] at hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
  exact .refl sub

/-- `PreservesPad` is closed under monadic bind. -/
theorem preservesPad_bind {p : ProbOracleComp (AuthGMWSubSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) β}
    (hp : PreservesPad κ p) (hk : ∀ a, PreservesPad κ (k a)) :
    PreservesPad κ (p >>= k) := by
  intro cap C sub y hy
  rw [runSubs_bind] at hy
  obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  exact (hp cap C sub z hz).trans (hk z.1 cap C z.2 y hy)

/-- Pure probabilistic sampling preserves opening-pad requests. -/
theorem preservesPad_sample (p : ProbComp α) :
    PreservesPad (n := n) κ (ProbOracleComp.sample p) := by
  intro cap C sub y hy
  rw [runSubs_sample] at hy
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact .refl sub

/-- `PreservesPad` is closed under `if`. -/
theorem preservesPad_ite {P : Prop} [Decidable P]
    {t e : ProbOracleComp (AuthGMWSubSpec n) α}
    (ht : P → PreservesPad κ t) (he : ¬P → PreservesPad κ e) :
    PreservesPad κ (if P then t else e) := by
  split_ifs with h
  · exact ht h
  · exact he h

/-- `PreservesPad` is closed under dependent `if`. -/
theorem preservesPad_dite {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (AuthGMWSubSpec n) α}
    {e : ¬P → ProbOracleComp (AuthGMWSubSpec n) α}
    (ht : ∀ h, PreservesPad κ (t h)) (he : ∀ h, PreservesPad κ (e h)) :
    PreservesPad κ (if h : P then t h else e h) := by
  split_ifs with h
  · exact ht h
  · exact he h

/-- `PreservesPad` is closed under `List.foldlM`. -/
theorem preservesPad_foldlM (xs : List β) (f : α → β → ProbOracleComp (AuthGMWSubSpec n) α)
    (init : α) (hf : ∀ a b, PreservesPad κ (f a b)) :
    PreservesPad κ (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => exact preservesPad_pure init
  | cons b xs ih =>
    rw [List.foldlM_cons]
    exact preservesPad_bind (hf init b) fun a => ih a

/-- `PreservesPad` is closed under `authGMWForPeers`. -/
theorem preservesPad_forPeers (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit)
    (hf : ∀ j h, PreservesPad κ (f j h)) : PreservesPad κ (authGMWForPeers i f) :=
  preservesPad_foldlM _ _ () fun _ j => preservesPad_dite (hf j) fun _ => preservesPad_pure ()

/-- Calls to slot `0` (`fMultiHCom`) preserve opening-pad requests. -/
theorem preservesPad_queryMH (i : Fin n) (x : MultiHComInput n) :
    PreservesPad κ (authGMWQueryMH i x) := by
  intro cap C sub y hy
  have hq : runSubs cap κ C (authGMWQueryMH i x) sub = _ := runSubs_query cap κ C 0 i x sub
  rw [hq] at hy
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  intro e
  dsimp only
  have hp : pairState (Function.update sub 0 z.2) e = pairState sub e :=
    pairState_update_zero sub z.2 e
  rw [hp]
  exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- `authGMWCollectPeerMultiOpen` preserves opening-pad requests. -/
theorem preservesPad_collectPeerMultiOpen (i : Fin n) (ids : List ℕ) :
    PreservesPad κ (authGMWCollectPeerMultiOpen i ids) :=
  preservesPad_foldlM _ _ _ fun _ _ =>
    preservesPad_ite (fun _ => preservesPad_bind (preservesPad_queryMH _ _)
      fun _ => preservesPad_pure _) (fun _ => preservesPad_pure _)

/-- A pairwise call satisfying `NoPadInput` preserves opening-pad requests. -/
theorem preservesPad_queryPair (i j : Fin n) (hne : i ≠ j) {x : HComMulInput}
    (hx : NoPadInput κ x) : PreservesPad κ (authGMWQueryPair i j hne x) := by
  intro cap C sub y hy
  by_cases hi : i ∈ C
  · have hq : runSubs cap κ C (authGMWQueryPair i j hne x) sub = PMF.pure (none, sub) := by
      refine (runSubs_query cap κ C (findPair i j hne).succ i x sub).trans ?_
      refine (congrArg (PMF.map _) ((closeEval_corruptRouter_inl C
        (authGMWSubFamily n cap (findPair i j hne).succ κ C) i x (sub _)).trans
          (ite_eq_left hi))).trans ?_
      exact (PMF.pure_map _ _).trans
        (congrArg (fun s => PMF.pure (none, s)) (Function.update_eq_self _ _))
    rw [hq] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact .refl sub
  · have hq := runSubs_queryPair_honest cap κ C hne hi x sub
    dsimp only at hq
    rw [hq] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    refine samePadReqs_update_pair sub (findPair i j hne) _ (hcomMul_stepInput_cap _ _ _) ?_
    intro role rRole w _
    refine hcomMul_stepInput_req_of_ne _ _ _ _ _ fun m sp heq => ?_
    subst heq
    exact .inl (hx w rRole)

/-- `authGMWQueryPairAllPeers` with a `NoPadInput` preserves opening-pad requests. -/
theorem preservesPad_queryPairAllPeers (i : Fin n) {x : HComMulInput} (hx : NoPadInput κ x) :
    PreservesPad κ (authGMWQueryPairAllPeers i x) :=
  preservesPad_forPeers i _ fun j h =>
    preservesPad_bind (preservesPad_queryPair i j h hx) fun _ => preservesPad_pure ()

end Combinators

/-- Any routed adversarial activation of a subroutine session `j` preserves `SamePadReqs` (corrupt
party inputs only touch corrupt roles, and backdoor queries never modify `cap` or `req`). -/
theorem samePadReqs_of_subNet {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (sub : AuthGMWSubState n cap κ C)
    {y : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j) ×
      (authGMWSubFamily n cap j κ C).State}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
      (.inr q)).run (sub j))).support) :
    SamePadReqs κ C sub (Function.update sub j y.2) := by
  cases j using Fin.cases with
  | zero =>
    intro e
    rw [pairState_update_zero]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | succ e =>
    rcases q with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · have hq : Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle
            (.inr (.inl (i, x)))).run (sub e.succ)) =
            PMF.pure (.inl (pairInput e i x (pairState sub e)).1,
              (pairInput e i x (pairState sub e)).2) :=
          (closeEval_corruptRouter_inr_inl_mem C (authGMWSubFamily n cap e.succ κ C) hi x
            (sub e.succ)).trans ((congrArg (PMF.map _)
              (closeEval_pairInput cap κ C e i x (pairState sub e))).trans (PMF.pure_map _ _))
        rw [hq] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        dsimp only [pairInput]
        cases hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
        | none =>
          exact samePadReqs_update_pair sub e (pairState sub e) rfl fun _ _ _ _ => rfl
        | some r =>
          refine samePadReqs_update_pair sub e _ (hcomMul_stepInput_cap r x _) ?_
          intro role rRole w hC
          refine hcomMul_stepInput_req_of_ne r role x _ _ fun _ _ _ => .inr fun hrl => ?_
          subst hrl
          have heq : edgeParty e role = i := pairEmb_of_pairIndex_eq_some hidx
          exact hC (heq.symm ▸ hi)
      · rw [closeEval_corruptRouter_inr_inl_notMem C _ hi] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        rw [Function.update_eq_self]
        exact .refl sub
    · rw [closeEval_corruptRouter_inr_inr] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have hz' : z ∈ ((pairState sub e).stepBackdoor bq).eval.support := by
        rwa [show Machine.closeEval (((authGMWSubFamily n cap e.succ κ C).handle (.inr bq)).run
          (sub e.succ)) = ((pairState sub e).stepBackdoor bq).eval from
            Machine.closeEval_sample _] at hz
      obtain ⟨hc, hr⟩ := hcomMul_stepBackdoor_frame bq (pairState sub e) hz'
      exact samePadReqs_update_pair sub e z.2 hc fun role rRole w _ =>
        congrFun (hr (mpGMWMulId κ w (.pad rRole))) role

/-! ### `PadReqInv` and `startOpenProg` -/

/-- Exact correspondence between honest parties' `openStarted` logs and their opening-pad `reqMul`
entries across all pairwise `fHComMul` sessions, together with the slot capacity
`authGMWPairCap cap κ`. -/
@[expose] def PadReqInv {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (party : Fin n → PartyState n) (sub : AuthGMWSubState n cap κ C) : Prop :=
  ∀ e : Fin (pairCount n),
    (pairState sub e).cap = authGMWPairCap cap κ ∧
    ∀ (role rRole : Fin 2) (w : ℕ), w < cap κ → edgeParty e role ∉ C →
      (((pairState sub e).mulSlots (mpGMWMulId κ w (.pad rRole))).req role).isSome =
        (party (edgeParty e role)).openSt.openStarted.contains (w, edgeParty e rRole)

/-- `PadReqInv` holds initially. -/
theorem PadReqInv.init {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    PadReqInv cap κ C (fun _ => {}) (initSub cap κ C) :=
  fun _ => ⟨rfl, fun _ _ _ _ _ => rfl⟩

/-- `PadReqInv` is preserved whenever `openStarted` and `SamePadReqs` are unchanged. -/
theorem PadReqInv.of_same {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {party party' : Fin n → PartyState n} {sub sub' : AuthGMWSubState n cap κ C}
    (h : PadReqInv cap κ C party sub)
    (hp : ∀ i, (party' i).openSt.openStarted = (party i).openSt.openStarted)
    (hs : SamePadReqs κ C sub sub') : PadReqInv cap κ C party' sub' :=
  fun e => ⟨(hs e).1.trans (h e).1, fun role rRole w hw hC => by
    rw [(hs e).2 role rRole w hC, hp, (h e).2 role rRole w hw hC]⟩

/-- Prepend `(w, r)` to party `i`'s `openStarted` log. -/
@[expose] def markOpenStarted {n : ℕ} (party : Fin n → PartyState n) (i : Fin n) (w : ℕ)
    (r : Fin n) : Fin n → PartyState n :=
  Function.update party i
    { party i with openSt := { (party i).openSt with
        openStarted := (w, r) :: (party i).openSt.openStarted } }

/-- Membership in `openStarted` after `markOpenStarted`. -/
theorem markOpenStarted_contains {n : ℕ} (party : Fin n → PartyState n) (i : Fin n) (w : ℕ)
    (r : Fin n) (i' : Fin n) (w' : ℕ) (r' : Fin n) :
    (markOpenStarted party i w r i').openSt.openStarted.contains (w', r') =
      if i' = i ∧ w' = w ∧ r' = r then true
      else (party i').openSt.openStarted.contains (w', r') := by
  dsimp only [markOpenStarted]
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self, List.contains_cons]
    by_cases hwr : w' = w ∧ r' = r
    · rcases hwr with ⟨rfl, rfl⟩
      simp
    · have hne : (w', r') ≠ (w, r) := fun h => hwr (Prod.mk.inj h)
      simp [hwr, hne]
  · rw [Function.update_of_ne hi, ite_eq_right (fun h => hi h.1)]

/-- Subroutine calls issued when an honest `AuthGMWNetQ.startOpen i w r` fires. -/
@[expose] def startOpenProg {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ) (r : Fin n) :
    ProbOracleComp (AuthGMWSubSpec n) Unit :=
  if hir : i = r then
    authGMWForPeers i fun j h => do
      let rRole := pairRoleOf r j
      let _ ← authGMWQueryPair i j h
        (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))
      pure ()
  else do
    let rRole := pairRoleOf r i
    let _ ← authGMWQueryPair i r hir
      (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))
    pure ()

private theorem runSubs_reqMul_pad {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) {w : ℕ} (hw : w < cap κ) (rRole : Fin 2)
    (sub : AuthGMWSubState n cap κ C)
    (hcap : ∀ e, (pairState sub e).cap = authGMWPairCap cap κ) :
    ∃ sub', runSubs cap κ C (authGMWQueryPair i j hne
        (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) sub =
          PMF.pure (none, sub') ∧
      (∀ e, (pairState sub' e).cap = authGMWPairCap cap κ) ∧
      ∀ (e : Fin (pairCount n)) (role rr : Fin 2) (w' : ℕ),
        (((pairState sub' e).mulSlots (mpGMWMulId κ w' (.pad rr))).req role).isSome =
          if e = findPair i j hne ∧ role = pairRoleOf i j ∧ w' = w ∧ rr = rRole then true
          else (((pairState sub e).mulSlots (mpGMWMulId κ w' (.pad rr))).req role).isSome := by
  let e₀ := findPair i j hne
  let mId := mpGMWMulId κ w (.pad rRole)
  let sp := mpGMWSpecPad κ w rRole
  let s₀ := pairState sub e₀
  let s₁ := (s₀.stepInput (pairRoleOf i j) (.reqMul mId sp)).2
  have hlt : mId < s₀.cap := (hcap e₀).symm ▸ mpGMWMulId_lt hw trivial
  have hsp : sp.inBounds s₀.cap = true := (hcap e₀).symm ▸ mpGMWSpecPad_inBounds hw rRole
  have hfst : (s₀.stepInput (pairRoleOf i j) (.reqMul mId sp)).1 = none := by
    dsimp only [HComMulState.stepInput]
    split_ifs <;> rfl
  refine ⟨Function.update sub e₀.succ s₁, ?_, fun e => ?_, fun e role rr w' => ?_⟩
  · have hq := runSubs_queryPair_honest cap κ C hne hi (.reqMul mId sp) sub
    dsimp only at hq
    exact hq.trans (congrArg (fun o => PMF.pure (o, _)) hfst)
  · rw [pairState_update_succ]
    split_ifs with he
    · exact (hcomMul_stepInput_cap _ _ s₀).trans (hcap e₀)
    · exact hcap e
  · rw [pairState_update_succ]
    by_cases he : e = e₀
    · subst he
      rw [ite_eq_left rfl]
      by_cases hhit : role = pairRoleOf i j ∧ w' = w ∧ rr = rRole
      · rcases hhit with ⟨rfl, rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
        change ((s₁.mulSlots mId).req (pairRoleOf i j)).isSome = true
        cases hnone : (s₀.mulSlots mId).req (pairRoleOf i j) with
        | none =>
          dsimp only [s₁]
          rw [HComMulState.stepInput_reqMul_eq hlt hsp hnone]
          simp [HComMulState.setMul]
        | some sp' =>
          dsimp only [s₁, HComMulState.stepInput]
          simp [hnone]
      · rw [ite_eq_right (fun h => hhit h.2)]
        refine congrArg Option.isSome (hcomMul_stepInput_req_of_ne _ _ _ s₀ _ fun _ _ h => ?_)
        cases h
        by_cases hrl : role = pairRoleOf i j
        · refine .inl fun hm => ?_
          obtain ⟨hw', hrr⟩ := mpGMWMulId_inj (m₁ := .pad rRole) (m₂ := .pad rr) trivial trivial hm
          exact hhit ⟨hrl, hw'.symm, (AuthGMWMulId.pad.inj hrr).symm⟩
        · exact .inr hrl
    · rw [ite_eq_right he, ite_eq_right (fun h => he h.1)]

private theorem eq_findPair_of_edgeParty {n : ℕ} {e : Fin (pairCount n)} {role : Fin 2}
    {i j : Fin n} (hne : i ≠ j) (h1 : edgeParty e role = i) (h2 : edgeParty e (1 - role) = j) :
    e = findPair i j hne ∧ role = pairRoleOf i j := by
  subst h2
  obtain ⟨_, hf, hrl⟩ := findPair_edgeParty h1
  exact ⟨hf.symm, hrl.symm⟩

private theorem runSubs_padFold {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ C) {w : ℕ} (hw : w < cap κ) (xs : List (Fin n))
    (sub : AuthGMWSubState n cap κ C)
    (hcap : ∀ e, (pairState sub e).cap = authGMWPairCap cap κ) :
    ∃ sub', runSubs cap κ C (xs.foldlM (fun _ j =>
        if h : i ≠ j then do
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf i j)))
              (mpGMWSpecPad κ w (pairRoleOf i j)))
          pure ()
        else pure ()) ()) sub = PMF.pure ((), sub') ∧
      (∀ e, (pairState sub' e).cap = authGMWPairCap cap κ) ∧
      ∀ (e : Fin (pairCount n)) (role rr : Fin 2) (w' : ℕ),
        (((pairState sub' e).mulSlots (mpGMWMulId κ w' (.pad rr))).req role).isSome =
          if edgeParty e role = i ∧ edgeParty e (1 - role) ∈ xs ∧ w' = w ∧ rr = role then true
          else (((pairState sub e).mulSlots (mpGMWMulId κ w' (.pad rr))).req role).isSome := by
  induction xs generalizing sub with
  | nil =>
    refine ⟨sub, runSubs_pure _ _ _ () sub, hcap, fun _ _ _ _ => ?_⟩
    simp
  | cons j xs ih =>
    rw [List.foldlM_cons]
    by_cases hne : i ≠ j
    · obtain ⟨sub₁, hq₁, hc₁, hr₁⟩ := runSubs_reqMul_pad hne hi hw (pairRoleOf i j) sub hcap
      obtain ⟨sub₂, hq₂, hc₂, hr₂⟩ := ih sub₁ hc₁
      refine ⟨sub₂, ?_, hc₂, fun e role rr w' => ?_⟩
      · rw [dite_eq_left hne, runSubs_bind, runSubs_bind, hq₁, PMF.pure_bind, runSubs_pure,
          PMF.pure_bind, hq₂]
      · rw [hr₂, hr₁]
        have hiff : (e = findPair i j hne ∧ role = pairRoleOf i j) ↔
            (edgeParty e role = i ∧ edgeParty e (1 - role) = j) := by
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨edgeParty_findPair_self hne, edgeParty_findPair_other hne⟩
          · rintro ⟨h1, h2⟩
            exact eq_findPair_of_edgeParty hne h1 h2
        by_cases hxs : edgeParty e role = i ∧ edgeParty e (1 - role) ∈ xs ∧ w' = w ∧ rr = role
        · simp [hxs]
        · by_cases hj : edgeParty e role = i ∧ edgeParty e (1 - role) = j ∧ w' = w ∧ rr = role
          · obtain ⟨he, hrl⟩ := hiff.mpr ⟨hj.1, hj.2.1⟩
            rw [ite_eq_right hxs, ite_eq_left ⟨he, hrl, hj.2.2.1, hj.2.2.2.trans hrl⟩,
              ite_eq_left ⟨hj.1, List.mem_cons.mpr (.inl hj.2.1), hj.2.2.1, hj.2.2.2⟩]
          · have hno : ¬(e = findPair i j hne ∧ role = pairRoleOf i j ∧ w' = w ∧
                rr = pairRoleOf i j) := fun ⟨he, hrl, hw', hrr⟩ =>
              let ⟨h1, h2⟩ := hiff.mp ⟨he, hrl⟩
              hj ⟨h1, h2, hw', hrr.trans hrl.symm⟩
            have hcons : ¬(edgeParty e role = i ∧ edgeParty e (1 - role) ∈ j :: xs ∧
                w' = w ∧ rr = role) := fun ⟨h1, hm, hw', hrr⟩ => by
              rcases List.mem_cons.mp hm with h2 | h2
              · exact hj ⟨h1, h2, hw', hrr⟩
              · exact hxs ⟨h1, h2, hw', hrr⟩
            rw [ite_eq_right hxs, ite_eq_right hno, ite_eq_right hcons]
    · obtain rfl : i = j := not_ne_iff.mp hne
      obtain ⟨sub₂, hq₂, hc₂, hr₂⟩ := ih sub hcap
      refine ⟨sub₂, ?_, hc₂, fun e role rr w' => ?_⟩
      · rw [dite_eq_right hne, runSubs_bind, runSubs_pure, PMF.pure_bind, hq₂]
      · rw [hr₂]
        have hne' : edgeParty e role = i → edgeParty e (1 - role) ≠ i := fun h1 h2 =>
          edgeParty_ne_other e role (h1.trans h2.symm)
        by_cases h1 : edgeParty e role = i <;> simp [h1, hne']

/-- Running `startOpenProg κ i w r` for an honest party `i ∉ C` and `w < cap κ` is deterministic
and updates `PadReqInv` to `markOpenStarted party i w r`. -/
theorem runSubs_startOpenProg {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {party : Fin n → PartyState n} {sub : AuthGMWSubState n cap κ C}
    (hpad : PadReqInv cap κ C party sub) {i : Fin n} (hi : i ∉ C) {w : ℕ} (hw : w < cap κ)
    (r : Fin n) :
    ∃ sub', runSubs cap κ C (startOpenProg κ i w r) sub = PMF.pure ((), sub') ∧
      PadReqInv cap κ C (markOpenStarted party i w r) sub' := by
  have hcap : ∀ e, (pairState sub e).cap = authGMWPairCap cap κ := fun e => (hpad e).1
  dsimp only [startOpenProg]
  by_cases hir : i = r
  · subst hir
    obtain ⟨sub', hq, hc, hr⟩ := runSubs_padFold hi hw (List.finRange n) sub hcap
    have hq' : runSubs cap κ C (if hir : i = i then
        authGMWForPeers i fun j h => do
          let _ ← authGMWQueryPair i j h
            (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf i j))) (mpGMWSpecPad κ w (pairRoleOf i j)))
          pure ()
        else do
          let _ ← authGMWQueryPair i i hir
            (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf i i))) (mpGMWSpecPad κ w (pairRoleOf i i)))
          pure ()) sub = PMF.pure ((), sub') := by
      rw [dite_eq_left rfl]
      exact hq
    refine ⟨sub', hq', fun e => ⟨hc e, fun role rr w' hw' hC => ?_⟩⟩
    rw [hr, markOpenStarted_contains, (hpad e).2 role rr w' hw' hC]
    have hiff : (edgeParty e role = i ∧ edgeParty e (1 - role) ∈ List.finRange n ∧
          w' = w ∧ rr = role) ↔
        (edgeParty e role = i ∧ w' = w ∧ edgeParty e rr = i) := by
      constructor
      · rintro ⟨h1, _, hw', rfl⟩
        exact ⟨h1, hw', h1⟩
      · rintro ⟨h1, hw', h2⟩
        exact ⟨h1, List.mem_finRange _, hw', edgeParty_inj e (h2.trans h1.symm)⟩
    simp only [hiff]
  · obtain ⟨sub', hq, hc, hr⟩ := runSubs_reqMul_pad hir hi hw (pairRoleOf r i) sub hcap
    refine ⟨sub', ?_, fun e => ⟨hc e, fun role rr w' hw' hC => ?_⟩⟩
    · rw [dite_eq_right hir, runSubs_bind, hq, PMF.pure_bind, runSubs_pure]
    · rw [hr, markOpenStarted_contains, (hpad e).2 role rr w' hw' hC]
      have hiff : (e = findPair i r hir ∧ role = pairRoleOf i r ∧ w' = w ∧ rr = pairRoleOf r i) ↔
          (edgeParty e role = i ∧ w' = w ∧ edgeParty e rr = r) := by
        constructor
        · rintro ⟨rfl, rfl, hw', rfl⟩
          refine ⟨edgeParty_findPair_self hir, hw', ?_⟩
          rw [pairRoleOf_comm hir]
          exact edgeParty_findPair_other hir
        · rintro ⟨h1, hw', h2⟩
          have hrr : rr = 1 - role := by
            have hne : rr ≠ role := fun h => hir (h1.symm.trans (h ▸ h2))
            fin_cases role <;> fin_cases rr <;> first | rfl | exact absurd rfl hne
          obtain ⟨he, hrl⟩ := eq_findPair_of_edgeParty hir h1 (hrr ▸ h2)
          exact ⟨he, hrl, hw', by rw [hrr, hrl, pairRoleOf_comm hir]⟩
      simp only [hiff]

/-- For every `n ≥ 2` and every `i, r : Fin n`, `openProbe? i r` returns a pairwise session whose
`iRole` is `i` and whose `rRole` is `r`. -/
theorem exists_openProbe {n : ℕ} (hn : 2 ≤ n) (i r : Fin n) :
    ∃ pr : OpenProbe n, openProbe? i r = some pr ∧
      edgeParty pr.edge pr.iRole = i ∧ edgeParty pr.edge pr.rRole = r := by
  dsimp only [openProbe?]
  by_cases hir : i ≠ r
  · refine ⟨_, dite_eq_left hir, edgeParty_findPair_self hir, ?_⟩
    rw [pairRoleOf_comm hir]
    exact edgeParty_findPair_other hir
  · obtain rfl : i = r := not_ne_iff.mp hir
    rw [dite_eq_right hir]
    by_cases h0 : 0 < i.val
    · rw [dite_eq_left h0]
      have hne : i ≠ ⟨0, Nat.lt_trans h0 i.isLt⟩ := fun h =>
        Nat.ne_of_gt h0 (congrArg Fin.val h)
      exact ⟨_, rfl, edgeParty_findPair_self hne, edgeParty_findPair_self hne⟩
    · have h1 : 1 < n := hn
      rw [dite_eq_right h0, dite_eq_left h1]
      have hne : i ≠ ⟨1, h1⟩ := fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      exact ⟨_, rfl, edgeParty_findPair_self hne, edgeParty_findPair_self hne⟩

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
