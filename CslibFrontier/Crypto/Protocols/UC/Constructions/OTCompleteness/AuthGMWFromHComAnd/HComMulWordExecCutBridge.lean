/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordRealize
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# State-Invariant and Reply-Cap Bridge for `HComMulWordExecCut`

Provides the `cap`-independent trace/state-invariant `RepliesFitOn` certificates for both
`(fHComMulWord cap).toProtocol` and `hComMulWordProtocol cap` used by `HComMulWordExecCut` and
downstream `fHComMulWord` execution-cut modules (#1212, #10521).

## Scope and model boundary

* **Model:** Two-party, static-corruption, pull-based, uniform strict-PPT word-port UC over
  ideal `(fHComAndWord, fMulOTWord)` with no computational hardness assumption and no claimed
  equivalence to interactive Turing machine UC [Canetti2020].

## Main results

* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_fHComMulWord_empty`: `cap`-independent
  `RepliesFitOn` certificate for `(fHComMulWord cap).toProtocol` along any cost-bounded program.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_hComMulWordProtocol_empty`: `cap`-independent
  `RepliesFitOn` certificate for `hComMulWordProtocol cap`, transferred from `hComMulProtocol cap`
  via `RepliesFitOn.of_eval_run_eq` and `eval_exec_hComMulWordProtocol_eq`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4–5.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing Turing.MultiTapeTM

/-! ### 1. Trace-cost equivalence and `fHComMul` state invariant -/

private abbrev HComMulProtoQ : Type :=
  (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulBackdoor

private abbrev HComMulProtoSpec : HComMulProtoQ → Type :=
  protocolSpec 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (RoutedNetR HComMulOutput HComMulBackR)

open scoped Classical in
private noncomputable def replayTraceEnv (C : Finset (Fin 2)) :
    List (Σ q : HComMulProtoQ, HComMulProtoSpec q) → ProbOracleComp HComMulProtoSpec Bool
  | [] => pure true
  | ⟨.inl (i, x), r⟩ :: rest =>
    if i ∈ C then (if r = none then replayTraceEnv C rest else pure false)
    else ProbOracleComp.query (.inl (i, x)) >>= fun r' =>
      if r' = r then replayTraceEnv C rest else pure false
  | ⟨.inr nq, r⟩ :: rest =>
    ProbOracleComp.query (.inr nq) >>= fun r' =>
      if r' = r then replayTraceEnv C rest else pure false

private def traceCost (tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)) : ℕ :=
  (tr.map fun x =>
    ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request x.1).length + 1).sum

private inductive ReachesTrace
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) :
    (corruptRouter C (P κ C)).State →
      List (Σ q : HComMulProtoQ, HComMulProtoSpec q) →
      (corruptRouter C (P κ C)).State → Prop
  | refl (s : (corruptRouter C (P κ C)).State) : ReachesTrace P C κ s [] s
  | step {s₁ s₂ s₃ : (corruptRouter C (P κ C)).State}
      {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
      (q : HComMulProtoQ) (r : HComMulProtoSpec q)
      (hq : (r, s₂) ∈ (Machine.closeEval (((corruptRouter C (P κ C)).handle q).run s₁)).support)
      (hrest : ReachesTrace P C κ s₂ tr s₃) :
      ReachesTrace P C κ s₁ (⟨q, r⟩ :: tr) s₃

private theorem ReachesTrace.snoc
    {P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR}
    {C : Finset (Fin 2)} {κ : ℕ} {s₁ s₂ s₃ : (corruptRouter C (P κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (h1 : ReachesTrace P C κ s₁ tr s₂) (q : HComMulProtoQ) (r : HComMulProtoSpec q)
    (h2 : (r, s₃) ∈ (Machine.closeEval (((corruptRouter C (P κ C)).handle q).run s₂)).support) :
    ReachesTrace P C κ s₁ (tr ++ [⟨q, r⟩]) s₃ := by
  induction h1 with
  | refl _ => exact .step q r h2 (.refl _)
  | step q' r' hq' _ ih => exact .step q' r' hq' (ih h2)

private theorem ReachesTrace.snoc_inv
    {P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR}
    {C : Finset (Fin 2)} {κ : ℕ} {s₀ s₂ : (corruptRouter C (P κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    {q : HComMulProtoQ} {r : HComMulProtoSpec q}
    (h : ReachesTrace P C κ s₀ (tr ++ [⟨q, r⟩]) s₂) :
    ∃ s₁, ReachesTrace P C κ s₀ tr s₁ ∧
      (r, s₂) ∈ (Machine.closeEval (((corruptRouter C (P κ C)).handle q).run s₁)).support := by
  induction tr generalizing s₀ with
  | nil =>
    cases h with
    | step _ _ hq hrest =>
      cases hrest
      exact ⟨s₀, .refl s₀, hq⟩
  | cons hd tl ih =>
    cases h with
    | step q' r' hq hrest =>
      obtain ⟨s₁, h1, h2⟩ := ih hrest
      exact ⟨s₁, .step q' r' hq h1, h2⟩

private theorem closeEval_execMachine_dummy_handle_inr
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) (nq : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (st : (execMachine P (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR)) κ C).State) :
    Machine.closeEval
        (((execMachine P (dummyAdversary 2 _ _) κ C).handle (.inr nq)).run st) =
      (Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr nq)).run st.2)).map
        fun p => (p.1, ((st.1, p.2) : (execMachine P (dummyAdversary 2
          (RoutedNetQ 2 HComMulInput HComMulBackdoor)
          (RoutedNetR HComMulOutput HComMulBackR)) κ C).State)) := by
  refine (congrArg Machine.closeEval
    (execMachine_handle_inr P (dummyAdversary 2 _ _) κ C nq st)).trans ?_
  uc_norm [Machine.closeEval_map, closeEval_runFrom_liftNet, dummyAdversary, Machine.id,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    _root_.PMF.bind_pure]

private theorem not_mem_runFrom_pure_false {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (st stF : M.State)
    (h : (true, stF) ∈ (Machine.closeEval (M.runFrom (pure false) st)).support) : False := by
  rw [Machine.runFrom_pure, Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff] at h
  exact absurd (congrArg Prod.fst h) (fun h' => by cases h')

private theorem exec_replayTraceEnv_runFrom
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) {s₀ s₁ : (corruptRouter C (P κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (htr : ReachesTrace P C κ s₀ tr s₁) :
    ∀ st₀ : (execMachine P (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR)) κ C).State,
      st₀.2 = s₀ →
      ∃ stF : (execMachine P (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
        (RoutedNetR HComMulOutput HComMulBackR)) κ C).State,
        stF.2 = s₁ ∧ (true, stF) ∈ (Machine.closeEval ((execMachine P
          (dummyAdversary 2 _ _) κ C).runFrom (replayTraceEnv C tr) st₀)).support := by
  induction htr with
  | refl s =>
    intro st₀ hst₀
    refine ⟨st₀, hst₀, ?_⟩
    dsimp only [replayTraceEnv]
    rw [Machine.runFrom_pure, Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff]
  | @step s₁ s₂ s₃ tl q r hq hrest ih =>
    intro st₀ hst₀
    subst hst₀
    rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i ∈ C
      · have hq0 : (r, s₂) = (none, st₀.2) := by
          rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, Machine.closeEval_pure,
            _root_.PMF.mem_support_pure_iff] at hq
          exact hq
        obtain ⟨rfl, rfl⟩ := hq0
        obtain ⟨stF, hF, hsupp⟩ := ih st₀ rfl
        exact ⟨stF, hF, by simpa only [replayTraceEnv, hi, ↓reduceIte] using hsupp⟩
      · have hq' : (r, s₂) ∈
            (Machine.closeEval (((P κ C).handle (.inl (i, x))).run st₀.2)).support := by
          rwa [corruptRouter_handle_inl_of_notMem C _ hi] at hq
        obtain ⟨stF, hF, hsupp⟩ := ih (st₀.1, s₂) rfl
        refine ⟨stF, hF, ?_⟩
        simp only [replayTraceEnv, hi, ↓reduceIte]
        rw [Machine.runFrom_bind, Machine.closeEval_bind, _root_.PMF.mem_support_bind_iff]
        refine ⟨(r, (st₀.1, s₂)), ?_, by simpa only [↓reduceIte] using hsupp⟩
        rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem P _ κ C hi,
          Machine.closeEval_map, _root_.PMF.mem_support_map_iff]
        exact ⟨(r, s₂), hq', rfl⟩
    · obtain ⟨stF, hF, hsupp⟩ := ih (st₀.1, s₂) rfl
      refine ⟨stF, hF, ?_⟩
      simp only [replayTraceEnv]
      rw [Machine.runFrom_bind, Machine.closeEval_bind, _root_.PMF.mem_support_bind_iff]
      refine ⟨(r, (st₀.1, s₂)), ?_, by simpa only [↓reduceIte] using hsupp⟩
      rw [Machine.runFrom_query]
      exact (congrArg (fun p => (r, (st₀.1, s₂)) ∈ p.support)
        (closeEval_execMachine_dummy_handle_inr P C κ nq st₀)).mpr
        ((_root_.PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s₂), hq, rfl⟩)

private theorem exec_replayTraceEnv_of_reaches
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) {s₀ s₁ : (corruptRouter C (P κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (hs₀ : s₀ ∈ (corruptRouter C (P κ C)).init.eval.support)
    (htr : ReachesTrace P C κ s₀ tr s₁) :
    true ∈ ((exec P (dummyAdversary 2 _ _) C
      (fun _ _ => replayTraceEnv C tr) κ []).eval).support := by
  let A := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (RoutedNetR HComMulOutput HComMulBackR)
  let u₀ : (A κ C).State := ()
  let x : (A κ C).State × (P κ C).State := (u₀, s₀)
  have hsP : s₀ ∈ (P κ C).init.eval.support := hs₀
  obtain ⟨stF, _, hsupp⟩ := exec_replayTraceEnv_runFrom P C κ htr (u₀, s₀) rfl
  simp only [exec]
  rw [Machine.eval_run_eq_bind_closeEval, _root_.PMF.mem_support_bind_iff]
  refine ⟨x, ?_, (_root_.PMF.mem_support_map_iff _ _ _).mpr ⟨(true, stF), hsupp, rfl⟩⟩
  change x ∈ ((P κ C).init >>= fun sP =>
    (A κ C).init >>= fun sA => pure (sA, sP)).eval.support
  rw [ProbComp.eval_bind, _root_.PMF.mem_support_bind_iff]
  refine ⟨s₀, hsP, ?_⟩
  rw [ProbComp.eval_bind, _root_.PMF.mem_support_bind_iff]
  refine ⟨u₀, ?_, ?_⟩
  · rw [show (A κ C).init = pure u₀ from rfl, ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff]
  · rw [ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff]

private theorem reaches_of_replayTraceEnv_runFrom
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) (tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q))
    (st stF : (execMachine P (dummyAdversary 2 _ _) κ C).State)
    (hsupp : (true, stF) ∈ (Machine.closeEval ((execMachine P
      (dummyAdversary 2 _ _) κ C).runFrom (replayTraceEnv C tr) st)).support) :
    ∃ s', ReachesTrace P C κ st.2 tr s' := by
  induction tr generalizing st with
  | nil => exact ⟨st.2, .refl st.2⟩
  | cons hd tl ih =>
    rcases hd with ⟨⟨i, x⟩ | nq, r⟩
    · by_cases hi : i ∈ C
      · simp only [replayTraceEnv, hi, ↓reduceIte] at hsupp
        split_ifs at hsupp with hr
        · subst hr
          obtain ⟨s', hs'⟩ := ih st hsupp
          have h0 : (none, st.2) ∈ (Machine.closeEval
              (((corruptRouter C (P κ C)).handle (.inl (i, x))).run st.2)).support := by
            rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, Machine.closeEval_pure,
              _root_.PMF.mem_support_pure_iff]
          exact ⟨s', .step (.inl (i, x)) none h0 hs'⟩
        · exact absurd hsupp (not_mem_runFrom_pure_false _ _ _)
      · simp only [replayTraceEnv, hi, ↓reduceIte] at hsupp
        rw [Machine.runFrom_bind, Machine.closeEval_bind, _root_.PMF.mem_support_bind_iff] at hsupp
        obtain ⟨⟨r', stMid⟩, hq, hcont⟩ := hsupp
        rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem P _ κ C hi,
          Machine.closeEval_map, _root_.PMF.mem_support_map_iff] at hq
        obtain ⟨⟨r'', sMid⟩, hq', hreq⟩ := hq
        have hr'' : r'' = r' := congrArg Prod.fst hreq
        have hsMid : sMid = stMid.2 := congrArg (fun p => p.2.2) hreq
        subst hr'' hsMid
        split_ifs at hcont with hr
        · subst hr
          obtain ⟨s', hs'⟩ := ih stMid hcont
          have hq'' : (r'', stMid.2) ∈ (Machine.closeEval
              (((corruptRouter C (P κ C)).handle (.inl (i, x))).run st.2)).support := by
            rwa [corruptRouter_handle_inl_of_notMem C _ hi]
          exact ⟨s', .step (.inl (i, x)) r'' hq'' hs'⟩
        · exact absurd hcont (not_mem_runFrom_pure_false _ _ _)
    · simp only [replayTraceEnv] at hsupp
      rw [Machine.runFrom_bind, Machine.closeEval_bind, _root_.PMF.mem_support_bind_iff] at hsupp
      obtain ⟨⟨r', stMid⟩, hq, hcont⟩ := hsupp
      rw [Machine.runFrom_query] at hq
      have hqMap := (congrArg (fun p => (r', stMid) ∈ p.support)
        (closeEval_execMachine_dummy_handle_inr P C κ nq st)).mp hq
      obtain ⟨⟨r'', sMid⟩, hq', hreq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hqMap
      have hr'' : r'' = r' := congrArg Prod.fst hreq
      have hsMid : sMid = stMid.2 := congrArg (fun p => p.2.2) hreq
      subst hr'' hsMid
      split_ifs at hcont with hr
      · subst hr
        obtain ⟨s', hs'⟩ := ih stMid hcont
        exact ⟨s', .step (.inr nq) r'' hq' hs'⟩
      · exact absurd hcont (not_mem_runFrom_pure_false _ _ _)

private theorem reaches_of_exec_replayTraceEnv
    (P : Protocol 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
    (C : Finset (Fin 2)) (κ : ℕ) {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (h : true ∈ ((exec P (dummyAdversary 2 _ _) C
      (fun _ _ => replayTraceEnv C tr) κ []).eval).support) :
    ∃ s₀ ∈ (corruptRouter C (P κ C)).init.eval.support, ∃ s₁, ReachesTrace P C κ s₀ tr s₁ := by
  simp only [exec] at h
  rw [Machine.eval_run_eq_bind_closeEval, _root_.PMF.mem_support_bind_iff] at h
  obtain ⟨st₀, hst₀, hrun⟩ := h
  rw [_root_.PMF.mem_support_map_iff] at hrun
  obtain ⟨⟨b, stEnd⟩, hrun, hb⟩ := hrun
  dsimp only at hb
  subst hb
  obtain ⟨s₁, hs₁⟩ := reaches_of_replayTraceEnv_runFrom P C κ tr st₀ stEnd hrun
  exact ⟨st₀.2, (mem_support_execMachine_init hst₀).2, s₁, hs₁⟩

private theorem reachesTrace_fHComMul_of_fHComMulWord (cap : ℕ → ℕ)
    (C : Finset (Fin 2)) (κ : ℕ)
    {s₀ s₁ : (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (hs₀ : s₀ ∈ (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).init.eval.support)
    (htr : ReachesTrace (fHComMulWord cap).toProtocol C κ s₀ tr s₁) :
    ∃ s₀' ∈ (corruptRouter C ((fHComMul cap).toProtocol κ C)).init.eval.support,
      ∃ s₁', ReachesTrace (fHComMul cap).toProtocol C κ s₀' tr s₁' := by
  have h1 := exec_replayTraceEnv_of_reaches (fHComMulWord cap).toProtocol C κ hs₀ htr
  rw [eval_exec_fHComMulWord_eq] at h1
  exact reaches_of_exec_replayTraceEnv (fHComMul cap).toProtocol C κ h1

private def MulStateInv (M : ℕ) (s : HComMulState) : Prop :=
  (∀ mId (i : Fin 2) sp, (s.mulSlots mId).req i = some sp → (encMulSpec sp).length ≤ M) ∧
  (∀ (j : Fin 2) idD idA idB,
    (s.hcomAnd.andSlots j idD = .pending idA idB ∨
     s.hcomAnd.andSlots j idD = .verified idA idB) →
    (encNat idA).length + (encNat idB).length ≤ M)

private theorem mulStateInv_mono {M N : ℕ} {s : HComMulState} (h : M ≤ N)
    (hinv : MulStateInv M s) : MulStateInv N s :=
  ⟨fun m j sp hm => (hinv.1 m j sp hm).trans h,
   fun j idD idA idB ha => (hinv.2 j idD idA idB ha).trans h⟩

private theorem mulStateInv_setMul_of_req_eq {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) {mId : ℕ} {slot : MulSlot}
    (hreq : slot.req = (s.mulSlots mId).req) :
    MulStateInv M (s.setMul mId slot) := by
  refine ⟨fun m j sp h => hinv.1 m j sp ?_, hinv.2⟩
  dsimp only [HComMulState.setMul] at h
  rcases eq_or_ne m mId with rfl | hm
  · update_simp at h
    rwa [hreq] at h
  · update_simp at h
    exact h

private theorem mulStateInv_setMul_req {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    {mId : ℕ} {i : Fin 2} {sp : MulSpec} (hsp : (encMulSpec sp).length ≤ M) :
    MulStateInv M (s.setMul mId
      { s.mulSlots mId with req := Function.update (s.mulSlots mId).req i (some sp) }) := by
  refine ⟨fun m j sp' h => ?_, hinv.2⟩
  dsimp only [HComMulState.setMul] at h
  rcases eq_or_ne m mId with rfl | hm
  · update_simp at h
    dsimp only at h
    rcases eq_or_ne j i with rfl | hj
    · update_simp at h
      cases h
      exact hsp
    · update_simp at h
      exact hinv.1 m j sp' h
  · update_simp at h
    exact hinv.1 m j sp' h

private theorem mulStateInv_setAnd {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    {sender : Fin 2} {idD : ℕ} {st : AndSlotState}
    (hst : ∀ idA idB, st = .pending idA idB ∨ st = .verified idA idB →
      (encNat idA).length + (encNat idB).length ≤ M) :
    MulStateInv M { s with hcomAnd := s.hcomAnd.setAnd sender idD st } := by
  refine ⟨hinv.1, fun j idD' idA idB h => ?_⟩
  dsimp only [HComAndState.setAnd] at h
  rcases eq_or_ne j sender with rfl | hj
  · rw [show Function.update s.hcomAnd.andSlots j
        (Function.update (s.hcomAnd.andSlots j) idD st) j =
        Function.update (s.hcomAnd.andSlots j) idD st from by update_simp] at h
    rcases eq_or_ne idD' idD with rfl | hd
    · update_simp at h
      exact hst idA idB h
    · update_simp at h
      exact hinv.2 j idD' idA idB h
  · rw [show Function.update s.hcomAnd.andSlots sender
        (Function.update (s.hcomAnd.andSlots sender) idD st) j =
        s.hcomAnd.andSlots j from by update_simp] at h
    exact hinv.2 j idD' idA idB h

private theorem eq_ack_inv_of_pure {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    {r : HComMulBackR} {s' : HComMulState}
    (hr : (r, s') ∈ (ProbComp.eval (pure (.ack, s))).support) :
    r = .ack ∧ MulStateInv M s' := by
  rw [ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, hinv⟩

private theorem length_hcomMulPartyReply_le (o : Option HComMulOutput) :
    (hcomMulPartyPort.reply o).length ≤
      64 * (match o with
        | some (.committed id) => (encNat id).length
        | some (.openedLin ids _) => (encList encNat ids).length
        | some (.andVerified _ idA idB idD) =>
          (encNat idA).length + (encNat idB).length + (encNat idD).length
        | some (.mulShare mId _) => (encNat mId).length
        | _ => 0) + 128 := by
  rcases o with _ | val
  · exact le_trans (by decide : (hcomMulPartyPort.reply none).length ≤ 128) (by omega)
  · cases val with
    | aborted =>
      exact le_trans (by decide : (hcomMulPartyPort.reply (some .aborted)).length ≤ 128)
        (by omega)
    | andVerified j idA idB idD =>
      have hj : (encFinEnum (Fin 2) j).length ≤ 2 := by fin_cases j <;> decide
      change (encSilentOption encHComMulOutput (some (.andVerified j idA idB idD))).length ≤ _
      rw [encSilentOption_some, encHComMulOutput_apply]
      enc_len [encHComMulOutput_toSum, encHComMulOutputPayload]
    | committed _ | openedLin _ _ | mulShare _ _ =>
      change (encSilentOption encHComMulOutput (some _)).length ≤ _
      rw [encSilentOption_some, encHComMulOutput_apply]
      enc_len [encHComMulOutput_toSum, encHComMulOutputPayload]

private theorem length_hcomMulBackReply_le (r : HComMulBackR) :
    (hcomMulBackPort.reply r).length ≤
      32 * (match r with
        | .hcomAnd (some (.committed id)) => 2 * (encNat id).length
        | .hcomAnd (some (.openedLin ids _)) => 2 * (encList encNat ids).length
        | .hcomAnd (some (.andVerified _ idA idB idD)) =>
          2 * ((encNat idA).length + (encNat idB).length + (encNat idD).length)
        | .mulStatus req _ _ _ =>
          (encSilentOption encMulSpec (req 0)).length + (encSilentOption encMulSpec (req 1)).length
        | _ => 0) + 256 := by
  cases r with
  | ack => exact le_trans (by decide : (hcomMulBackPort.reply .ack).length ≤ 256) (by omega)
  | hcomAnd o =>
    rcases o with _ | val
    · exact le_trans (by decide : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 256) (by omega)
    · cases val with
      | aborted =>
        exact le_trans (by decide : (hcomMulBackPort.reply (.hcomAnd (some .aborted))).length ≤ 256)
          (by omega)
      | andVerified j _ _ _ =>
        have hj : (encFinEnum (Fin 2) j).length ≤ 2 := by fin_cases j <;> decide
        change (encHComMulBackR _).length ≤ _
        enc_len [encHComMulBackR_apply, encHComMulBackR_toSum, encHComMulBackRPayload,
          encHComAndOutput_apply, encHComAndOutput_toSum, encHComAndOutputPayload]
      | committed _ | openedLin _ _ =>
        change (encHComMulBackR _).length ≤ _
        enc_len [encHComMulBackR_apply, encHComMulBackR_toSum, encHComMulBackRPayload,
          encHComAndOutput_apply, encHComAndOutput_toSum, encHComAndOutputPayload]
  | mulStatus req _ del ab =>
    have hreq : (encMulReq req).length ≤
        2 * (encSilentOption encMulSpec (req 0)).length +
          (encSilentOption encMulSpec (req 1)).length + 1 := by
      change (encProd (encSilentOption encMulSpec) (encSilentOption encMulSpec)
        (req 0, req 1)).length ≤ _
      enc_len
    have hd : (encBitString 2 del).length = 2 := by simp [encBitString_apply]
    have ha : (encBitString 2 ab).length = 2 := by simp [encBitString_apply]
    change (encHComMulBackR _).length ≤ _
    enc_len [encHComMulBackR_apply, encHComMulBackR_toSum, encHComMulBackRPayload]

private theorem encNat_le_hcomMulPartyQuery {i : Fin 2} {x : HComMulInput} {n : ℕ}
    (hx : x = .queryCommit n ∨ x = .queryMul n) :
    (encNat n).length ≤ (hcomMulPartyPort.query (i, x)).length := by
  rcases hx with rfl | rfl <;>
    · change (encNat n).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]

private theorem stepInput_reply_le (i : Fin 2) (x : HComMulInput) (s : HComMulState) :
    (hcomMulPartyPort.reply (s.stepInput i x).1).length ≤
      64 * (hcomMulPartyPort.query (i, x)).length + 128 := by
  have hNone : (hcomMulPartyPort.reply none).length ≤ 128 := by decide
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepInput, HComState.stepSender]
    split_ifs <;> simp only [Option.map_none] <;> exact hNone.trans (by omega)
  | proveAnd _ _ _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split_ifs <;> simp only [Option.map_none] <;> exact hNone.trans (by omega)
  | reqMul _ _ =>
    dsimp only [HComMulState.stepInput]
    split_ifs <;> exact hNone.trans (by omega)
  | queryCommit id =>
    have hq := encNat_le_hcomMulPartyQuery (i := i) (.inl (rfl : HComMulInput.queryCommit id = _))
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepInput, HComState.stepReceiver]
    split_ifs <;> simp only [Option.map_some, Option.map_none, HComOutput.toAnd,
      HComAndOutput.toMul] <;> exact (length_hcomMulPartyReply_le _).trans (by dsimp only; omega)
  | queryOpen ids =>
    have hq : (encList encNat ids).length ≤
        (hcomMulPartyPort.query (i, .queryOpen ids)).length := by
      change (encList encNat ids).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepInput, HComState.stepReceiver]
    split_ifs
    all_goals cases (s.hcomAnd.hcom.bank (1 - i)).opened ids
    all_goals simp only [Option.map_some, Option.map_none, HComOutput.toAnd, HComAndOutput.toMul]
    all_goals exact (length_hcomMulPartyReply_le _).trans (by dsimp only; omega)
  | queryAnd idA idB idD =>
    have hq : (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
        (hcomMulPartyPort.query (i, .queryAnd idA idB idD)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split_ifs <;> try exact hNone.trans (by omega)
    all_goals cases s.hcomAnd.andSlots (1 - i) idD
    all_goals try (dsimp only; split_ifs)
    all_goals simp only [Option.map_some, Option.map_none, HComAndOutput.toMul]
    all_goals exact (length_hcomMulPartyReply_le _).trans (by dsimp only; omega)
  | queryMul mId =>
    have hq := encNat_le_hcomMulPartyQuery (i := i) (.inr (rfl : HComMulInput.queryMul mId = _))
    dsimp only [HComMulState.stepInput]
    split_ifs
    all_goals cases (s.mulSlots mId).shares
    all_goals exact (length_hcomMulPartyReply_le _).trans (by dsimp only; omega)

private theorem mulStateInv_stepInput_state {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    (i : Fin 2) (x : HComMulInput) :
    MulStateInv (M + (hcomMulPartyPort.query (i, x)).length + 1) (s.stepInput i x).2 := by
  have hweak := mulStateInv_mono
    (Nat.le_succ_of_le (Nat.le_add_right M (hcomMulPartyPort.query (i, x)).length)) hinv
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepInput, HComState.stepSender]
    split_ifs <;> exact ⟨hweak.1, hweak.2⟩
  | queryCommit _ | queryOpen _ =>
    dsimp only [HComMulState.stepInput]
    split_ifs <;> exact ⟨hweak.1, hweak.2⟩
  | proveAnd idA idB idD =>
    have hq : (encNat idA).length + (encNat idB).length ≤
        (hcomMulPartyPort.query (i, .proveAnd idA idB idD)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split_ifs
    · refine mulStateInv_setAnd hweak fun a b h => ?_
      rcases h with h | h <;> cases h
      exact hq.trans (by omega)
    · exact hweak
  | queryAnd _ _ _ =>
    dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
    split_ifs
    · cases s.hcomAnd.andSlots (1 - i) _ <;>
        simp only [apply_ite Prod.snd, ite_self] <;> exact hweak
    · cases s.hcomAnd.andSlots (1 - i) _ <;>
        simp only [apply_ite Prod.snd, ite_self] <;> exact hweak
    · exact hweak
  | reqMul mId sp =>
    have hq : (encMulSpec sp).length ≤ (hcomMulPartyPort.query (i, .reqMul mId sp)).length := by
      change (encMulSpec sp).length ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput _).length
      enc_len [encHComMulInput_apply, encHComMulInput_toSum, encHComMulInputPayload]
    dsimp only [HComMulState.stepInput]
    split_ifs
    · exact mulStateInv_setMul_req hweak (hq.trans (by omega))
    · exact hweak
  | queryMul mId =>
    dsimp only [HComMulState.stepInput]
    split_ifs
    · cases (s.mulSlots mId).shares <;> exact hweak
    · cases (s.mulSlots mId).shares <;> exact hweak
    all_goals exact hweak

private theorem hcom2Backdoor_payload_le {b : HCom2Backdoor} {n : ℕ}
    (h : (∃ id, b.cmd = .queryCommit id ∧ n = (encNat id).length) ∨
      (∃ ids, b.cmd = .queryOpen ids ∧ n = (encList encNat ids).length)) :
    n ≤ (hcomMulBackPort.query (.hcomAnd (.hcom b))).length := by
  rcases h with ⟨id, hcmd, rfl⟩ | ⟨ids, hcmd, rfl⟩ <;>
    · change _ ≤ (encHComMulBackdoor _).length
      enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum, encHComMulBackdoorPayload,
        encHComAndBackdoor_apply, encHComAndBackdoor_toSum, encHComAndBackdoorPayload,
        encHCom2Backdoor_apply, encHCom2BackdoorFields, hcmd,
        encHComBackdoor_apply, encHComBackdoor_toSum, encHComBackdoorPayload]

private theorem mulStateInv_stepBackdoor_hcom {M : ℕ} {s : HComMulState} (b : HCom2Backdoor) :
    (hcomMulBackPort.reply (.hcomAnd (s.hcomAnd.stepBackdoor (.hcom b)).1)).length ≤
      64 * (M + (hcomMulBackPort.query (.hcomAnd (.hcom b))).length) + 256 := by
  dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
  cases hcmd : b.cmd with
  | queryCommit id =>
    have hq := hcom2Backdoor_payload_le (.inl ⟨id, hcmd, rfl⟩)
    dsimp only [HComState.stepBackdoor]
    split_ifs <;> simp only [Option.map_some, Option.map_none, HComOutput.toAnd] <;>
      exact (length_hcomMulBackReply_le _).trans (by dsimp only; omega)
  | queryOpen ids =>
    have hq := hcom2Backdoor_payload_le (.inr ⟨ids, hcmd, rfl⟩)
    dsimp only [HComState.stepBackdoor]
    cases (s.hcomAnd.hcom.bank b.sender).opened ids <;> split_ifs <;>
      simp only [Option.map_some, Option.map_none, HComOutput.toAnd] <;>
      exact (length_hcomMulBackReply_le _).trans (by dsimp only; omega)
  | deliverCommit _ | deliverOpen _ | abort =>
    dsimp only [HComState.stepBackdoor]
    try split_ifs
    all_goals simp only [Option.map_none]
    all_goals exact (length_hcomMulBackReply_le _).trans (by dsimp only; omega)

private theorem mulStateInv_stepBackdoor_queryAnd {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) (sender : Fin 2) (idD : ℕ) :
    (hcomMulBackPort.reply
        (.hcomAnd (s.hcomAnd.stepBackdoor (.queryAnd sender idD)).1)).length ≤
        64 * (M + (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length) + 256 ∧
      MulStateInv (M + (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length + 1)
        { s with hcomAnd := (s.hcomAnd.stepBackdoor (.queryAnd sender idD)).2 } := by
  have hweak := mulStateInv_mono (Nat.le_succ_of_le
    (Nat.le_add_right M (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length)) hinv
  have hq : (encNat idD).length ≤
      (hcomMulBackPort.query (.hcomAnd (.queryAnd sender idD))).length := by
    change (encNat idD).length ≤ (encHComMulBackdoor _).length
    enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum, encHComMulBackdoorPayload,
      encHComAndBackdoor_apply, encHComAndBackdoor_toSum, encHComAndBackdoorPayload]
  dsimp only [HComAndState.stepBackdoor]
  cases hs : s.hcomAnd.andSlots sender idD with
  | idle =>
    exact ⟨by split_ifs <;> exact (length_hcomMulBackReply_le _).trans (by dsimp only; omega),
      hweak⟩
  | aborted => exact ⟨(length_hcomMulBackReply_le _).trans (by dsimp only; omega), hweak⟩
  | pending idA idB | verified idA idB =>
    have hid := hinv.2 sender idD idA idB (by simp [hs])
    exact ⟨(length_hcomMulBackReply_le _).trans (by dsimp only; omega), hweak⟩

private theorem mulStateInv_stepBackdoor_deliverAnd {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) (sender : Fin 2) (idD : ℕ) :
    (hcomMulBackPort.reply
        (.hcomAnd (s.hcomAnd.stepBackdoor (.deliverAnd sender idD)).1)).length ≤ 256 ∧
      MulStateInv M { s with hcomAnd := (s.hcomAnd.stepBackdoor (.deliverAnd sender idD)).2 } := by
  have hNone : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 256 := by decide
  dsimp only [HComAndState.stepBackdoor]
  split_ifs
  · cases hs : s.hcomAnd.andSlots sender idD with
    | pending _ _ =>
      refine ⟨hNone, mulStateInv_setAnd hinv fun a b h => ?_⟩
      rcases h with h | h <;> cases h
      exact hinv.2 sender idD _ _ (.inl hs)
    | _ => exact ⟨hNone, hinv⟩
  · exact ⟨hNone, hinv⟩

private theorem mulStateInv_stepBackdoor_abortAnd {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) (sender : Fin 2) (idD : ℕ) :
    (hcomMulBackPort.reply
        (.hcomAnd (s.hcomAnd.stepBackdoor (.abortAnd sender idD)).1)).length ≤ 256 ∧
      MulStateInv M { s with hcomAnd := (s.hcomAnd.stepBackdoor (.abortAnd sender idD)).2 } := by
  have hNone : (hcomMulBackPort.reply (.hcomAnd none)).length ≤ 256 := by decide
  dsimp only [HComAndState.stepBackdoor]
  cases s.hcomAnd.andSlots sender idD with
  | verified _ _ => exact ⟨hNone, hinv⟩
  | _ => exact ⟨hNone,
      mulStateInv_setAnd hinv fun _ _ h => by rcases h with h | h <;> cases h⟩

private theorem mulStateInv_stepBackdoor_hcomAnd {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) (bq : HComAndBackdoor) :
    (hcomMulBackPort.reply (.hcomAnd (s.hcomAnd.stepBackdoor bq).1)).length ≤
        64 * (M + (hcomMulBackPort.query (.hcomAnd bq)).length) + 256 ∧
      MulStateInv (M + (hcomMulBackPort.query (.hcomAnd bq)).length + 1)
        { s with hcomAnd := (s.hcomAnd.stepBackdoor bq).2 } := by
  have hweak := mulStateInv_mono (Nat.le_succ_of_le
    (Nat.le_add_right M (hcomMulBackPort.query (.hcomAnd bq)).length)) hinv
  cases bq with
  | hcom b => exact ⟨mulStateInv_stepBackdoor_hcom b, hweak⟩
  | queryAnd sender idD => exact mulStateInv_stepBackdoor_queryAnd hinv sender idD
  | deliverAnd sender idD =>
    have hm := mulStateInv_stepBackdoor_deliverAnd hinv sender idD
    exact ⟨hm.1.trans (by omega), mulStateInv_mono (by omega) hm.2⟩
  | abortAnd sender idD =>
    have hm := mulStateInv_stepBackdoor_abortAnd hinv sender idD
    exact ⟨hm.1.trans (by omega), mulStateInv_mono (by omega) hm.2⟩

private theorem mulStateInv_stepBackdoor_queryMul {M : ℕ} {s : HComMulState}
    (hinv : MulStateInv M s) (mId : ℕ) {r : HComMulBackR} {s' : HComMulState}
    (hr : (r, s') ∈ (ProbComp.eval (s.stepBackdoor (.queryMul mId))).support) :
    (hcomMulBackPort.reply r).length ≤
        64 * (M + (hcomMulBackPort.query (.queryMul mId)).length + 1) + 256 ∧
      MulStateInv M s' := by
  have hopt (j : Fin 2) : (encSilentOption encMulSpec ((s.mulSlots mId).req j)).length ≤ M + 1 := by
    cases hsp : (s.mulSlots mId).req j with
    | none => exact Nat.zero_le _
    | some sp =>
      rw [encSilentOption_some]
      exact Nat.add_le_add_right (hinv.1 mId j sp hsp) 1
  dsimp only [HComMulState.stepBackdoor] at hr
  by_cases hm : mId < s.cap <;>
    simp only [hm, ↓reduceIte, ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at hr <;>
    obtain ⟨rfl, rfl⟩ := hr
  · exact ⟨(length_hcomMulBackReply_le _).trans
      (by have := hopt 0; have := hopt 1; dsimp only; omega), hinv⟩
  · exact ⟨(by decide : (hcomMulBackPort.reply (.mulStatus (fun _ => none) false
        (fun _ => false) (fun _ => false))).length ≤ 256).trans (by omega), hinv⟩

private theorem mulStateInv_stepBackdoor_ack {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    (bq : HComMulBackdoor) (h1 : ∀ bq', bq ≠ .hcomAnd bq') (h2 : ∀ mId, bq ≠ .queryMul mId)
    {r : HComMulBackR} {s' : HComMulState}
    (hr : (r, s') ∈ (ProbComp.eval (s.stepBackdoor bq)).support) :
    r = .ack ∧ MulStateInv M s' := by
  cases bq with
  | hcomAnd bq' => exact absurd rfl (h1 bq')
  | queryMul mId => exact absurd rfl (h2 mId)
  | computeMul mId _ | commitMulOut mId _ | deliverMul mId _ | abortMul mId _ =>
    dsimp only [HComMulState.stepBackdoor, HComMulState.abortMulSlot] at hr
    repeat' split at hr
    all_goals first
      | exact eq_ack_inv_of_pure hinv hr
      | supp_cases hr
        exact ⟨rfl, mulStateInv_setMul_of_req_eq hinv rfl⟩

private theorem mulStateInv_stepBackdoor {M : ℕ} {s : HComMulState} (hinv : MulStateInv M s)
    (bq : HComMulBackdoor) {r : HComMulBackR} {s' : HComMulState}
    (hr : (r, s') ∈ (ProbComp.eval (s.stepBackdoor bq)).support) :
    (hcomMulBackPort.reply r).length ≤ 64 * (M + (hcomMulBackPort.query bq).length + 1) + 256 ∧
      MulStateInv (M + (hcomMulBackPort.query bq).length + 1) s' := by
  have hAck : (hcomMulBackPort.reply .ack).length ≤ 256 := by decide
  cases bq with
  | hcomAnd bq' =>
    dsimp only [HComMulState.stepBackdoor] at hr
    supp_cases hr
    have h1 := mulStateInv_stepBackdoor_hcomAnd hinv bq'
    exact ⟨h1.1.trans (by omega), h1.2⟩
  | queryMul mId =>
    have hq := mulStateInv_stepBackdoor_queryMul hinv mId hr
    exact ⟨hq.1, mulStateInv_mono (by omega) hq.2⟩
  | computeMul _ _ | commitMulOut _ _ | deliverMul _ _ | abortMul _ _ =>
    obtain ⟨rfl, hs'⟩ := mulStateInv_stepBackdoor_ack hinv _ (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) hr
    exact ⟨hAck.trans (by omega), mulStateInv_mono (by omega) hs'⟩

private theorem wordProtocol_net_bounds :
    (∀ (i : Fin 2) (x : HComMulInput) (rO : Option HComMulOutput),
      (hcomMulPartyPort.query (i, x)).length ≤
        ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request
          (.inr (.inl (i, x)))).length ∧
      ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply
          (.inr (.inl (i, x))) (.inl rO)).length ≤
        (hcomMulPartyPort.reply rO).length + 2) ∧
    (∀ (bq : HComMulBackdoor) (rB : HComMulBackR),
      (hcomMulBackPort.query bq).length ≤
        ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request
          (.inr (.inr bq))).length ∧
      ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply
          (.inr (.inr bq)) (.inr rB)).length ≤
        (hcomMulBackPort.reply rB).length + 2) :=
  ⟨fun i x rO => ⟨by change _ ≤ (encSum _ _ _).length; enc_len,
      by change (encSum _ _ _).length ≤ _; enc_len⟩,
   fun bq rB => ⟨by change _ ≤ (encSum _ _ _).length; enc_len,
      by change (encSum _ _ _).length ≤ _; enc_len⟩⟩

private theorem fHComMul_handle_inr_inl_of_mem {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (x : HComMulInput)
    {s s' : (corruptRouter C ((fHComMul cap).toProtocol κ C)).State}
    {r : RoutedNetR HComMulOutput HComMulBackR}
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHComMul cap).toProtocol κ C)).handle (.inr (.inl (i, x)))).run
        s)).support) :
    r = .inl ((s : HComMulState).stepInput i x).1 ∧ s' = ((s : HComMulState).stepInput i x).2 := by
  let sH : HComMulState := s
  let s'H : HComMulState := s'
  rw [corruptRouter_handle_inr_inl_of_mem C _ hi] at hq
  have hq' : (r, s'H) ∈ (Machine.closeEval (ProbOracleComp.sample (pure (sH.stepInput i x)) >>=
      fun p => pure (.inl p.1, p.2))).support := hq
  rw [Machine.closeEval_bind, Machine.closeEval_sample, ProbComp.eval_pure,
    _root_.PMF.mem_support_bind_iff] at hq'
  obtain ⟨p, hp, hreq⟩ := hq'
  rw [_root_.PMF.mem_support_pure_iff] at hp
  rw [Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff] at hreq
  subst hp
  exact Prod.mk.inj hreq

private theorem fHComMul_handle_inr_inr {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (bq : HComMulBackdoor) {s s' : (corruptRouter C ((fHComMul cap).toProtocol κ C)).State}
    {r : RoutedNetR HComMulOutput HComMulBackR}
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHComMul cap).toProtocol κ C)).handle (.inr (.inr bq))).run
        s)).support) :
    ∃ r', r = .inr r' ∧
      (r', (s' : HComMulState)) ∈ (ProbComp.eval ((s : HComMulState).stepBackdoor bq)).support := by
  let sH : HComMulState := s
  let s'H : HComMulState := s'
  have hq' : (r, s'H) ∈ (Machine.closeEval
      (ProbOracleComp.sample (sH.stepBackdoor bq) >>=
        fun p => pure (.inr p.1, p.2))).support := by
    rw [corruptRouter_handle_inr_inr C _ bq] at hq
    dsimp only [IdealFunctionality.toProtocol, fHComMul, Functor.map, StateT.map, StateT.run] at hq
    exact hq
  rw [Machine.closeEval_bind, _root_.PMF.mem_support_bind_iff] at hq'
  obtain ⟨⟨r', s''⟩, hr', hreq⟩ := hq'
  rw [Machine.closeEval_sample] at hr'
  rw [Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff] at hreq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hreq
  exact ⟨r', rfl, hr'⟩

private theorem mulStateInv_step_ideal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {M : ℕ}
    {s s' : (corruptRouter C ((fHComMul cap).toProtocol κ C)).State}
    (hinv : MulStateInv M s) (q : HComMulProtoQ) (r : HComMulProtoSpec q)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHComMul cap).toProtocol κ C)).handle q).run s)).support) :
    ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply q r).length ≤
        64 * (M + ((WordInterface.protocol hcomMulPartyPort
          hcomMulIdealNetPort).request q).length + 1) + 258 ∧
      MulStateInv (M + ((WordInterface.protocol hcomMulPartyPort
        hcomMulIdealNetPort).request q).length + 1) s' := by
  let iE := WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort
  let sH : HComMulState := s
  have hinvH : MulStateInv M sH := hinv
  have hweak := mulStateInv_mono
    (Nat.le_succ_of_le (Nat.le_add_right M (iE.request q).length)) hinvH
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, Machine.closeEval_pure,
        _root_.PMF.mem_support_pure_iff] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨(by decide : (hcomMulPartyPort.reply none).length ≤ 258).trans (by omega), hweak⟩
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hq
      let r0 : Option HComMulOutput := r
      let s'H : HComMulState := s'
      have hq' : (r0, s'H) ∈ (Machine.closeEval
          (ProbOracleComp.sample (pure (sH.stepInput i x)))).support := hq
      rw [Machine.closeEval_sample, ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at hq'
      obtain ⟨hr_eq, hs_eq⟩ := Prod.mk.inj hq'
      have hq_le : (hcomMulPartyPort.query (i, x)).length ≤
          ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).request
            (.inl (i, x))).length := le_rfl
      refine ⟨?_, ?_⟩
      · change (hcomMulPartyPort.reply r0).length ≤ _
        rw [hr_eq]
        exact (stepInput_reply_le i x sH).trans (by omega)
      · change MulStateInv _ s'H
        rw [hs_eq]
        exact mulStateInv_mono (by omega) (mulStateInv_stepInput_state hinvH i x)
  · by_cases hi : i ∈ C
    · obtain ⟨hr_eq, hs_eq⟩ := fHComMul_handle_inr_inl_of_mem hi x hq
      have ⟨_, hrlen⟩ := wordProtocol_net_bounds.1 i x (sH.stepInput i x).1
      have hrep := stepInput_reply_le i x sH
      refine ⟨?_, ?_⟩
      · change (iE.reply (.inr (.inl (i, x))) _).length ≤ _
        rw [hr_eq]
        exact hrlen.trans (by omega)
      · rw [hs_eq]
        exact mulStateInv_mono (by omega) (mulStateInv_stepInput_state hinvH i x)
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure, Machine.closeEval_pure,
        _root_.PMF.mem_support_pure_iff] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hNone : (iE.reply (.inr (.inl (i, x))) (.inl none)).length ≤ 258 := by
        change (encSum hcomMulPartyPort.reply hcomMulBackPort.reply (.inl none)).length ≤ 258
        decide
      exact ⟨hNone.trans (by omega), hweak⟩
  · obtain ⟨r', hr_eq, hr'⟩ := fHComMul_handle_inr_inr bq hq
    have h1 := mulStateInv_stepBackdoor hinvH bq hr'
    have ⟨_, hrlen⟩ := wordProtocol_net_bounds.2 bq r'
    refine ⟨?_, ?_⟩
    · change (iE.reply (.inr (.inr bq)) _).length ≤ _
      rw [hr_eq]
      exact hrlen.trans (by omega)
    · exact mulStateInv_mono (by omega) h1.2

private theorem mulStateInv_of_reachesTrace {cap : ℕ → ℕ} {κ M : ℕ} {C : Finset (Fin 2)}
    {s₁ s₂ : (corruptRouter C ((fHComMul cap).toProtocol κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    (hinv : MulStateInv M s₁) (htr : ReachesTrace (fHComMul cap).toProtocol C κ s₁ tr s₂) :
    MulStateInv (M + traceCost tr) s₂ := by
  induction htr generalizing M with
  | refl _ => simpa [traceCost] using hinv
  | step q r hq _ ih =>
    have h1 := (mulStateInv_step_ideal hinv q r hq).2
    have h2 := ih h1
    simpa [traceCost, Nat.add_assoc] using h2

private theorem reply_length_of_reachesTrace_fHComMul {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s₀ s₁ : (corruptRouter C ((fHComMul cap).toProtocol κ C)).State}
    {tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q)}
    {q : HComMulProtoQ} {r : HComMulProtoSpec q}
    (hs₀ : s₀ ∈ (corruptRouter C ((fHComMul cap).toProtocol κ C)).init.eval.support)
    (htr : ReachesTrace (fHComMul cap).toProtocol C κ s₀ (tr ++ [⟨q, r⟩]) s₁) :
    ((WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).reply q r).length ≤
      64 * traceCost (tr ++ [⟨q, r⟩]) + 258 := by
  have hs0_eq : s₀ = (HComMulState.init (cap κ) C :
      (corruptRouter C ((fHComMul cap).toProtocol κ C)).State) := by
    let s0H : HComMulState := s₀
    have hs' : s0H ∈ (ProbComp.eval (pure (HComMulState.init (cap κ) C))).support := hs₀
    rw [ProbComp.eval_pure, _root_.PMF.mem_support_pure_iff] at hs'
    exact hs'
  subst hs0_eq
  have hinv0 : MulStateInv 0 (HComMulState.init (cap κ) C) :=
    ⟨fun _ _ _ h => by simp [HComMulState.init] at h,
     fun _ _ _ _ h => by simp [HComMulState.init, HComAndState.init] at h⟩
  obtain ⟨sMid, htr1, hstep⟩ := ReachesTrace.snoc_inv htr
  have hinvMid := mulStateInv_of_reachesTrace hinv0 htr1
  rw [Nat.zero_add] at hinvMid
  have hb := (mulStateInv_step_ideal hinvMid q r hstep).1
  simpa [traceCost, List.map_append, List.sum_append, Nat.add_assoc] using hb

private theorem mem_support_runWith_lowerWith_empty_step {cap : ℕ → ℕ} {κ b : ℕ}
    {C : Finset (Fin 2)} {State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {s_cur : (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).State}
    {q : HComMulProtoQ} {sO : State}
    {x : (HComMulProtoSpec q × (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).State) × State}
    (hx : x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fHComMulWord cap).toProtocol κ C)).handle q).run s_cur)) sO).support) :
    (x.1.1, x.1.2) ∈ (Machine.closeEval
      (((corruptRouter C ((fHComMulWord cap).toProtocol κ C)).handle q).run s_cur)).support := by
  rw [runWith_lowerWith_empty, _root_.PMF.mem_support_map_iff] at hx
  obtain ⟨⟨r, s_next⟩, hr, hxeq⟩ := hx
  rcases x with ⟨⟨rx, sx⟩, sO'⟩
  have h1 : rx = r := congrArg (fun p => p.1.1) hxeq.symm
  have h2 : sx = s_next := congrArg (fun p => p.1.2) hxeq.symm
  subst h1 h2
  exact hr

private theorem repliesFitOn_of_fHComMulWord_trace {cap : ℕ → ℕ} {κ b B : ℕ}
    {C : Finset (Fin 2)} {State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {α : Type} (prog : ProbOracleComp HComMulProtoSpec α)
    {s₀ s_cur : (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).init.eval.support)
    (tr : List (Σ q : HComMulProtoQ, HComMulProtoSpec q))
    (htr : ReachesTrace (fHComMulWord cap).toProtocol C κ s₀ tr s_cur)
    {k : ℕ} (hB : traceCost tr + k ≤ B)
    (hprog : OracleComp.IsCostBounded
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).requestCost prog k)
    (sO : State) :
    RepliesFitOn (corruptRouter C ((fHComMulWord cap).toProtocol κ C)) WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort) b (64 * B + 258)
      oracle prog s_cur sO := by
  let iE := WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort
  induction prog generalizing s_cur tr htr k sO with
  | pure a => exact .pure a s_cur sO
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    cases op with
    | inl _ => exact .coin fun a => ih a tr htr hB ((hcont a).mono (Nat.sub_le _ _)) sO
    | inr q =>
      have hcost : (iE.request q).length + 1 ≤ k := hle
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · have hr := mem_support_runWith_lowerWith_empty_step hx
        obtain ⟨s₀', hs₀', s₁', htr2'⟩ :=
          reachesTrace_fHComMul_of_fHComMulWord cap C κ hs₀ (htr.snoc q x.1.1 hr)
        have hrep := reply_length_of_reachesTrace_fHComMul hs₀' htr2'
        have htc : traceCost (tr ++ [⟨q, x.1.1⟩]) = traceCost tr + ((iE.request q).length + 1) := by
          simp [traceCost, iE, List.map_append, List.sum_append, Nat.add_assoc]
        rw [htc] at hrep
        exact hrep.trans (by omega)
      · have hr := mem_support_runWith_lowerWith_empty_step hx
        have htc : traceCost (tr ++ [⟨q, x.1.1⟩]) = traceCost tr + ((iE.request q).length + 1) := by
          simp [traceCost, iE, List.map_append, List.sum_append, Nat.add_assoc]
        have hq_cost :
            (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).requestCost (.inr q) =
              (iE.request q).length + 1 := rfl
        have hcont' := hcont x.1.1
        rw [hq_cost] at hcont'
        exact ih x.1.1 (tr ++ [⟨q, x.1.1⟩]) (htr.snoc q x.1.1 hr) (by omega) hcont' x.2

/-- Every cost-bounded program against `corruptRouter C ((fHComMulWord cap).toProtocol κ C)`
produces replies bounded linearly by `64 * B + 258`, independently of `cap : ℕ → ℕ`. -/
public theorem repliesFitOn_of_fHComMulWord_empty {cap : ℕ → ℕ} {κ b B : ℕ} {C : Finset (Fin 2)}
    {State : Type} {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 HComMulInput HComMulOutput (RoutedNetQ 2 HComMulInput HComMulBackdoor)
        (RoutedNetR HComMulOutput HComMulBackR)) α)
    {s₀ : (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C ((fHComMulWord cap).toProtocol κ C)).init.eval.support)
    (hprog : OracleComp.IsCostBounded
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort).requestCost prog B)
    (sO : State) :
    RepliesFitOn (corruptRouter C ((fHComMulWord cap).toProtocol κ C)) WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort hcomMulIdealNetPort) b (64 * B + 258)
      oracle prog s₀ sO :=
  repliesFitOn_of_fHComMulWord_trace prog hs₀ [] (.refl s₀) (by simp [traceCost]) hprog sO

/-! ### 2. `cap`-independent `RepliesFitOn` for `hComMulProtocol` and `hComMulWordProtocol` -/

private abbrev IdealSubRouter (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  hetSessionRouter C fun j => hComMulIdealSubs cap j κ C

private def OTSlotOk (κ : ℕ) (st : FixedLenOTState) : Prop :=
  st.msgLen = mulOTLen κ ∧
    ∀ msgs, st.ot.senderMsgs = some msgs →
      msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ

private def OTLenInv (κ : ℕ) (s : MultiSessionState 2 MulOTSID FixedLenOTState) : Prop :=
  s.secParam = κ ∧ ∀ sid st, s.sessions sid = some st → OTSlotOk κ st

private def ChalLenInv (κ : ℕ) (s : HComMulHybridState) : Prop :=
  (∀ m j es, s.p0.chal2 m j = some es → es.length = mulCheckReps κ) ∧
    (∀ m j es, s.p1.chal1 m j = some es → es.length = mulCheckReps κ)

private def IdealSubInv (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (sR : (IdealSubRouter cap κ C).State) : Prop :=
  MulStateInv B { hcomAnd := sR 0, corrupt := ∅ } ∧ OTLenInv κ (sR 1)

private theorem len_hcomAndReply_le_hcomMulBack (o : Option HComAndOutput) :
    (hcomAndPartyPort.reply o).length ≤ (hcomMulBackPort.reply (.hcomAnd o)).length := by
  change (encSilentOption encHComAndOutput o).length ≤ (encHComMulBackR (.hcomAnd o)).length
  enc_len [encHComMulBackR_apply, encHComMulBackR_toSum, encHComMulBackRPayload]

private theorem len_hcomMulBack_query_hcomAnd (bq : HComAndBackdoor) :
    (hcomMulBackPort.query (.hcomAnd bq)).length ≤ 2 * (hcomAndBackPort.query bq).length + 8 := by
  change (encHComMulBackdoor (.hcomAnd bq)).length ≤ 2 * (encHComAndBackdoor bq).length + 8
  enc_len [encHComMulBackdoor_apply, encHComMulBackdoor_toSum, encHComMulBackdoorPayload]

private theorem len_hcomMulOut_toMul (o : Option HComAndOutput) :
    (hcomMulPartyPort.reply (o.map HComAndOutput.toMul)).length ≤
      2 * (hcomAndPartyPort.reply o).length + 12 := by
  cases o with
  | none => decide
  | some a =>
    change (encSilentOption encHComMulOutput (some a.toMul)).length ≤
      2 * (encSilentOption encHComAndOutput (some a)).length + 12
    cases a <;> rw [encSilentOption_some, encSilentOption_some, encHComMulOutput_apply,
      encHComAndOutput_apply] <;>
      enc_len [HComAndOutput.toMul, encHComMulOutput_toSum, encHComMulOutputPayload,
        encHComAndOutput_toSum, encHComAndOutputPayload]

private theorem len_mulNetR_challenge {κ : ℕ} {es : List Bool}
    (hes : es.length = mulCheckReps κ) :
    (HComMulSimWord.mulNetPort.reply (.challenge (some es))).length ≤ κ + 12 := by
  change (HComMulSimWord.encMulNetR (.challenge (some es))).length ≤ κ + 12
  rw [HComMulSimWord.encMulNetR_apply]
  have hreps : mulCheckReps κ = κ + 1 := rfl
  enc_len [HComMulSimWord.encMulNetR_toSum]

private theorem hcomAnd_stepInput_inv_and_reply {B : ℕ} {s : HComAndState}
    (hs : MulStateInv B { hcomAnd := s, corrupt := ∅ }) (i : Fin 2) (x : HComAndInput)
    (hp : ∀ a b d, x = .proveAnd a b d → (encNat a).length + (encNat b).length ≤ B) :
    MulStateInv B { hcomAnd := (s.stepInput i x).2, corrupt := ∅ } ∧
      (hcomAndPartyPort.reply (s.stepInput i x).1).length ≤
        64 * (hcomAndPartyPort.query (i, x)).length + 256 := by
  have hrep : (hcomMulBackPort.reply (.hcomAnd (s.stepInput i x).1)).length ≤
      64 * (hcomAndPartyPort.query (i, x)).length + 256 := by
    cases x with
    | commit _ _ | openLin _ =>
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepInput,
        HComState.stepSender]
      split_ifs <;> simp only [Option.map_none] <;>
        exact (length_hcomMulBackReply_le (.hcomAnd none)).trans (Nat.le_add_left 256 _)
    | proveAnd _ _ _ =>
      dsimp only [HComAndState.stepInput]
      split_ifs <;>
        exact (length_hcomMulBackReply_le (.hcomAnd none)).trans (Nat.le_add_left 256 _)
    | queryCommit id =>
      have hq : (encNat id).length ≤ (hcomAndPartyPort.query (i, .queryCommit id)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
        enc_len [encHComAndInput_apply, encHComAndInput_toSum]
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepInput,
        HComState.stepReceiver]
      split_ifs <;> simp only [Option.map_some, Option.map_none, HComOutput.toAnd] <;>
        exact (length_hcomMulBackReply_le _).trans (show _ ≤ _ by dsimp only
                                                                  omega)
    | queryOpen ids =>
      have hq : (encList encNat ids).length ≤
          (hcomAndPartyPort.query (i, .queryOpen ids)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
        enc_len [encHComAndInput_apply, encHComAndInput_toSum]
      dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepInput,
        HComState.stepReceiver]
      cases (s.hcom.bank (1 - i)).opened ids <;> split_ifs
      all_goals simp only [Option.map_some, Option.map_none, HComOutput.toAnd]
      all_goals refine (length_hcomMulBackReply_le _).trans ?_
      all_goals dsimp only
      all_goals omega
    | queryAnd idA idB idD =>
      have hq : (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
          (hcomAndPartyPort.query (i, .queryAnd idA idB idD)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
        enc_len [encHComAndInput_apply, encHComAndInput_toSum]
      dsimp only [HComAndState.stepInput]
      cases s.andSlots (1 - i) idD <;> dsimp only <;> repeat split_ifs
      all_goals refine (length_hcomMulBackReply_le _).trans ?_
      all_goals dsimp only
      all_goals omega
  refine ⟨?_, (len_hcomAndReply_le_hcomMulBack _).trans hrep⟩
  cases x with
  | commit _ _ | openLin _ | queryCommit _ | queryOpen _ => exact hs
  | queryAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    cases s.andSlots (1 - i) _ <;> dsimp only <;> repeat split_ifs
    all_goals exact hs
  | proveAnd a b d =>
    dsimp only [HComAndState.stepInput]
    split_ifs
    · exact mulStateInv_setAnd hs fun _ _ h => by
        rcases h with h | h <;> cases h
        exact hp a b d rfl
    · exact hs

private theorem hcomAnd_stepBackdoor_inv_and_reply {B : ℕ} {s : HComAndState}
    (hs : MulStateInv B { hcomAnd := s, corrupt := ∅ }) (bq : HComAndBackdoor) :
    MulStateInv B { hcomAnd := (s.stepBackdoor bq).2, corrupt := ∅ } ∧
      (hcomAndBackPort.reply (s.stepBackdoor bq).1).length ≤
        64 * (B + 2 * (hcomAndBackPort.query bq).length + 8) + 256 := by
  have hqb := len_hcomMulBack_query_hcomAnd bq
  have hrb := len_hcomAndReply_le_hcomMulBack (s.stepBackdoor bq).1
  cases bq with
  | hcom b =>
    have hm := mulStateInv_stepBackdoor_hcom (M := B) (s := { hcomAnd := s, corrupt := ∅ }) b
    exact ⟨hs, hrb.trans (hm.trans (by omega))⟩
  | queryAnd sender idD =>
    have hm := (mulStateInv_stepBackdoor_queryAnd hs sender idD).1
    refine ⟨?_, hrb.trans (hm.trans (by omega))⟩
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> exact hs
  | deliverAnd sender idD =>
    have hm := mulStateInv_stepBackdoor_deliverAnd hs sender idD
    exact ⟨hm.2, hrb.trans (hm.1.trans (by omega))⟩
  | abortAnd sender idD =>
    have hm := mulStateInv_stepBackdoor_abortAnd hs sender idD
    exact ⟨hm.2, hrb.trans (hm.1.trans (by omega))⟩

private theorem fHComAnd_routed_step (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (hqLen : match q with
      | .inl (_, x) => ∀ a b d, x = .proveAnd a b d → (encNat a).length + (encNat b).length ≤ B
      | .inr sq => (HComMulSimWord.hcomMulSubRoutedNetPort 0 |>.query sq).length ≤ B)
    {s s' : HComAndState} {r} (hs : MulStateInv B { hcomAnd := s, corrupt := ∅ })
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ((fHComAnd (mulExtCap cap)).toProtocol κ C)).handle q).run s)).support) :
    MulStateInv B { hcomAnd := s', corrupt := ∅ } ∧ match q, r with
      | .inl (i, x), r => (hcomAndPartyPort.reply r).length ≤
          64 * (hcomAndPartyPort.query (i, x)).length + 256
      | .inr _, r =>
          (HComMulSimWord.hcomMulSubRoutedNetPort 0 |>.reply r).length ≤ 192 * B + 800 := by
  have hnone : (hcomAndPartyPort.reply none).length = 0 := rfl
  let P := (fHComAnd (mulExtCap cap)).toProtocol κ C
  have hStepIn : ∀ i x, Machine.closeEval ((P.handle (.inl (i, x))).run s) =
      PMF.pure (s.stepInput i x) := fun i x =>
    (Machine.closeEval_sample (pure (s.stepInput i x))).trans (ProbComp.eval_pure _)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · have hq' := closeEval_corruptRouter_inl C P i x s ▸ hq
    split_ifs at hq' with hi
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp hq')
      exact ⟨hs, by omega⟩
    · obtain ⟨rfl, rfl⟩ :=
        Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp (hStepIn i x ▸ hq'))
      exact hcomAnd_stepInput_inv_and_reply hs i x hqLen
  · by_cases hi : i ∈ C
    · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
        (closeEval_corruptRouter_inr_inl_mem C P hi x s ▸ hq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp (hStepIn i x ▸ hw))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hx : (hcomAndPartyPort.query (i, x)).length ≤ B := by
        change (encSum hcomAndPartyPort.query hcomAndBackPort.query (.inl (i, x))).length ≤ B
          at hqLen
        rw [encSum_inl, List.length_cons] at hqLen
        omega
      have hst := hcomAnd_stepInput_inv_and_reply hs i x fun a b d h => by
        have hlen : (encNat a).length + (encNat b).length ≤
            (hcomAndPartyPort.query (i, .proveAnd a b d)).length := by
          change _ ≤ (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
          enc_len [encHComAndInput_apply, encHComAndInput_toSum]
        exact hlen.trans (h ▸ hx)
      refine ⟨hst.1, ?_⟩
      change (encSum hcomAndPartyPort.reply hcomAndBackPort.reply (.inl (s.stepInput i x).1)).length
        ≤ _
      rw [encSum_inl, List.length_cons]
      have := hst.2
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp
        (closeEval_corruptRouter_inr_inl_notMem C P hi x s ▸ hq))
      refine ⟨hs, ?_⟩
      change (encSum hcomAndPartyPort.reply hcomAndBackPort.reply (.inl none)).length ≤ _
      rw [encSum_inl, List.length_cons, hnone]
      omega
  · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
      (closeEval_corruptRouter_inr_inr C P bq s ▸ hq)
    have hStepB : Machine.closeEval ((P.handle (.inr bq)).run s) = PMF.pure (s.stepBackdoor bq) :=
      (Machine.closeEval_sample (pure (s.stepBackdoor bq))).trans (ProbComp.eval_pure _)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp (hStepB ▸ hw))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hbq : (hcomAndBackPort.query bq).length ≤ B := by
      change (encSum hcomAndPartyPort.query hcomAndBackPort.query (.inr bq)).length ≤ B at hqLen
      rw [encSum_inr, List.length_cons] at hqLen
      omega
    have hst := hcomAnd_stepBackdoor_inv_and_reply hs bq
    refine ⟨hst.1, ?_⟩
    change (encSum hcomAndPartyPort.reply hcomAndBackPort.reply
      (.inr (s.stepBackdoor bq).1)).length ≤ _
    rw [encSum_inr, List.length_cons]
    have := hst.2
    omega

private theorem otStep_inv_and_reply {κ : ℕ} {st : FixedLenOTState} (hst : OTSlotOk κ st)
    (i : Fin 2) (x : OTInput (List Bool)) :
    OTSlotOk κ (fotFixedLenInput i x st).2 ∧
      (mulOTPartyPort.reply (fotFixedLenInput i x st).1).length ≤ 2 * κ + 24 := by
  have hNone : (mulOTPartyPort.reply none).length ≤ 2 * κ + 24 := Nat.zero_le _
  have hAb : (mulOTPartyPort.reply (some .aborted)).length ≤ 2 * κ + 24 :=
    le_trans (by decide : (mulOTPartyPort.reply (some .aborted)).length ≤ 24) (Nat.le_add_left _ _)
  dsimp only [fotFixedLenInput]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
  · cases x with
    | send msgs =>
      dsimp only
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        refine ⟨⟨hst.1, fun m hm => ?_⟩, hNone⟩
        cases hm
        exact ⟨hcond.1.2.trans hst.1, hcond.2.trans hst.1⟩
      · exact ⟨hst, hNone⟩
    | choose _ | query => exact ⟨hst, hNone⟩
  · cases x with
    | choose _ =>
      dsimp only
      split_ifs <;> exact ⟨hst, hNone⟩
    | send _ => exact ⟨hst, hNone⟩
    | query =>
      refine ⟨hst, ?_⟩
      change (encSilentOption encOTBitsOutput st.ot.receiverOutput).length ≤ 2 * κ + 24
      dsimp only [OTState.receiverOutput]
      split_ifs
      · exact hAb
      · cases hsm : st.ot.senderMsgs with
        | none => exact hNone
        | some msgs =>
          obtain ⟨hm0, hm1⟩ := hst.2 msgs hsm
          have hL : mulOTLen κ = 2 * κ + 3 := by
            dsimp only [mulOTLen, mulCheckReps]
            omega
          cases st.ot.receiverChoice with
          | none => exact hNone
          | some b =>
            cases b <;>
              simp only [encSilentOption_some, OTMessages.select, Bool.false_eq_true, ↓reduceIte,
                encOTBitsOutput, otOutputEquiv, Function.Embedding.trans_apply,
                Equiv.toEmbedding_apply, Equiv.coe_fn_mk] <;>
              enc_len
      · exact hNone

private theorem otLenInv_update {κ : ℕ} {s : MultiSessionState 2 MulOTSID FixedLenOTState}
    (hs : OTLenInv κ s) (sid : MulOTSID) {st' : FixedLenOTState} (hst' : OTSlotOk κ st') :
    OTLenInv κ { s with sessions := Function.update s.sessions sid (some st') } :=
  ⟨hs.1, fun sid' st'' hmem => by
    rcases eq_or_ne sid' sid with rfl | hne
    · update_simp at hmem
      exact Option.some.inj hmem ▸ hst'
    · update_simp at hmem
      exact hs.2 sid' st'' hmem⟩

private theorem fMulOT_routed_step (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) ⊕
      RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
    {s s' : MultiSessionState 2 MulOTSID FixedLenOTState} {r} (hs : OTLenInv κ s)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
        q).run s)).support) :
    OTLenInv κ s' ∧ match q, r with
      | .inl _, _ => True
      | .inr _, r =>
        (HComMulSimWord.hcomMulSubRoutedNetPort 1 |>.reply r).length ≤ 2 * κ + 28 := by
  let P := ((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C
  have hcur (sid : MulOTSID) : OTSlotOk κ ((s.sessions sid).getD { msgLen := mulOTLen κ }) := by
    cases h : s.sessions sid with
    | none => exact ⟨rfl, fun _ hm => by cases hm⟩
    | some st => exact hs.2 sid st h
  have hlazy {β : Type} (f : FixedLenOTState → β × FixedLenOTState) (sid : MulOTSID) :
      Machine.closeEval (ProbOracleComp.sample (lazySessionStep
        (pure { msgLen := mulOTLen s.secParam }) (fun st => pure (f st)) sid s.sessions
        (fun ss' => { s with sessions := ss' }))) =
      let res := f ((s.sessions sid).getD { msgLen := mulOTLen κ })
      PMF.pure (res.1, { s with sessions := Function.update s.sessions sid (some res.2) }) := by
    rw [hs.1, lazySessionStep_pure rfl (fun _ => rfl), ProbOracleComp.sample_pure,
      Machine.closeEval_pure]
  have hIn (i : Fin 2) (req : SubSessionInput MulOTSID (OTInput (List Bool))) {w sM}
      (hw : (w, sM) ∈ (Machine.closeEval ((P.handle (.inl (i, req))).run s)).support) :
      OTLenInv κ sM ∧ (mulOTPartyPort.reply w).length ≤ 2 * κ + 24 := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp
      (hlazy (fotFixedLenInput i req.input) req.ssid ▸ hw))
    have h := otStep_inv_and_reply (hcur req.ssid) i req.input
    exact ⟨otLenInv_update hs req.ssid h.1, h.2⟩
  rcases q with ⟨i, req⟩ | (⟨i, req⟩ | bq)
  · have hq' := closeEval_corruptRouter_inl C P i req s ▸ hq
    split_ifs at hq' with hi
    · exact ⟨(Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp hq')).2 ▸ hs, trivial⟩
    · exact ⟨(hIn i req hq').1, trivial⟩
  · by_cases hi : i ∈ C
    · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
        (closeEval_corruptRouter_inr_inl_mem C P hi req s ▸ hq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hinv, hlen⟩ := hIn i req hw
      refine ⟨hinv, ?_⟩
      change (encSum mulOTPartyPort.reply mulOTBackPort.reply (.inl w)).length ≤ _
      rw [encSum_inl, List.length_cons]
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp
        (closeEval_corruptRouter_inr_inl_notMem C P hi req s ▸ hq))
      exact ⟨hs, Nat.le_trans
        (by decide : (encSum mulOTPartyPort.reply mulOTBackPort.reply (.inl none)).length ≤ 28)
        (Nat.le_add_left _ _)⟩
  · obtain ⟨⟨w, sM⟩, hw, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp
      (closeEval_corruptRouter_inr_inr C P bq s ▸ hq)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp
      (hlazy (fotFixedLenBackdoor bq.query) bq.ssid ▸ hw))
    have hst' : OTSlotOk κ
        (fotFixedLenBackdoor bq.query ((s.sessions bq.ssid).getD { msgLen := mulOTLen κ })).2 := by
      cases bq.query <;> dsimp only [fotFixedLenBackdoor] <;> try split_ifs
      all_goals exact hcur bq.ssid
    refine ⟨otLenInv_update hs bq.ssid hst', ?_⟩
    change (encSum mulOTPartyPort.reply mulOTBackPort.reply
      (.inr (fotFixedLenBackdoor bq.query ((s.sessions bq.ssid).getD
        { msgLen := mulOTLen κ })).1)).length ≤ _
    rw [encSum_inr, List.length_cons]
    have := length_mulOTBackPort_reply_le (fotFixedLenBackdoor bq.query
      ((s.sessions bq.ssid).getD { msgLen := mulOTLen κ })).1
    omega

private def MulProgOk (B : ℕ) {α : Type} (P : α → Prop) : ProbOracleComp MulPartySpec α → Prop
  | .pure a => P a
  | .liftBind (.inl _) cont => ∀ a, MulProgOk B P (cont a)
  | .liftBind (.inr q) cont =>
    match q with
    | ⟨0, i, x⟩ =>
      (∀ a b d, x = .proveAnd a b d → (encNat a).length + (encNat b).length ≤ B) ∧
        ∀ r, (hcomAndPartyPort.reply r).length ≤ 64 * (hcomAndPartyPort.query (i, x)).length + 256 →
          MulProgOk B P (cont r)
    | ⟨1, _, _⟩ => ∀ r, MulProgOk B P (cont r)

private theorem MulProgOk.bind {B : ℕ} {α β : Type} {P : α → Prop} {Q : β → Prop}
    {p : ProbOracleComp MulPartySpec α} {k : α → ProbOracleComp MulPartySpec β}
    (hp : MulProgOk B P p) (hk : ∀ a, P a → MulProgOk B Q (k a)) : MulProgOk B Q (p >>= k) := by
  induction p with
  | pure a => exact hk a hp
  | liftBind op cont ih =>
    cases op with
    | inl _ => exact fun a => ih a (hp a)
    | inr q =>
      rcases q with ⟨j, i, x⟩
      fin_cases j
      · exact ⟨hp.1, fun r hr => ih r (hp.2 r hr)⟩
      · exact fun r => ih r (hp r)

private theorem MulProgOk.ite {B : ℕ} {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {t e : ProbOracleComp MulPartySpec α} (ht : MulProgOk B P t) (he : MulProgOk B P e) :
    MulProgOk B P (if c then t else e) := by split_ifs <;> assumption

private theorem MulProgOk.sample_true {B : ℕ} {α : Type} (comp : ProbComp α) :
    MulProgOk B (fun _ => True) (ProbOracleComp.sample comp) := by
  induction comp with
  | pure _ => exact trivial
  | liftBind _ _ ih => exact ih

private theorem MulProgOk.sample_uniformBits {B n : ℕ} :
    MulProgOk B (fun es => es.length = n) (ProbOracleComp.sample (BitString.uniformBits n)) :=
  fun a => BitString.length_lowBits n a.val

private theorem liftHetMultiParty_freeBind {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α β : Type} (p : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α)
    (k : α → ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) β) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (PFunctor.FreeM.bind p k) =
      liftHetMultiParty p >>= fun a => liftHetMultiParty (k a) :=
  liftHetMultiParty_bind p k

private theorem MulProgOk.run {cap : ℕ → ℕ} {B κ : ℕ} {C : Finset (Fin 2)}
    {α : Type} {P : α → Prop} {prog : ProbOracleComp MulPartySpec α}
    (h : MulProgOk B P prog) {sR : (IdealSubRouter cap κ C).State}
    (hsR : IdealSubInv cap B κ C sR)
    {x} (hx : x ∈ (Machine.closeEval ((IdealSubRouter cap κ C).runFrom
      (liftHetMultiParty prog) sR)).support) :
    P x.1 ∧ IdealSubInv cap B κ C x.2 := by
  induction prog using OracleComp.induction generalizing sR with
  | pure a =>
    rw [show liftHetMultiParty (Pure.pure a : ProbOracleComp MulPartySpec α) = Pure.pure a from
        OracleComp.interpret_pure _ a,
      Machine.runFrom_pure, Machine.closeEval_pure, _root_.PMF.mem_support_pure_iff] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact ⟨h, hsR⟩
  | query_bind op cont ih =>
    cases op with
    | inl k =>
      rw [liftHetMultiParty_freeBind, Machine.runFrom_bind, liftHetMultiParty_query_inl,
        Machine.runFrom_query_inl, Machine.closeEval_bind, Machine.closeEval_map,
        Machine.closeEval_sample, _root_.PMF.mem_support_bind_iff] at hx
      obtain ⟨⟨a, s'⟩, ha, htail⟩ := hx
      rw [_root_.PMF.mem_support_map_iff] at ha
      obtain ⟨b, _, heq⟩ := ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ih b (h b) hsR htail
    | inr q =>
      have hstep : (IdealSubRouter cap κ C).runFrom
          (liftHetMultiParty (OracleComp.query (.inr q))) sR =
          ((IdealSubRouter cap κ C).handle ⟨q.session, .inl (q.party, q.input)⟩).run sR := by
        rw [liftHetMultiParty_query_inr]
        exact runFrom_query_inr _ _ _
      rw [liftHetMultiParty_freeBind, Machine.runFrom_bind, Machine.closeEval_bind, hstep,
        _root_.PMF.mem_support_bind_iff] at hx
      obtain ⟨⟨r, sR'⟩, hr, htail⟩ := hx
      rcases q with ⟨j, i, y⟩
      have hpar := (congrArg Machine.closeEval (SSP.parFinDep_handle
        (fun j' => corruptRouter C (hComMulIdealSubs cap j' κ C)) j (.inl (i, y)) sR)).trans
        (Machine.closeEval_map _ _)
      obtain ⟨⟨r', sj'⟩, hr', heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hpar ▸ hr)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      fin_cases j
      · obtain ⟨h0', hrep⟩ := fHComAnd_routed_step cap B κ C (.inl (i, y)) h.1 hsR.1 hr'
        exact ih r' (h.2 r' hrep) ⟨by simpa [Function.update] using h0',
          by simpa [Function.update] using hsR.2⟩ htail
      · obtain ⟨h1', _⟩ := fMulOT_routed_step κ C (.inl (i, y)) hsR.2 hr'
        exact ih r' (h r') ⟨by simpa [Function.update] using hsR.1,
          by simpa [Function.update] using h1'⟩ htail

private theorem mulProgOk_loops {B : ℕ} :
    (∀ p f bs k, MulProgOk B (fun _ => True) (commitListLoop p f bs k)) ∧
    (∀ p f k, MulProgOk B (fun _ => True) (pollCommitsLoop p f k)) ∧
    (∀ fY fA es k, MulProgOk B (fun _ => True) (openCheckPairLoop fY fA es k)) ∧
    (∀ fY fA v0 es vs ch k, MulProgOk B (fun _ => True) (checkRecvLoop fY fA v0 es vs ch k)) ∧
    (∀ c κ mId j es ys k, MulProgOk B (fun _ => True) (openB2Loop c κ mId j es ys k)) ∧
    (∀ c κ mId j R rM uM es k, MulProgOk B (fun _ => True)
      (verifyB2Loop c κ mId j R rM uM es k)) := by
  have hq : ∀ i x, (∀ a b d, x = .proveAnd a b d → False) →
      MulProgOk B (fun _ => True) (qHComAnd i x) :=
    fun _ _ hp => ⟨fun a b d h => absurd h (hp a b d), fun _ _ => trivial⟩
  refine ⟨fun p f bs k => ?_, fun p f k => ?_, fun fY fA es k => ?_,
    fun fY fA v0 es vs ch k => ?_, fun c κ mId j es ys k => ?_,
    fun c κ mId j R rM uM es k => ?_⟩
  · induction k with
    | zero => exact trivial
    | succ _ ih => exact ih.bind fun _ _ => (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => trivial
  · induction k with
    | zero => exact trivial
    | succ _ ih =>
      exact ih.bind fun ok _ => by
        cases ok
        · exact trivial
        · exact (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => trivial
  · induction k with
    | zero => exact trivial
    | succ _ ih =>
      exact ih.bind fun _ _ => (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ =>
        (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => trivial
  · induction k with
    | zero => exact trivial
    | succ _ ih =>
      exact ih.bind fun res _ => by
        cases res <;> try exact trivial
        refine (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ =>
          (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => ?_
        split <;> first | exact .ite trivial trivial | exact trivial
  · induction k with
    | zero => exact trivial
    | succ _ ih => exact ih.bind fun _ _ => (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => trivial
  · induction k with
    | zero => exact trivial
    | succ _ ih =>
      exact ih.bind fun res _ => by
        cases res <;> try exact trivial
        refine (hq _ _ (by rintro _ _ _ ⟨⟩)).bind fun _ _ => ?_
        split <;> first | exact .ite trivial trivial | exact trivial

private theorem mulProgOk_hComMulPartyHandle {B κ c : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) (hqLen : (hcomMulPartyPort.query (i, x)).length ≤ B)
    (s : HComMulHybridState) (hChal : ChalLenInv κ s) :
    MulProgOk B (fun y => ChalLenInv κ y.2 ∧ (hcomMulPartyPort.reply y.1).length ≤ 128 * B + 530)
      (hComMulPartyHandle c C i x s) := by
  have hNone : (hcomMulPartyPort.reply none).length ≤ 128 * B + 530 := Nat.zero_le _
  have hAb : (hcomMulPartyPort.reply (some .aborted)).length ≤ 128 * B + 530 :=
    le_trans (by decide : (hcomMulPartyPort.reply (some .aborted)).length ≤ 530)
      (Nat.le_add_left _ _)
  have hAndLen : ∀ y : HComAndInput,
      (hcomAndPartyPort.query (i, y)).length ≤ (hcomMulPartyPort.query (i, match y with
        | .commit a b => .commit a b | .openLin a => .openLin a
        | .queryCommit a => .queryCommit a | .queryOpen a => .queryOpen a
        | .proveAnd a b d => .proveAnd a b d | .queryAnd a b d => .queryAnd a b d)).length := by
    intro y
    cases y <;> change (encProd (encFinEnum (Fin 2)) encHComAndInput _).length ≤
        (encProd (encFinEnum (Fin 2)) encHComMulInput _).length <;>
      enc_len [encHComAndInput_apply, encHComAndInput_toSum, encHComMulInput_apply,
        encHComMulInput_toSum, encHComMulInputPayload]
  dsimp only [hComMulPartyHandle]
  refine .ite ⟨hChal, hNone⟩ ?_
  cases x with
  | commit _ _ =>
    exact .ite (MulProgOk.bind ⟨by rintro _ _ _ ⟨⟩, fun _ _ => trivial⟩ fun _ _ =>
      .ite ⟨hChal, hNone⟩ ⟨hChal, hNone⟩) ⟨hChal, hNone⟩
  | openLin _ =>
    exact .ite (MulProgOk.bind ⟨by rintro _ _ _ ⟨⟩, fun _ _ => trivial⟩ fun _ _ =>
      ⟨hChal, hNone⟩) ⟨hChal, hNone⟩
  | queryCommit id =>
    have hq := (hAndLen (.queryCommit id)).trans hqLen
    exact .ite (MulProgOk.bind ⟨by rintro _ _ _ ⟨⟩, fun r hr => hr⟩ fun out hout =>
      ⟨hChal, (len_hcomMulOut_toMul out).trans (by omega)⟩) ⟨hChal, hNone⟩
  | queryOpen ids =>
    have hq := (hAndLen (.queryOpen ids)).trans hqLen
    exact .ite (MulProgOk.bind ⟨by rintro _ _ _ ⟨⟩, fun r hr => hr⟩ fun out hout =>
      ⟨hChal, (len_hcomMulOut_toMul out).trans (by omega)⟩) ⟨hChal, hNone⟩
  | proveAnd a b d =>
    have hq := (hAndLen (.proveAnd a b d)).trans hqLen
    have hab : (encNat a).length + (encNat b).length ≤ B :=
      (show (encNat a).length + (encNat b).length ≤
          (hcomAndPartyPort.query (i, .proveAnd a b d)).length by
        change _ ≤ (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
        enc_len [encHComAndInput_apply, encHComAndInput_toSum]).trans hq
    exact .ite (MulProgOk.bind ⟨fun _ _ _ => fun | rfl => hab, fun _ _ => trivial⟩
      fun _ _ => ⟨hChal, hNone⟩) ⟨hChal, hNone⟩
  | queryAnd a b d =>
    have hq := (hAndLen (.queryAnd a b d)).trans hqLen
    exact .ite (MulProgOk.bind ⟨by rintro _ _ _ ⟨⟩, fun r hr => hr⟩ fun out hout =>
      ⟨hChal, (len_hcomMulOut_toMul out).trans (by omega)⟩) ⟨hChal, hNone⟩
  | reqMul _ _ =>
    exact .ite (.ite (.ite ⟨hChal, hNone⟩ ⟨hChal, hNone⟩)
      (.ite ⟨hChal, hNone⟩ ⟨hChal, hNone⟩)) ⟨hChal, hNone⟩
  | queryMul mId =>
    have hm := (encNat_le_hcomMulPartyQuery (i := i) (.inr rfl)).trans hqLen
    have hsh : ∀ u : Bool, (hcomMulPartyPort.reply (some (.mulShare mId u))).length ≤
        128 * B + 530 := fun u => (length_hcomMulPartyReply_le _).trans (by
      dsimp only
      omega)
    refine .ite (.ite ?_ ?_) ⟨hChal, hNone⟩
    · cases s.p0.outShare mId with
      | some u => exact ⟨hChal, hsh u⟩
      | none => exact ⟨hChal, by split_ifs <;> assumption⟩
    · cases s.p1.outShare mId with
      | some v => exact ⟨hChal, hsh v⟩
      | none => exact ⟨hChal, by split_ifs <;> assumption⟩

private theorem chal_update_inv {κ mId j : ℕ} {f : ℕ → ℕ → Option (List Bool)}
    (hf : ∀ m j' es, f m j' = some es → es.length = mulCheckReps κ)
    {es : List Bool} (hes : es.length = mulCheckReps κ) :
    ∀ m' j' es', Function.update f mId (Function.update (f mId) j (some es)) m' j' = some es' →
      es'.length = mulCheckReps κ := by
  intro m' j' es' h
  rcases eq_or_ne m' mId with rfl | hm
  · rw [Function.update_self] at h
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self] at h
      exact Option.some.inj h ▸ hes
    · rw [Function.update_of_ne hj] at h
      exact hf _ _ _ h
  · rw [Function.update_of_ne hm] at h
    exact hf _ _ _ h

private theorem mulProgOk_qHComAnd_true {B : ℕ} (i : Fin 2) (x : HComAndInput)
    (hp : ∀ a b d, x = .proveAnd a b d → False := by rintro _ _ _ ⟨⟩) :
    MulProgOk B (fun _ => True) (qHComAnd i x) :=
  ⟨fun a b d h => absurd h (hp a b d), fun _ _ => trivial⟩

private theorem mulProgOk_hComMulNetP0 {B κ c : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) (s : HComMulHybridState) (hChal : ChalLenInv κ s) :
    MulProgOk B (fun x => ChalLenInv κ x.2 ∧ (HComMulSimWord.mulNetPort.reply x.1).length ≤ κ + 12)
      (hComMulNetP0 c κ C q s) := by
  have hAck : ChalLenInv κ s ∧ (HComMulSimWord.mulNetPort.reply .ack).length ≤ κ + 12 :=
    ⟨hChal, Nat.le_trans (by decide) (Nat.le_add_left 12 κ)⟩
  have hNone : ChalLenInv κ s ∧
      (HComMulSimWord.mulNetPort.reply (.challenge none)).length ≤ κ + 12 :=
    ⟨hChal, Nat.le_trans (by decide) (Nat.le_add_left 12 κ)⟩
  have hL := mulProgOk_loops (B := B)
  have hq0 (x) (hp : ∀ a b d, x = .proveAnd a b d → False := by rintro _ _ _ ⟨⟩) :=
    mulProgOk_qHComAnd_true (B := B) 0 x hp
  dsimp only [hComMulNetP0]
  refine .ite (by cases q <;> exact hNone) ?_
  cases q with
  | sendChal2 mId j =>
    refine .ite ?_ hNone
    cases hlu : s.p0.chal2 mId j with
    | some es => exact ⟨hChal, len_mulNetR_challenge (hChal.1 mId j es hlu)⟩
    | none =>
      exact .ite ((hq0 _).bind fun _ _ => (hL.2.1 0 _ _).bind fun _ _ => .ite
        (MulProgOk.sample_uniformBits.bind fun es hes =>
          (hL.2.2.1 _ _ es _).bind fun _ _ =>
            ⟨⟨chal_update_inv hChal.1 hes, hChal.2⟩, len_mulNetR_challenge hes⟩) hNone) hNone
  | initR _ =>
    exact .ite ((MulProgOk.sample_true _).bind fun _ _ => (hq0 _).bind fun _ _ => hAck) hAck
  | startOT0 _ _ =>
    refine .ite (by split <;> first
      | exact (MulProgOk.sample_true _).bind fun _ _ => (MulProgOk.sample_true _).bind fun _ _ =>
          (hL.1 0 _ _ _).bind fun _ _ => (hL.1 0 _ _ _).bind fun _ _ =>
          MulProgOk.bind (fun _ => trivial) fun _ _ => hAck
      | exact hAck) hAck
  | respondChal1 _ _ _ => exact .ite ((hL.2.2.1 _ _ _ _).bind fun _ _ => hAck) hAck
  | verifyChal2 _ _ =>
    refine .ite (by split <;> first
      | exact (hL.2.2.2.2.2 _ _ _ _ _ _ _ _ _).bind fun r _ => by cases r <;> exact hAck
      | exact hAck) hAck
  | openD _ =>
    refine .ite (by split <;> first
      | split <;> first | exact (hq0 _).bind fun _ _ => hAck | exact hAck
      | exact hAck) hAck
  | commitU _ =>
    refine .ite (by split <;> first
      | exact .ite ((hq0 _).bind fun _ _ => by
          split <;> first
            | exact (hq0 _).bind fun _ _ => (hq0 _).bind fun _ _ => hAck
            | exact hAck) hAck
      | exact hAck) hAck
  | finish0 _ =>
    refine .ite (by split <;> first
      | exact (hq0 _).bind fun _ _ => by split <;> exact hAck
      | exact hAck) hAck
  | abortParty _ _ => exact .ite (.ite hAck hAck) hAck
  | _ => exact hAck

private theorem mulProgOk_hComMulNetP1 {B κ c : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) (s : HComMulHybridState) (hChal : ChalLenInv κ s) :
    MulProgOk B (fun x => ChalLenInv κ x.2 ∧ (HComMulSimWord.mulNetPort.reply x.1).length ≤ κ + 12)
      (hComMulNetP1 c κ C q s) := by
  have hAck : ChalLenInv κ s ∧ (HComMulSimWord.mulNetPort.reply .ack).length ≤ κ + 12 :=
    ⟨hChal, Nat.le_trans (by decide) (Nat.le_add_left 12 κ)⟩
  have hNone : ChalLenInv κ s ∧
      (HComMulSimWord.mulNetPort.reply (.challenge none)).length ≤ κ + 12 :=
    ⟨hChal, Nat.le_trans (by decide) (Nat.le_add_left 12 κ)⟩
  have hL := mulProgOk_loops (B := B)
  have hq1 (x) (hp : ∀ a b d, x = .proveAnd a b d → False := by rintro _ _ _ ⟨⟩) :=
    mulProgOk_qHComAnd_true (B := B) 1 x hp
  dsimp only [hComMulNetP1]
  refine .ite (by cases q <;> exact hNone) ?_
  cases q with
  | sendChal1 mId j =>
    refine .ite ?_ hNone
    cases hlu : s.p1.chal1 mId j with
    | some es => exact ⟨hChal, len_mulNetR_challenge (hChal.2 mId j es hlu)⟩
    | none =>
      exact .ite (MulProgOk.sample_uniformBits.bind fun es hes =>
        ⟨⟨hChal.1, chal_update_inv hChal.2 hes⟩, len_mulNetR_challenge hes⟩) hNone
  | startOT1 _ _ =>
    refine .ite (by split <;> first
      | exact (MulProgOk.sample_true _).bind fun _ _ =>
          MulProgOk.bind (fun _ => trivial) fun _ _ => hAck
      | exact hAck) hAck
  | commitOT1 _ _ =>
    refine .ite (by split <;> first
      | exact MulProgOk.bind (fun _ => trivial) fun _ _ => by
          split <;> first
            | exact .ite ((hq1 _).bind fun _ _ => (hL.1 1 _ _ _).bind fun _ _ => hAck) hAck
            | exact hAck
      | exact hAck) hAck
  | check0Com _ _ =>
    exact .ite ((hq1 _).bind fun _ _ =>
      (hL.2.1 1 _ _).bind fun _ _ => (hL.2.1 1 _ _).bind fun _ _ => .ite hAck hAck) hAck
  | verifyChal1 _ _ =>
    refine .ite (by split <;> first
      | exact (hL.2.2.2.1 _ _ _ _ _ _ _).bind fun r _ => by cases r <;> exact hAck
      | exact hAck) hAck
  | respondChal2 _ _ _ =>
    refine .ite (by split <;> first
      | exact (hL.2.2.2.1 _ _ _ _ _ _ _).bind fun r _ => by
          cases r <;> first | exact (hL.2.2.2.2.1 _ _ _ _ _ _ _).bind fun _ _ => hAck | exact hAck
      | exact hAck) hAck
  | openE _ =>
    refine .ite (by split <;> first
      | split <;> first | exact (hq1 _).bind fun _ _ => hAck | exact hAck
      | exact hAck) hAck
  | commitV _ =>
    refine .ite (by split <;> first
      | exact .ite ((hq1 _).bind fun _ _ => by
          split <;> first
            | exact (hq1 _).bind fun _ _ => (hq1 _).bind fun _ _ => hAck
            | exact hAck) hAck
      | exact hAck) hAck
  | finish1 _ =>
    refine .ite (by split <;> first
      | exact (hq1 _).bind fun _ _ => (hq1 _).bind fun _ _ => by
          split <;> first | exact .ite hAck hAck | exact hAck
      | exact hAck) hAck
  | abortParty _ _ => exact .ite (.ite hAck hAck) hAck
  | _ => exact hAck

private theorem mulProgOk_hComMulNetHandle {B κ c : ℕ} {C : Finset (Fin 2)}
    (q : MulNetQ) (s : HComMulHybridState) (hChal : ChalLenInv κ s) :
    MulProgOk B (fun x => ChalLenInv κ x.2 ∧ (HComMulSimWord.mulNetPort.reply x.1).length ≤ κ + 12)
      (hComMulNetHandle c κ C q s) := by
  dsimp only [hComMulNetHandle]
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ => exact mulProgOk_hComMulNetP0 _ s hChal
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ => exact mulProgOk_hComMulNetP1 _ s hChal
  | abortParty m p =>
    fin_cases p
    · exact mulProgOk_hComMulNetP0 (.abortParty m 0) s hChal
    · exact mulProgOk_hComMulNetP1 (.abortParty m 1) s hChal

private theorem mem_support_comp_handle_inv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × HComMulInput) ⊕ HComMulCompNetQ}
    {sH : HComMulHybridState} {sR : (IdealSubRouter cap κ C).State} {w s'}
    (hq : (w, s') ∈ (Machine.closeEval
      (((hComMulProtocol cap κ C).handle q).run (sH, sR))).support) :
    ∃ (u : _ × HComMulHybridState) (sR' : (IdealSubRouter cap κ C).State),
      w = u.1 ∧ s' = (u.2, sR') ∧
      (u, sR') ∈ (Machine.closeEval ((IdealSubRouter cap κ C).runFrom
        (((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulIdealNR).inj
          (hComMulHybrid cap κ C)).handle q).run sH) sR)).support := by
  have hce := Machine.closeEval_comp_handle
    (pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulIdealNR).inj
      (hComMulHybrid cap κ C)) (IdealSubRouter cap κ C) q sH sR
  obtain ⟨⟨u, sR'⟩, hu, heq⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp (hce ▸ hq)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨u, sR', rfl, rfl, hu⟩

private theorem hComMulRealNetPort_sub_query_le {B : ℕ} {j : Fin 2}
    {sq : RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j)}
    (hq : ((WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).request
      (.inr (.inr (.sub j sq)))).length ≤ B) :
    ((HComMulSimWord.hcomMulSubRoutedNetPort j).query sq).length ≤ B := by
  dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim_inr,
    HComMulSimWord.hcomMulRealNetPort, HComMulSimWord.hcomMulCompNetPort, WordPort.sum,
    WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv] at hq
  enc_len [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.coe_fn_mk,
    Function.Embedding.coeFn_mk] at hq

private theorem hComMulRealNetPort_sub_reply_le {L : ℕ} {j : Fin 2}
    {sq : RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j)}
    {rJ : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j)}
    (hr : ((HComMulSimWord.hcomMulSubRoutedNetPort j).reply rJ).length ≤ L) :
    ((WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).reply
      (.inr (.inr (.sub j sq))) (.inr (.inr ⟨j, rJ⟩))).length ≤ L + 6 := by
  have hj : (encFinite (Fin 2) j).length < 2 :=
    Nat.lt_of_lt_of_eq (length_encFinite_lt j) (Nat.card_fin 2)
  dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim_inr,
    HComMulSimWord.hcomMulRealNetPort, HComMulSimWord.hcomMulCompNetPort, WordPort.sum,
    WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv]
  simp only [encSum_inr, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Function.Embedding.coeFn_mk, List.length_cons, length_encProd,
    encBits_apply]
  omega

private theorem hComMulProtocol_step_bound (cap : ℕ → ℕ) (B κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (hqLen : ((WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).request
      q).length ≤ B)
    {s s' : (hComMulProtocol cap κ C).State} {r}
    (hs : ChalLenInv κ s.1 ∧ IdealSubInv cap B κ C s.2)
    (hq : (r, s') ∈ (Machine.closeEval
      (((corruptRouter C (hComMulProtocol cap κ C)).handle q).run s)).support) :
    (ChalLenInv κ s'.1 ∧ IdealSubInv cap B κ C s'.2) ∧
      ((WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).reply q
        r).length ≤ 256 * B + 4 * κ + 1024 := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | nq)
  · have hq' := closeEval_corruptRouter_inl C (hComMulProtocol cap κ C) i x s ▸ hq
    supp_cases hq' with ⟨_, rfl, rfl⟩ | ⟨_, hq'⟩
    · exact ⟨hs, Nat.zero_le _⟩
    · obtain ⟨u, sR', rfl, rfl, hu⟩ := mem_support_comp_handle_inv hq'
      have hres := (mulProgOk_hComMulPartyHandle i x hqLen s.1 hs.1).run hs.2 hu
      exact ⟨⟨hres.1.1, hres.2⟩, hres.1.2.trans (by omega)⟩
  · by_cases hi : i ∈ C
    · have hq' := closeEval_corruptRouter_inr_inl_mem C (hComMulProtocol cap κ C) hi x s ▸ hq
      supp_cases hq' with ⟨⟨w, st'⟩, hw, rfl, rfl⟩
      obtain ⟨u, sR', rfl, rfl, hu⟩ := mem_support_comp_handle_inv hw
      have hx : (hcomMulPartyPort.query (i, x)).length ≤ B := by
        change (encSum _ _ (.inl (i, x))).length ≤ B at hqLen
        enc_len at hqLen
      have hres := (mulProgOk_hComMulPartyHandle i x hx s.1 hs.1).run hs.2 hu
      have hlen : (hcomMulPartyPort.reply u.1).length ≤ 128 * B + 530 := hres.1.2
      refine ⟨⟨hres.1.1, hres.2⟩, ?_⟩
      change (encSum _ _ (.inl u.1)).length ≤ _
      enc_len
    · have hq' := closeEval_corruptRouter_inr_inl_notMem C (hComMulProtocol cap κ C) hi x s ▸ hq
      supp_cases hq' with ⟨rfl, rfl⟩
      exact ⟨hs, Nat.le_trans (by decide : (encSum hcomMulPartyPort.reply
        HComMulSimWord.hcomMulCompNetPort.reply (.inl none)).length ≤ 1024) (Nat.le_add_left _ _)⟩
  · have hq' := closeEval_corruptRouter_inr_inr C (hComMulProtocol cap κ C) nq s ▸ hq
    supp_cases hq' with ⟨⟨w, st'⟩, hw, rfl, rfl⟩
    obtain ⟨u, sR', rfl, rfl, hu⟩ := mem_support_comp_handle_inv hw
    cases nq with
    | outer nq =>
      uc_norm! [pkgMultiHybridWrap, StateT.run, Functor.map, StateT.map,
        liftHetMultiParty_bind] at hu
      supp_cases hu with ⟨⟨v, sR''⟩, hv, htail⟩
      uc_norm! [liftHetMultiParty, OracleComp.interpret_pure] at htail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((_root_.PMF.mem_support_pure_iff _ _).mp htail)
      have hres := (mulProgOk_hComMulNetHandle nq s.1 hs.1).run hs.2 hv
      have hlen : (HComMulSimWord.encMulNetR v.1).length ≤ κ + 12 := hres.1.2
      refine ⟨⟨hres.1.1, hres.2⟩, ?_⟩
      dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim_inr,
        HComMulSimWord.hcomMulRealNetPort, HComMulSimWord.hcomMulCompNetPort, WordPort.sum,
        WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv]
      enc_len [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.refl_apply,
        Function.Embedding.coeFn_mk]
    | sub j sq =>
      have hpar := SSP.parFinDep_handle (fun j' => corruptRouter C (hComMulIdealSubs cap j' κ C))
        j (.inr sq) s.2
      dsimp only [StateT.run] at hpar
      uc_norm! [pkgMultiHybridWrap, StateT.run, StateT.lift, IdealSubRouter, hetSessionRouter,
        hpar] at hu
      supp_cases hu with ⟨⟨rJ, sJ'⟩, hrJ, rfl, rfl⟩
      fin_cases j <;> dsimp only
      · obtain ⟨h0', hr'⟩ := fHComAnd_routed_step cap B κ C (.inr sq)
          (hComMulRealNetPort_sub_query_le hqLen) hs.2.1 hrJ
        exact ⟨⟨hs.1, by update_simp using h0',
          (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) sJ' s.2).symm ▸ hs.2.2⟩,
          (hComMulRealNetPort_sub_reply_le hr').trans (by omega)⟩
      · obtain ⟨h1', hr'⟩ := fMulOT_routed_step κ C (.inr sq) hs.2.2 hrJ
        exact ⟨⟨hs.1, by update_simp using hs.2.1,
          (Function.update_self (1 : Fin 2) sJ' s.2).symm ▸ h1'⟩,
          (hComMulRealNetPort_sub_reply_le hr').trans (by omega)⟩

private theorem mulIdealInv_init {cap : ℕ → ℕ} {B κ : ℕ} {C : Finset (Fin 2)}
    {s₀ : (corruptRouter C (hComMulProtocol cap κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C (hComMulProtocol cap κ C)).init.eval.support) :
    ChalLenInv κ s₀.1 ∧ IdealSubInv cap B κ C s₀.2 := by
  change s₀ ∈ ((IdealSubRouter cap κ C).init >>= fun r =>
    (pure ({} : HComMulHybridState) : ProbComp _) >>= fun h => pure (h, r)).eval.support at hs₀
  supp_cases hs₀ with ⟨r, hr, rfl⟩
  have hpi := (ProbComp.mem_support_pi_iff
    (fun j => (corruptRouter C (hComMulIdealSubs cap j κ C)).init) r).mp hr
  have hpure {α : Type} {x a : α} (h : x ∈ (pure a : ProbComp α).eval.support) : x = a :=
    (_root_.PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure a ▸ h)
  have h0 := hpure (α := HComAndState) (a := HComAndState.init (mulExtCap cap κ)) (hpi 0)
  have h1 := hpure (α := MultiSessionState 2 MulOTSID FixedLenOTState)
    (a := { secParam := κ, corrupted := C, sessions := fun _ => none }) (hpi 1)
  exact ⟨⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩,
    (congrArg (fun x => MulStateInv B { hcomAnd := x, corrupt := ∅ }) h0).mpr
      ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by rcases h with h | h <;> cases h)⟩,
    (congrArg (OTLenInv κ) h1).mpr ⟨rfl, fun _ _ h => (by cases h)⟩⟩

private theorem repliesFitOn_of_hComMulProtocol_empty {cap : ℕ → ℕ} {κ b B : ℕ}
    {C : Finset (Fin 2)} {State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR)) α)
    {s₀ : (corruptRouter C (hComMulProtocol cap κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C (hComMulProtocol cap κ C)).init.eval.support)
    (hprog : OracleComp.IsCostBounded
      (WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).requestCost
      prog B)
    (sO : State) :
    RepliesFitOn (corruptRouter C (hComMulProtocol cap κ C)) WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort)
      b (256 * B + 4 * κ + 1024) oracle prog s₀ sO := by
  refine repliesFitOn_of_cost_inv (m := corruptRouter C (hComMulProtocol cap κ C))
    (fun s => ChalLenInv κ s.1 ∧ IdealSubInv cap B κ C s.2)
    (fun q s y hs hq hy => ?_) oracle prog hprog s₀ (mulIdealInv_init hs₀) sO
  obtain ⟨_, _, _, _, hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
  rw [← ProbOracleComp.runWith_eq_run_interpret, runWith_lowerWith_empty] at hmem
  supp_cases hmem with ⟨⟨r, s'⟩, hr, rfl, _⟩
  exact (hComMulProtocol_step_bound cap B κ C q (Nat.le_of_succ_le hq) hs hr).symm

/-- Schedule-independent empty-oracle `RepliesFitOn` certificate for `hComMulWordProtocol cap`: for
every arbitrary capacity schedule `cap : ℕ → ℕ` (without any computability or polynomial-growth
hypothesis), any `IsCostBounded B` program receives replies of length at most
`256 * B + 4 * κ + 1024`, transferred from `hComMulProtocol cap` via
`RepliesFitOn.of_eval_run_eq` and `eval_exec_hComMulWordProtocol_eq`. -/
public theorem repliesFitOn_of_hComMulWordProtocol_empty {cap : ℕ → ℕ} {κ b B : ℕ}
    {C : Finset (Fin 2)} {State : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)} {α : Type}
    (prog : ProbOracleComp
      (protocolSpec 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR)) α)
    {s₀ : (corruptRouter C (hComMulWordProtocol cap κ C)).State}
    (hs₀ : s₀ ∈ (corruptRouter C (hComMulWordProtocol cap κ C)).init.eval.support)
    (hprog : OracleComp.IsCostBounded
      (WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort).requestCost
      prog B)
    (sO : State) :
    RepliesFitOn (corruptRouter C (hComMulWordProtocol cap κ C)) WordInterface.empty
      (WordInterface.protocol hcomMulPartyPort HComMulSimWord.hcomMulRealNetPort)
      b (256 * B + 4 * κ + 1024) oracle prog s₀ sO :=
  RepliesFitOn.of_eval_run_eq
    (fun p => by
      simpa only [exec_dummyAdversary] using
        eval_exec_hComMulWordProtocol_eq cap (dummyAdversary 2 _ _) C (fun _ _ => p) κ [])
    hs₀ fun _ hs₂ => repliesFitOn_of_hComMulProtocol_empty prog hs₂ hprog sO

end Cslib.Crypto.Protocols.UC
