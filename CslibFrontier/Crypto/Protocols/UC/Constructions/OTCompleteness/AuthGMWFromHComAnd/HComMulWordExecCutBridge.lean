/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# State-Invariant and Reply-Cap Bridge for `HComMulWordOfHCom2OTExecCut`

Provides the `cap`-independent trace/state-invariant reply-length bounds for `fHComMulWord`
and the polynomial reply-cap `RunFits` bridge for `hComMulWordProtocolOfHCom2OT` used by
`HComMulWordOfHCom2OTExecCut` (#1212, #10521).

## Scope and model boundary

* **Model:** Two-party, static-corruption, pull-based, uniform strict-PPT word-port UC over
  `(fHCom2Word, fot Bool)` with no computational hardness assumption and no claimed equivalence to
  interactive Turing machine UC [Canetti2020].

## Main results

* `Cslib.Crypto.Protocols.UC.repliesFitOn_of_fHComMulWord_empty`: `cap`-independent
  `RepliesFitOn` certificate for `fHComMulWord` along any cost-bounded `(S, Z)` composition.
* `Cslib.Crypto.Protocols.UC.exists_polyReplyCap_hComMulWordOfHCom2OT`: produces a polynomial reply
  cap certifying `RunFits` for both the `(fHCom2Word, fot Bool)` real execution and the lifted
  `hComMulWordProtocolOfHCom2` hybrid execution.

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

/-! ### 2. Polynomial reply-cap `RunFits` certificate for `hComMulWordProtocolOfHCom2OT` -/

private theorem cap_eval_le_of_poly {cap : EnvParam → ℕ} {c d κ rc₀ auxLen : ℕ}
    (hcd : ∀ x, (encUnary (cap x)).length ≤ c * ((encEnvParam x).length + 1) ^ d)
    {z : List Bool} (hz : z.length ≤ auxLen) :
    cap ⟨κ, rc₀, z⟩ ≤ c * (4 * κ + 4 * rc₀ + 2 * auxLen + 17) ^ d := by
  have hle : (encEnvParam ⟨κ, rc₀, z⟩).length + 1 ≤ 4 * κ + 4 * rc₀ + 2 * auxLen + 17 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  have hcap : cap ⟨κ, rc₀, z⟩ ≤ c * ((encEnvParam ⟨κ, rc₀, z⟩).length + 1) ^ d := by
    simpa only [encUnary_apply, List.length_replicate] using hcd ⟨κ, rc₀, z⟩
  exact hcap.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle d))

/-- Construct a uniform polynomial reply cap `rc : ℕ → ℕ` certifying `RunFits` on the support
of `draw κ` for both the `(fHCom2Word, fot Bool)` real execution and the lifted
`(fHCom2Word, fMulOTWord)` execution with `hComMulWordSlotSimOfOT`. -/
public theorem exists_polyReplyCap_hComMulWordOfHCom2OT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R}
    (hA : (hComMulOfHCom2OTSource control).Eligible control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (hZ : Z.IsPPT hcomMulPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost (Z κ z) (B (κ, z)))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ rc : ℕ → ℕ, PolynomiallyBounded rc ∧
      (absorbAdversary C A Z).IsPPT hcomMulPartyPort hComMulOfHCom2OTRealNetPort ∧
      ∀ κ z, z ∈ (draw κ).eval.support →
        (∀ s ∈ (corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).init.eval.support,
          RunFits (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort)
            (fun q st => Machine.closeEval
              (((corruptRouter C (hComMulWordProtocolOfHCom2OT cap κ C)).handle q).run st))
            (rc κ) (absorbAdversary C A Z κ z) s) ∧
        (∀ s ∈ (execMachine (hComMulWordProtocolOfHCom2 cap)
            hComMulWordSlotSimOfOT κ C).init.eval.support,
          RunFits (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort)
            (fun q st => Machine.closeEval
              (((execMachine (hComMulWordProtocolOfHCom2 cap)
                hComMulWordSlotSimOfOT κ C).handle q).run st))
            (rc κ) (absorbAdversary C A Z κ z) s) := by
  let Zabs := absorbAdversary C A Z
  have hcostAbs := hasPolyRequestCost_absorbAdversary hcomMulPartyPort
    hComMulOfHCom2OTRealNetPort control hA.2.requestCostBounded C Z hcost
  have hZabs : Zabs.IsPPT hcomMulPartyPort hComMulOfHCom2OTRealNetPort :=
    hZ.absorbAdversary_of_reachable hA.1 C
      ((hA.1.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Z hcost)
  obtain ⟨rb₀, hrb₀, _, hrun₀⟩ := Computational.exists_polyRuntimeSchedule hZabs hdraw (fun _ => 0)
    (.const 0)
  obtain ⟨cap₁, hcap₁P, hfit₁⟩ := ((hComMulWordProtocolOfHCom2OT_isPPT hcap).corruptRouter
    (WordPort.computable_partyIndex hcomMulIn)).replyCapOn_of_cost C Zabs hcostAbs
  have hS₀adm := steadyAdversaryAdmissible_hComMulWordSlotSimOfOT
  obtain ⟨certS₀, _⟩ := hS₀adm.steady
  have hS₀ppt : hComMulWordSlotSimOfOT.IsPPT
      hComMulOfHCom2RealNetPort hComMulOfHCom2OTRealNetPort := ⟨certS₀⟩
  obtain ⟨capS₀, hcapS₀P, hfitS₀⟩ :=
    (hS₀ppt.liftAdversary (party := hcomMulPartyPort)).replyCapOn_of_cost C Zabs hcostAbs
  have hcostAbs2 := hasPolyRequestCost_absorbAdversary hcomMulPartyPort hComMulOfHCom2RealNetPort
    hComMulOfHCom2OTRealNetPort hS₀adm.requestCostBounded C Zabs hcostAbs
  obtain ⟨cap₂, hcap₂P, hfit₂⟩ := ((hComMulWordProtocolOfHCom2_isPPT hcap).corruptRouter
    (WordPort.computable_partyIndex hcomMulIn)).replyCapOn_of_cost C _ hcostAbs2
  obtain ⟨c₂, d₂, hcd₂⟩ := hcap₂P.polyBounded_length.exists_le
  let L₂ : ℕ → ℕ := fun κ => c₂ * (4 * κ + 4 * 0 + 2 * (rb₀ κ).auxLen + 17) ^ d₂
  obtain ⟨c₁, d₁, hcd₁⟩ := hcap₁P.polyBounded_length.exists_le
  obtain ⟨cS₀, dS₀, hcdS₀⟩ := hcapS₀P.polyBounded_length.exists_le
  let rc : ℕ → ℕ := fun κ =>
    max (c₁ * (4 * κ + 4 * 0 + 2 * (rb₀ κ).auxLen + 17) ^ d₁)
      (cS₀ * (4 * κ + 4 * L₂ κ + 2 * (rb₀ κ).auxLen + 17) ^ dS₀)
  have hrcP : PolynomiallyBounded rc := by
    have haux := hrb₀.auxLen_poly
    fun_prop
  refine ⟨rc, hrcP, hZabs, fun κ z hz => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · exact RunFits.of_repliesFitOn_empty
      ((hfit₁ ⟨κ, 0, z⟩ _ (fun _ _ => pure (default, ())) () s hs).mono_cap
        ((cap_eval_le_of_poly hcd₁ ((hrun₀ κ).2.2 z hz)).trans (le_max_left _ _)))
  · have hz₀ : z.length ≤ (rb₀ κ).auxLen := (hrun₀ κ).2.2 z hz
    obtain ⟨hsA, hsP⟩ := mem_support_execMachine_init hs
    have hfit2_rf := RunFits.of_sample_bind (RunFits.of_repliesFitOn_empty
      ((hfit₂ ⟨κ, 0, z⟩ _ (fun _ _ => pure (default, ())) () s.2 hsP).mono_cap
        (cap_eval_le_of_poly hcd₂ hz₀))) s.1 hsA
    rw [← bind_pure_comp] at hfit2_rf
    exact RunFits.of_comp_reachable
      ((hfitS₀ ⟨κ, L₂ κ, z⟩ _ _ s.2 s.1 hsA).mono_cap
        ((cap_eval_le_of_poly hcdS₀ hz₀).trans (le_max_right _ _)))
      (RunFits.of_bind hfit2_rf).1

end Cslib.Crypto.Protocols.UC
