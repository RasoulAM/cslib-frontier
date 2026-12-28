/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
import CslibFrontier.Crypto.Protocols.UC.HetMultiSession.Execution
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot

/-!
# Closed Evaluation of Subroutine and Relay Calls for `authGMWBCRelay`

Evaluation laws comparing `authGMWWordProtocolOfBC n cap` and `authGMWWordProtocol n cap` over the
abstract subroutine family `authGMWSubFamily n cap` (`#1212`). Because `fHComMulWord` is not
exposed in its module while `fHComMul` and `fMultiHCom` are exposed, `eval_exec_bcProto_eq_abs` and
`eval_exec_oldProto_eq_abs` first replace `authGMWSubFamilyWord` by `authGMWSubFamily` via
`eval_exec_authGMWSubFamilyWord_eq` without unfolding `fHComMulWord`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.absBCSubFamily`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.absBCProto`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.absOldProto`: protocol variants backed by
  `authGMWSubFamily`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.SlotStates`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.slots`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.initSub`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.pairState`: subroutine state views.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSubs`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay`: closed `PMF` evaluators.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.eval_exec_bcProto_eq_abs`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.eval_exec_oldProto_eq_abs`: exact execution bridges to
  `authGMWSubFamily`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_liftAuthGMWSubs`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_broadcast`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_outer`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_sub`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_queryMul`: single-call evaluation laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState

/-! ### Abstract-subroutine protocol variants -/

/-- Subroutine family of `authGMWHybridWordOfBC n cap` with `fMultiBCWord` at slot `0` and the
abstract `authGMWSubFamily n cap` on the tail slots. -/
@[expose] def absBCSubFamily (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 2)) →
    Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWBCSubBackQ n j) (AuthGMWBCSubBackR n j) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
    (authGMWSubFamily n cap)

/-- `authGMWHybridWordOfBC n cap` composed with `absBCSubFamily n cap`. -/
@[expose] def absBCProto (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap) (absBCSubFamily n cap)

/-- `authGMWHybridWord n cap` composed with the abstract `authGMWSubFamily n cap`. -/
@[expose] def absOldProto (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput (AuthGMWCompNetQ n) (AuthGMWCompNetR n) :=
  composeHetFamily (authGMWHybridWord n cap) (authGMWSubFamily n cap)

/-- `authGMWWordProtocolOfBC` and `absBCProto` have identical execution distributions. -/
theorem eval_exec_bcProto_eq_abs {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfBC n cap) A C Z κ z).eval =
      (exec (absBCProto n cap) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWordOfBC n cap)
    (Fin.cases (fun _ => rfl) fun j D =>
      eval_exec_authGMWSubFamilyWord_eq n cap j (dummyAdversary n _ _) C D κ [])
    A Z z

/-- `authGMWWordProtocol` and `absOldProto` have identical execution distributions. -/
theorem eval_exec_oldProto_eq_abs {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocol n cap) A C Z κ z).eval =
      (exec (absOldProto n cap) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWord n cap)
    (fun j D => eval_exec_authGMWSubFamilyWord_eq n cap j (dummyAdversary n _ _) C D κ [])
    A Z z

/-- Read the `HComMulState` of pairwise session `e` from `AuthGMWSubState`. -/
@[expose] def pairState {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (sub : AuthGMWSubState n cap κ C) (e : Fin (pairCount n)) : HComMulState :=
  sub e.succ

/-- `pairState` after updating slot `0` (`fMultiHCom`) is unchanged. -/
theorem pairState_update_zero {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (sub : AuthGMWSubState n cap κ C) (s₀ : (authGMWSubFamily n cap 0 κ C).State)
    (e : Fin (pairCount n)) :
    pairState (Function.update sub 0 s₀) e = pairState sub e :=
  Function.update_of_ne (Fin.succ_ne_zero e) s₀ sub

/-- `pairState` after updating pairwise slot `e.succ`. -/
theorem pairState_update_succ {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (sub : AuthGMWSubState n cap κ C) (e e' : Fin (pairCount n)) (s : HComMulState) :
    pairState (Function.update sub e.succ s) e' = if e' = e then s else pairState sub e' := by
  by_cases h : e' = e
  · subst h
    rw [ite_eq_left rfl]
    exact Function.update_self e'.succ s sub
  · rw [ite_eq_right h]
    exact Function.update_of_ne (fun hs => h (Fin.succ_inj.mp hs)) s sub

/-- `replySub j` extracts the payload of a matching `.inr ⟨j, r⟩` reply. -/
theorem replySub_self {n : ℕ} (j : Fin (pairCount n + 1))
    (r : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)) :
    replySub j (.inr ⟨j, r⟩) = r :=
  dite_eq_left rfl

section Eval

variable {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) {α β : Type}

/-! ### Tail subroutine sessions (`authGMWSubFamily`) -/

/-- Distribution of a program calling the abstract subroutine family `authGMWSubFamily n cap`. -/
@[expose] noncomputable def runSubs (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (sub : AuthGMWSubState n cap κ C) : PMF (α × AuthGMWSubState n cap κ C) :=
  Machine.closeEval ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom
    (liftHetMultiParty prog) sub)

/-- `runSubs` on a pure value returns that value without changing `sub`. -/
theorem runSubs_pure (a : α) (sub : AuthGMWSubState n cap κ C) :
    runSubs cap κ C (pure a) sub = PMF.pure (a, sub) :=
  Machine.closeEval_pure _

/-- `runSubs` distributes over monadic bind. -/
theorem runSubs_bind (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (k : α → ProbOracleComp (AuthGMWSubSpec n) β) (sub : AuthGMWSubState n cap κ C) :
    runSubs cap κ C (prog >>= k) sub =
      (runSubs cap κ C prog sub).bind fun y => runSubs cap κ C (k y.1) y.2 :=
  (congrArg (fun p => Machine.closeEval
    ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom p sub))
      (liftHetMultiParty_bind prog k)).trans (Machine.closeEval_runFrom_bind _ _ _ _)

/-- `runSubs` commutes with mapping the result. -/
theorem runSubs_map (f : α → β) (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (sub : AuthGMWSubState n cap κ C) :
    runSubs cap κ C (f <$> prog) sub = (runSubs cap κ C prog sub).map fun y => (f y.1, y.2) :=
  (congrArg (fun p => Machine.closeEval
    ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom p sub))
      (liftHetMultiParty_map f prog)).trans
    (Machine.closeEval_runFrom_map (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C)
      f (liftHetMultiParty prog) sub)

/-- `runSubs` evaluates a pure probabilistic sample without touching `sub`. -/
theorem runSubs_sample (p : ProbComp α) (sub : AuthGMWSubState n cap κ C) :
    runSubs cap κ C (ProbOracleComp.sample p) sub = p.eval.map fun a => (a, sub) :=
  (congrArg (fun q => Machine.closeEval
    ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).runFrom q sub))
      (liftHetMultiParty_sample p)).trans
    (Machine.closeEval_runFrom_sample (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C)
      p sub)

/-- `runSubs` on a single subroutine party-port call updates only that session. -/
theorem runSubs_query (j : Fin (pairCount n + 1)) (i : Fin n) (x : AuthGMWSubIn n j)
    (sub : AuthGMWSubState n cap κ C) :
    runSubs cap κ C (ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨j, i, x⟩) sub =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inl (i, x))).run (sub j))).map fun y => (y.1, Function.update sub j y.2) :=
  (congrArg Machine.closeEval (Machine.runFrom_query
    (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C) ⟨j, .inl (i, x)⟩ sub)).trans
      (Machine.closeEval_map _ _)

/-- Every output value in the support of `runSubs` lies in `OracleComp.support prog`. -/
theorem mem_support_of_runSubs (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (sub : AuthGMWSubState n cap κ C) {y : α × AuthGMWSubState n cap κ C}
    (hy : y ∈ (runSubs cap κ C prog sub).support) : y.1 ∈ OracleComp.support prog := by
  induction prog using ProbOracleComp.induction generalizing sub with
  | pure a =>
    rw [runSubs_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    simp
  | sample_bind k cont ih =>
    rw [runSubs_bind, runSubs_sample, PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨r, sub'⟩, _, hr⟩ := hy
    rw [ProbOracleComp.sample_unifFin, OracleComp.support, OracleComp.mem_supportWith_bind_iff]
    exact ⟨r, by simp, ih r sub' hr⟩
  | query_bind q cont ih =>
    rw [runSubs_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨r, sub'⟩, _, hr⟩ := hy
    rw [OracleComp.support, OracleComp.mem_supportWith_bind_iff]
    exact ⟨r, by simp, ih r sub' hr⟩

/-- Party input `(i, x)` to the embedded pairwise `fHComMul` session `e`. -/
@[expose] def pairInput (e : Fin (pairCount n)) (i : Fin n) (x : HComMulInput)
    (s : HComMulState) : Option HComMulOutput × HComMulState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => s.stepInput role x
  | none => (none, s)

/-- Closed evaluation of a party input to pairwise session `e.succ`. -/
theorem closeEval_pairInput (e : Fin (pairCount n)) (i : Fin n) (x : HComMulInput)
    (s : HComMulState) :
    Machine.closeEval (((authGMWSubFamily n cap e.succ κ C).handle (.inl (i, x))).run s) =
      PMF.pure (pairInput e i x s) := by
  change Machine.closeEval (((Protocol.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
    (fHComMul (authGMWPairCap cap)).toProtocol κ C).handle (.inl (i, x))).run s) = _
  dsimp only [Protocol.embedPair, IdealFunctionality.toProtocol, fHComMul, StateT.run, pairInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact Machine.closeEval_pure _
  | some _ => exact Machine.closeEval_sample _

/-- Closed evaluation of `authGMWQueryPair` from an honest party `i ∉ C`. -/
theorem runSubs_queryPair_honest {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) (x : HComMulInput)
    (sub : AuthGMWSubState n cap κ C) :
    let e := findPair i j hne
    let res := (pairState sub e).stepInput (pairRoleOf i j) x
    runSubs cap κ C (authGMWQueryPair i j hne x) sub =
      PMF.pure (res.1, Function.update sub e.succ res.2) := by
  dsimp only [authGMWQueryPair]
  let e := findPair i j hne
  refine (runSubs_query cap κ C e.succ i x sub).trans ?_
  have hstep : Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle
      (.inl (i, x))).run (sub e.succ)) =
      PMF.pure ((pairState sub e).stepInput (pairRoleOf i j) x) := by
    refine (closeEval_corruptRouter_inl C (authGMWSubFamily n cap e.succ κ C) i x
      (sub e.succ)).trans ((ite_eq_right hi).trans ?_)
    refine (closeEval_pairInput cap κ C e i x (pairState sub e)).trans ?_
    dsimp only [pairInput, e]
    rw [pairIndex_findPair_self hne]
  exact (congrArg (PMF.map _) hstep).trans (PMF.pure_map _ _)

/-! ### Broadcast and tail slots (`absBCSubFamily`) -/

/-- States of the subroutine slots of `absBCProto n cap`. -/
abbrev SlotStates : Type := (j : Fin (pairCount n + 2)) → (absBCSubFamily n cap j κ C).State

/-- Place a broadcast state at slot `0` and `AuthGMWSubState` on the tail slots `j.succ`. -/
@[expose] def slots (bc : MultiBCState n) (sub : AuthGMWSubState n cap κ C) :
    SlotStates cap κ C :=
  Fin.cons (α := fun j => (absBCSubFamily n cap j κ C).State) bc sub

/-- Initial state of `authGMWSubFamily n cap` at `(κ, C)`. -/
@[expose] def initSub : AuthGMWSubState n cap κ C :=
  Fin.cons (α := fun j => (authGMWSubFamily n cap j κ C).State)
    (MultiHComState.init n (authGMWMultiCap n cap κ) (decide C.Nonempty))
    fun e => HComMulState.init (authGMWPairCap cap κ)
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C)

/-- Distribution of a program calling the subroutine slots of `absBCProto n cap`. -/
@[expose] noncomputable def runSlots (prog : ProbOracleComp (AuthGMWBCSubSpec n) α)
    (sl : SlotStates cap κ C) : PMF (α × SlotStates cap κ C) :=
  Machine.closeEval ((hetSessionRouter C fun j => absBCSubFamily n cap j κ C).runFrom
    (liftHetMultiParty prog) sl)

/-- `runSlots` on a pure value returns that value without changing `sl`. -/
theorem runSlots_pure (a : α) (sl : SlotStates cap κ C) :
    runSlots cap κ C (pure a) sl = PMF.pure (a, sl) :=
  Machine.closeEval_pure _

/-- `runSlots` distributes over monadic bind. -/
theorem runSlots_bind (prog : ProbOracleComp (AuthGMWBCSubSpec n) α)
    (k : α → ProbOracleComp (AuthGMWBCSubSpec n) β) (sl : SlotStates cap κ C) :
    runSlots cap κ C (prog >>= k) sl =
      (runSlots cap κ C prog sl).bind fun y => runSlots cap κ C (k y.1) y.2 :=
  (congrArg (fun p => Machine.closeEval
    ((hetSessionRouter C fun j => absBCSubFamily n cap j κ C).runFrom p sl))
      (liftHetMultiParty_bind prog k)).trans (Machine.closeEval_runFrom_bind _ _ _ _)

/-- An honest input to slot `0` is one pure step of `MultiBCState.onInput`. -/
theorem runSlots_broadcast {i : Fin n} (hi : i ∉ C) (sid : MultiBCSid n)
    (x : BroadcastInput (List Bool)) (bc : MultiBCState n) (sub : AuthGMWSubState n cap κ C) :
    runSlots cap κ C (qAuthGMWBC i sid x) (slots cap κ C bc sub) =
      PMF.pure ((bc.onInput i (sid, x)).1, slots cap κ C (bc.onInput i (sid, x)).2 sub) := by
  have hstep : Machine.closeEval (((corruptRouter C
      (absBCSubFamily n cap 0 κ C)).handle (.inl (i, (sid, x)))).run bc) =
        PMF.pure (bc.onInput i (sid, x)) :=
    (closeEval_corruptRouter_inl C (absBCSubFamily n cap 0 κ C) i (sid, x) bc).trans
      ((ite_eq_right hi).trans (Machine.closeEval_sample _))
  have hq := (congrArg Machine.closeEval (Machine.runFrom_query
    (hetSessionRouter C fun j => absBCSubFamily n cap j κ C) ⟨0, .inl (i, (sid, x))⟩
      (slots cap κ C bc sub))).trans ((Machine.closeEval_map _ _).trans
        (congrArg (PMF.map _) hstep))
  refine hq.trans ((PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext rfl ?_)))
  exact Fin.update_cons_zero (α := fun j => (absBCSubFamily n cap j κ C).State) bc sub _

/-- A lifted tail-slot program runs on `slots bc sub` identically to `runSubs` on `sub`. -/
theorem runSlots_liftAuthGMWSubs (prog : ProbOracleComp (AuthGMWSubSpec n) α)
    (bc : MultiBCState n) (sub : AuthGMWSubState n cap κ C) :
    runSlots cap κ C (liftAuthGMWSubs prog) (slots cap κ C bc sub) =
      (runSubs cap κ C prog sub).map fun y => (y.1, slots cap κ C bc y.2) := by
  let R' := hetSessionRouter C fun j => absBCSubFamily n cap j κ C
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  have hrun : ∀ (p : ProbOracleComp (AuthGMWSubSpec n) α) (s : AuthGMWSubState n cap κ C),
      R'.runFrom (liftHetMultiParty (liftAuthGMWSubs p)) (slots cap κ C bc s) =
        (fun y => (y.1, slots cap κ C bc y.2)) <$> R.runFrom (liftHetMultiParty p) s := by
    intro p
    induction p using OracleComp.induction with
    | pure _ =>
      intro _
      rfl
    | query_bind q cont ih =>
      intro s
      rcases q with k | ⟨j, i, x⟩
      · refine (Machine.runFrom_coin_bind R' k
          (fun a => liftHetMultiParty (liftAuthGMWSubs (cont a)))
          (slots cap κ C bc s)).trans (Eq.trans ?_ (congrArg (_ <$> ·)
            (Machine.runFrom_coin_bind R k (fun a => liftHetMultiParty (cont a)) s).symm))
        exact (bind_congr fun a => ih a s).trans (map_bind _ _ _).symm
      · let P := (corruptRouter C (authGMWSubFamily n cap j κ C)).handle (.inl (i, x))
        refine (Machine.runFrom_call_bind R' ⟨j.succ, .inl (i, x)⟩
          (fun a => liftHetMultiParty (liftAuthGMWSubs (cont a))) (slots cap κ C bc s)).trans
            (Eq.trans ?_ (congrArg (_ <$> ·) (Machine.runFrom_call_bind R ⟨j, .inl (i, x)⟩
              (fun a => liftHetMultiParty (cont a)) s).symm))
        refine Eq.trans ?_ (map_bind _ _ _).symm
        change ((fun y => (y.1, Function.update (slots cap κ C bc s) j.succ y.2)) <$>
            P.run (s j) >>= fun y => R'.runFrom (liftHetMultiParty
              (liftAuthGMWSubs (cont y.1))) y.2) =
          ((fun y => (y.1, Function.update s j y.2)) <$> P.run (s j) >>= fun y =>
            (fun y => (y.1, slots cap κ C bc y.2)) <$> R.runFrom (liftHetMultiParty (cont y.1)) y.2)
        refine (bind_map_left _ _ _).trans (Eq.trans ?_ (bind_map_left _ _ _).symm)
        refine bind_congr fun y => Eq.trans ?_ (ih y.1 (Function.update s j y.2))
        exact congrArg (R'.runFrom _) (Fin.cons_update
          (α := fun j => (absBCSubFamily n cap j κ C).State) bc s j y.2).symm
  exact (congrArg Machine.closeEval (hrun prog sub)).trans (Machine.closeEval_map _ _)

/-! ### Single-activation and initial-state laws for `absBCProto` and `absOldProto` -/

/-- Closed outer-network activation of `corruptRouter C (absBCProto n cap κ C)`. -/
theorem closeEval_absBC_outer (q : AuthGMWBCNetQ n) (st : AuthGMWBCWordState n)
    (sl : SlotStates cap κ C) :
    Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (st, sl)) =
      (runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C q st) sl).map
        fun ((r, st'), sl') => (.inr (.inl r), (st', sl')) :=
  closeEval_corruptRouter_composeHetFamily_outer (authGMWHybridWordOfBC n cap)
    (absBCSubFamily n cap) κ C q st sl

private theorem closeEval_absBC_sub (j : Fin (pairCount n + 2))
    (q : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j))
    (st : AuthGMWBCWordState n) (sl : SlotStates cap κ C) :
    Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle
        (.inr (.inr (.sub j q)))).run (st, sl)) =
      (Machine.closeEval (((corruptRouter C (absBCSubFamily n cap j κ C)).handle
        (.inr q)).run (sl j))).map
          fun y => (.inr (.inr ⟨j, y.1⟩), (st, Function.update sl j y.2)) :=
  closeEval_corruptRouter_composeHetFamily_sub (authGMWHybridWordOfBC n cap)
    (absBCSubFamily n cap) κ C j q st sl

private theorem closeEval_bc_subNet (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
    (bc : MultiBCState n) :
    Machine.closeEval (((corruptRouter C (absBCSubFamily n cap 0 κ C)).handle (.inr q)).run bc) =
      PMF.pure (routedPure C MultiBCState.onInput MultiBCState.onBackdoor q bc) := by
  rcases q with ⟨i, x⟩ | bq
  · rw [routedPure_inl]
    split_ifs with hi
    · exact (closeEval_corruptRouter_inr_inl_mem C (absBCSubFamily n cap 0 κ C) hi x bc).trans
        ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _))
    · exact closeEval_corruptRouter_inr_inl_notMem C (absBCSubFamily n cap 0 κ C) hi x bc
  · exact (closeEval_corruptRouter_inr_inr C (absBCSubFamily n cap 0 κ C) bq bc).trans
      ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (PMF.pure_map _ _))

/-- Closed slot-`0` (`fMultiBCWord`) network activation of
`corruptRouter C (absBCProto n cap κ C)`. -/
theorem closeEval_absBC_sub0 (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
    (st : AuthGMWBCWordState n) (s : AuthGMWBCRelayState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle
        (.inr (.inr (.sub 0 q)))).run (st, slots cap κ C s.bc sub)) =
      PMF.pure (.inr (.inr ⟨0, (relayBroadcast C q s).1⟩),
        (st, slots cap κ C (relayBroadcast C q s).2.bc sub)) :=
  (closeEval_absBC_sub cap κ C 0 q st (slots cap κ C s.bc sub)).trans
    ((congrArg (PMF.map _) (closeEval_bc_subNet cap κ C q s.bc)).trans
      ((PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl
        (Fin.update_cons_zero (α := fun k => (absBCSubFamily n cap k κ C).State) s.bc sub _))))))

/-- Closed tail-slot (`j.succ`) network activation of `corruptRouter C (absBCProto n cap κ C)`. -/
theorem closeEval_absBC_sub_succ (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (st : AuthGMWBCWordState n) (bc : MultiBCState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle
        (.inr (.inr (.sub j.succ q)))).run (st, slots cap κ C bc sub)) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr q)).run (sub j))).map fun y =>
          (.inr (.inr ⟨j.succ, y.1⟩), (st, slots cap κ C bc (Function.update sub j y.2))) :=
  (closeEval_absBC_sub cap κ C j.succ q st (slots cap κ C bc sub)).trans
    (congrArg (PMF.map · _) (funext fun y => Prod.ext rfl (Prod.ext rfl
      (Fin.cons_update (α := fun k => (absBCSubFamily n cap k κ C).State) bc sub j y.2).symm)))

/-- Closed party-port activation of `absBCProto n cap κ C`. -/
theorem closeEval_absBC_party (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWBCWordState n)
    (sl : SlotStates cap κ C) :
    Machine.closeEval (((absBCProto n cap κ C).handle (.inl (i, x))).run (st, sl)) =
      if i ∈ C then PMF.pure (none, (st, sl))
      else PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        ({ st with party := Function.update st.party i ((st.party i).stepInput (cap κ) i x).2 },
          sl)) := by
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  dsimp only [pkgMultiHybridWrap, authGMWHybridWordOfBC, StateT.run]
  split_ifs <;> exact PMF.pure_map _ _

/-- Closed honest party-port activation of `corruptRouter C (absBCProto n cap κ C)`. -/
theorem closeEval_absBC_party_honest {i : Fin n} (hi : i ∉ C) (x : AuthGMWInput n)
    (st : AuthGMWBCWordState n) (sl : SlotStates cap κ C) :
    Machine.closeEval (((corruptRouter C (absBCProto n cap κ C)).handle (.inl (i, x))).run
        (st, sl)) =
      PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        ({ st with party := Function.update st.party i ((st.party i).stepInput (cap κ) i x).2 },
          sl)) :=
  (closeEval_corruptRouter_inl C (absBCProto n cap κ C) i x (st, sl)).trans
    ((ite_eq_right hi).trans ((closeEval_absBC_party cap κ C i x st sl).trans (ite_eq_right hi)))

/-- Closed outer-network activation of `corruptRouter C (absOldProto n cap κ C)`. -/
theorem closeEval_absOld_outer (q : AuthGMWNetQ n) (st : HybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (absOldProto n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (st, sub)) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C q st) sub).map
        fun ((r, st'), sub') => (.inr (.inl r), (st', sub')) :=
  closeEval_corruptRouter_composeHetFamily_outer (authGMWHybridWord n cap)
    (authGMWSubFamily n cap) κ C q st sub

/-- Closed subroutine-network activation of `corruptRouter C (absOldProto n cap κ C)`. -/
theorem closeEval_absOld_sub (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (st : HybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (absOldProto n cap κ C)).handle
        (.inr (.inr (.sub j q)))).run (st, sub)) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr q)).run (sub j))).map
          fun y => (.inr (.inr ⟨j, y.1⟩), (st, Function.update sub j y.2)) :=
  closeEval_corruptRouter_composeHetFamily_sub (authGMWHybridWord n cap)
    (authGMWSubFamily n cap) κ C j q st sub

private theorem closeEval_absOld_party (i : Fin n) (x : AuthGMWInput n) (st : HybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((absOldProto n cap κ C).handle (.inl (i, x))).run (st, sub)) =
      if i ∈ C then PMF.pure (none, (st, sub))
      else PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        (st.updParty i ((st.party i).stepInput (cap κ) i x).2, sub)) := by
  refine (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _).trans ?_
  dsimp only [pkgMultiHybridWrap, authGMWHybridWord, StateT.run]
  split_ifs <;> exact PMF.pure_map _ _

/-- Closed honest party-port activation of `corruptRouter C (absOldProto n cap κ C)`. -/
theorem closeEval_absOld_party_honest {i : Fin n} (hi : i ∉ C) (x : AuthGMWInput n)
    (st : HybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (absOldProto n cap κ C)).handle (.inl (i, x))).run
        (st, sub)) =
      PMF.pure (((st.party i).stepInput (cap κ) i x).1,
        (st.updParty i ((st.party i).stepInput (cap κ) i x).2, sub)) :=
  (closeEval_corruptRouter_inl C (absOldProto n cap κ C) i x (st, sub)).trans
    ((ite_eq_right hi).trans ((closeEval_absOld_party cap κ C i x st sub).trans (ite_eq_right hi)))

/-- Initial-state distribution of `corruptRouter C (absBCProto n cap κ C)`. -/
theorem eval_init_absBC :
    (corruptRouter C (absBCProto n cap κ C)).init.eval =
      PMF.pure (({} : AuthGMWBCWordState n),
        slots cap κ C (MultiBCState.init (authGMWBCCap n cap κ) 1 C) (initSub cap κ C)) := by
  let sl := slots cap κ C (MultiBCState.init (authGMWBCCap n cap κ) 1 C) (initSub cap κ C)
  have hsub : (hetSessionRouter C fun j => absBCSubFamily n cap j κ C).init =
      OracleComp.pi fun j => (pure (sl j) : ProbComp _) :=
    congrArg OracleComp.pi (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  change ((hetSessionRouter C fun j => absBCSubFamily n cap j κ C).init >>= fun sP =>
    pure (({} : AuthGMWBCWordState n), sP)).eval = _
  have hev : (hetSessionRouter C fun j => absBCSubFamily n cap j κ C).init.eval = PMF.pure sl :=
    (congrArg ProbComp.eval hsub).trans (ProbComp.eval_pi_pure sl)
  refine (ProbComp.eval_bind _ _).trans ?_
  refine (congrArg (fun p : PMF (SlotStates cap κ C) =>
    PMF.bind p fun a => (pure (({} : AuthGMWBCWordState n), a) : ProbComp _).eval) hev).trans ?_
  exact (PMF.pure_bind _ _).trans (ProbComp.eval_pure _)

/-- Initial-state distribution of `corruptRouter C (absOldProto n cap κ C)`. -/
theorem eval_init_absOld :
    (corruptRouter C (absOldProto n cap κ C)).init.eval =
      PMF.pure (({} : HybridState n), initSub cap κ C) := by
  have hsub : (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).init =
      OracleComp.pi fun j => (pure (initSub cap κ C j) : ProbComp _) :=
    congrArg OracleComp.pi (funext (Fin.cases rfl fun _ => rfl))
  change ((hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).init >>= fun sP =>
    pure (({} : HybridState n), sP)).eval = _
  have hev : (hetSessionRouter C fun j => authGMWSubFamily n cap j κ C).init.eval =
      PMF.pure (initSub cap κ C) :=
    (congrArg ProbComp.eval hsub).trans (ProbComp.eval_pi_pure (initSub cap κ C))
  refine (ProbComp.eval_bind _ _).trans ?_
  refine (congrArg (fun p : PMF (AuthGMWSubState n cap κ C) =>
    PMF.bind p fun a => (pure (({} : HybridState n), a) : ProbComp _).eval) hev).trans ?_
  exact (PMF.pure_bind _ _).trans (ProbComp.eval_pure _)

/-! ### Relay programs against `absOldProto` -/

/-- Distribution of a relay program calling the routed network of `absOldProto n cap`. -/
@[expose] noncomputable def runRelay (prog : ProbOracleComp (RelaySpec n) α)
    (st : HybridState n × AuthGMWSubState n cap κ C) :
    PMF (α × (HybridState n × AuthGMWSubState n cap κ C)) :=
  Machine.closeEval ((corruptRouter C (absOldProto n cap κ C)).runFrom
    (liftNet (n := n) (In := AuthGMWInput n) (Out := AuthGMWOutput) prog) st)

/-- `runRelay` on a pure value returns that value without changing the protocol state. -/
theorem runRelay_pure (a : α) (st : HybridState n × AuthGMWSubState n cap κ C) :
    runRelay cap κ C (pure a) st = PMF.pure (a, st) :=
  Machine.closeEval_pure _

/-- `runRelay` distributes over monadic bind. -/
theorem runRelay_bind (prog : ProbOracleComp (RelaySpec n) α)
    (k : α → ProbOracleComp (RelaySpec n) β) (st : HybridState n × AuthGMWSubState n cap κ C) :
    runRelay cap κ C (prog >>= k) st =
      (runRelay cap κ C prog st).bind fun y => runRelay cap κ C (k y.1) y.2 :=
  Machine.closeEval_runFrom_liftRightProgram_bind _ _ _ _ _

/-- `runRelay` commutes with mapping the result. -/
theorem runRelay_map (f : α → β) (prog : ProbOracleComp (RelaySpec n) α)
    (st : HybridState n × AuthGMWSubState n cap κ C) :
    runRelay cap κ C (f <$> prog) st = (runRelay cap κ C prog st).map fun y => (f y.1, y.2) :=
  (congrArg (fun p => Machine.closeEval
    ((corruptRouter C (absOldProto n cap κ C)).runFrom p st))
      (Machine.liftRightProgram_map _ f prog)).trans
    (Machine.closeEval_runFrom_map (corruptRouter C (absOldProto n cap κ C)) f _ st)

private theorem runRelay_query (q : AuthGMWCompNetQ n)
    (st : HybridState n × AuthGMWSubState n cap κ C) :
    runRelay cap κ C (queryNet (NetR := AuthGMWRealR n) (.inr q)) st =
      Machine.closeEval (((corruptRouter C (absOldProto n cap κ C)).handle
        (.inr (.inr q))).run st) :=
  (congrArg (fun p => Machine.closeEval
    ((corruptRouter C (absOldProto n cap κ C)).runFrom p st))
      (Machine.liftRightProgram_query _ _)).trans (congrArg Machine.closeEval
        (Machine.runFrom_query (corruptRouter C (absOldProto n cap κ C)) (.inr (.inr q)) st))

/-- A scheduling query of the relay runs `AuthGMWWordState.netHandleWord` against `sub`. -/
theorem runRelay_outer (q : AuthGMWNetQ n) (st : HybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    runRelay cap κ C (relayCall (.outer q)) (st, sub) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C q st) sub).map
        fun ((r, st'), sub') => (.inl r, (st', sub')) := by
  refine (runRelay_map cap κ C _ _ (st, sub)).trans ?_
  refine (congrArg (PMF.map _) ((runRelay_query cap κ C (.outer q) (st, sub)).trans
    (closeEval_absOld_outer cap κ C q st sub))).trans ?_
  exact PMF.map_comp _ _ _

/-- A subroutine query of the relay runs one routed step of session `j`. -/
theorem runRelay_sub (j : Fin (pairCount n + 1))
    (q : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (st : HybridState n) (sub : AuthGMWSubState n cap κ C) :
    runRelay cap κ C (relayCall (.sub j q)) (st, sub) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr q)).run (sub j))).map
          fun y => (.inr ⟨j, y.1⟩, (st, Function.update sub j y.2)) := by
  refine (runRelay_map cap κ C _ _ (st, sub)).trans ?_
  refine (congrArg (PMF.map _) ((runRelay_query cap κ C (.sub j q) (st, sub)).trans
    (closeEval_absOld_sub cap κ C j q st sub))).trans ?_
  exact PMF.map_comp _ _ _

/-- An in-range `HComMulBackdoor.queryMul` probe returns `mulStatus` and leaves all state intact. -/
theorem runRelay_queryMul (e : Fin (pairCount n)) {mId : ℕ} (st : HybridState n)
    (sub : AuthGMWSubState n cap κ C) (hlt : mId < (pairState sub e).cap) :
    let slot := (pairState sub e).mulSlots mId
    runRelay cap κ C (relayCall (.sub e.succ (.inr (.queryMul mId)))) (st, sub) =
      PMF.pure (.inr ⟨e.succ, .inr (.mulStatus slot.req slot.shares.isSome
        slot.delivered slot.aborted)⟩, (st, sub)) := by
  have hq : Machine.closeEval (((authGMWSubFamily n cap e.succ κ C).handle
      (.inr (.queryMul mId))).run (sub e.succ)) =
      PMF.pure (.mulStatus ((pairState sub e).mulSlots mId).req
        ((pairState sub e).mulSlots mId).shares.isSome
        ((pairState sub e).mulSlots mId).delivered
        ((pairState sub e).mulSlots mId).aborted, sub e.succ) := by
    refine (Machine.closeEval_sample _).trans ?_
    change ((pairState sub e).stepBackdoor (.queryMul mId)).eval = _
    dsimp only [HComMulState.stepBackdoor]
    rw [ite_eq_left hlt, ProbComp.eval_pure]
    rfl
  refine (runRelay_sub cap κ C e.succ (.inr (.queryMul mId)) st sub).trans ?_
  refine (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inr C
    (authGMWSubFamily n cap e.succ κ C) (.queryMul mId) (sub e.succ)).trans
      ((congrArg (PMF.map _) hq).trans (PMF.pure_map _ _)))).trans ?_
  refine (PMF.pure_map _ _).trans ?_
  dsimp only
  rw [Function.update_eq_self]

end Eval

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
