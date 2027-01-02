/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Real-World Execution Laws for Plain-Model Multi-Party Impossibility

This module proves `(In Out : Type)`-polymorphic exact real-world execution distribution equalities
at `C = empty` (against `PlainNetProtocol.toProtocol` and `dummyAdversary`) for `honestEnv`,
`forgeEnv`, and two-session `mitmEnv`
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Defs.lean`), matching
`PlainNetProtocol.acceptGame` and its independent product.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.eval_exec_real_honestEnv`: exact real-world equality
  between `honestEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.eval_exec_real_forgeEnv`: exact real-world equality
  between `forgeEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.eval_exec_real_mitmEnv`: exact real-world
  independent-product law of `mitmEnv` when `owner != target`.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.succProbability_exec_real_mitmEnv`: exact real-world
  acceptance probability `P.acceptProb k (scA k) * P.acceptProb k (scB k)` for `mitmEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.MultiPartyPlain

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Independent initialization resampling -/

private abbrev plainSt {n : ℕ} {In Out S Msg : Type} (P : PlainNetProtocol n In Out S Msg)
    (κ : ℕ) (st : Fin n → Option S) :
    (corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).State :=
  st

private theorem initMap_update_comm {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (i : Fin n) (v : Option S)
    (l : List (Fin n)) (hi : i ∉ l) (st : Fin n → Option S) {α : Type}
    (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ l (Function.update st i v) >>= k).eval =
      (initMap P κ l st >>= fun loc => k (Function.update loc i v)).eval := by
  induction l generalizing st with
  | nil => simp [initMap]
  | cons j rest ih =>
    have hji : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have hrest : i ∉ rest := fun h => hi (List.mem_cons_of_mem j h)
    simp only [initMap, bind_assoc, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun sj => ?_)
    rw [Function.update_comm hji]
    simpa only [ProbComp.eval_bind] using ih hrest (Function.update st j (some sj))

private theorem initMap_resample {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (i : Fin n) (l : List (Fin n))
    (hnodup : l.Nodup) (hi : i ∈ l) (st : Fin n → Option S) {α : Type}
    (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ l st >>= k).eval =
      (P.init κ i).eval.bind fun si =>
        (initMap P κ (l.erase i) (Function.update st i (some si)) >>= k).eval := by
  induction l generalizing st with
  | nil => cases hi
  | cons j rest ih =>
    obtain ⟨_, hrest⟩ := List.nodup_cons.mp hnodup
    by_cases hji : j = i
    · subst hji
      simp [initMap, List.erase_cons_head, ProbComp.eval_bind]
    · have hmem : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      have herase : (j :: rest).erase i = j :: rest.erase i :=
        List.erase_cons_tail (by simp [hji])
      rw [herase]
      simp only [initMap, bind_assoc, ProbComp.eval_bind]
      have hswap : (P.init κ j).eval.bind (fun sj =>
            (initMap P κ rest (Function.update st j (some sj)) >>= k).eval) =
          (P.init κ j).eval.bind fun sj =>
            (P.init κ i).eval.bind fun si =>
              (initMap P κ (rest.erase i)
                (Function.update (Function.update st j (some sj)) i (some si)) >>= k).eval :=
        congrArg (PMF.bind _) (funext fun sj => ih hrest hmem _)
      simp only [ProbComp.eval_bind] at hswap
      rw [hswap]
      pmf_swap with si sj
      rw [Function.update_comm (Ne.symm hji)]

private theorem initMap_keep_of_notMem {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) {i : Fin n} {v : Option S}
    (l : List (Fin n)) (hl : i ∉ l) (s : Fin n → Option S) (hs : s i = v)
    {s' : Fin n → Option S} (hs' : s' ∈ (initMap P κ l s).eval.support) : s' i = v := by
  induction l generalizing s with
  | nil =>
    rw [initMap, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs'
    exact hs' ▸ hs
  | cons j rest ih =>
    have hij : i ≠ j := fun h => hl (h ▸ List.mem_cons_self)
    have hrest : i ∉ rest := fun h => hl (List.mem_cons_of_mem j h)
    rw [initMap, ProbComp.eval_bind] at hs'
    supp_cases hs' with ⟨sj, _, hs'⟩
    exact ih hrest (Function.update s j (some sj))
      (by simpa [Function.update_of_ne hij] using hs) hs'

/-! ### Merged local/real state helpers -/

private def mergeSt {n : ℕ} {S : Type} (active : Fin n) (stReal loc : Fin n → Option S) :
    Fin n → Option S :=
  Function.update loc active (stReal active)

private theorem mergeSt_self {n : ℕ} {S : Type} (active : Fin n)
    (stReal loc : Fin n → Option S) : mergeSt active stReal loc active = stReal active :=
  Function.update_self active _ loc

private theorem mergeSt_ne {n : ℕ} {S : Type} {active i : Fin n} (hi : i ≠ active)
    (stReal loc : Fin n → Option S) : mergeSt active stReal loc i = loc i :=
  Function.update_of_ne hi _ loc

private theorem mergeSt_update_real {n : ℕ} {S : Type} (active : Fin n)
    (stReal loc : Fin n → Option S) (v : Option S) :
    mergeSt active (Function.update stReal active v) loc =
      Function.update (mergeSt active stReal loc) active v := by
  simp [mergeSt]

private theorem mergeSt_update_loc {n : ℕ} {S : Type} {active i : Fin n} (hi : i ≠ active)
    (stReal loc : Fin n → Option S) (v : Option S) :
    mergeSt active stReal (Function.update loc i v) =
      Function.update (mergeSt active stReal loc) i v := by
  simp [mergeSt, Function.update_comm (Ne.symm hi)]

private theorem uLoc {n : ℕ} {S : Type} (active : Fin n)
    (stReal loc : Fin n → Option S) :
    Function.update (mergeSt active stReal loc) active (loc active) = loc := by
  simp [mergeSt]

private theorem uReal {n : ℕ} {S : Type} (active : Fin n)
    (stReal loc : Fin n → Option S) :
    Function.update stReal active (mergeSt active stReal loc active) = stReal := by
  simp [mergeSt]

private def directFromComp {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sc : PlainNetScenario n In Out)
    (st₀ : Fin n → Option S) : ProbComp Bool := do
  let st1 ← runDirectSched P κ sc.preSched st₀
  let st2 ← runDirectInputs P κ sc.inputs st1
  let st3 ← runDirectSched P κ sc.postSched st2
  match st3 sc.target with
  | none => pure (sc.pred none)
  | some s => do
    let (out, _) ← P.onInput κ sc.target sc.poll s
    pure (sc.pred out)

private noncomputable def directFrom {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sc : PlainNetScenario n In Out)
    (st₀ : Fin n → Option S) : Game :=
  (directFromComp P κ sc st₀).eval

private theorem acceptGame_eq_bind_directFrom {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sc : PlainNetScenario n In Out) :
    P.acceptGame κ sc =
      (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (directFrom P κ sc) := by
  dsimp only [PlainNetProtocol.acceptGame, directFrom, directFromComp]
  exact ProbComp.eval_bind _ _

private theorem acceptGame_eq_resample {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (i : Fin n)
    (sc : PlainNetScenario n In Out) :
    (P.init κ i).eval.bind (fun si =>
      (initMap P κ ((List.finRange n).erase i) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ sc (Function.update loc i (some si))) = P.acceptGame κ sc := by
  have hnotMem : i ∉ (List.finRange n).erase i := (List.nodup_finRange n).not_mem_erase
  have hres := initMap_resample P κ i (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange i) (fun _ => none) (directFromComp P κ sc)
  change _ = (initMap P κ (List.finRange n) (fun _ => none) >>= directFromComp P κ sc).eval
  rw [hres]
  refine congrArg (PMF.bind _) (funext fun si => ?_)
  simpa only [directFrom, ProbComp.eval_bind] using
    (initMap_update_comm P κ i (some si) ((List.finRange n).erase i) hnotMem
      (fun _ => none) (directFromComp P κ sc)).symm

/-! ### Single-step and runner execution laws -/

private abbrev PlainComp (n : ℕ) (In Out Msg α : Type) :=
  ProbOracleComp
    (execSpec n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg))) α

private theorem runFrom_plain_inl {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (i : Fin n) (x : In)
    (k : Option Out → PlainComp n In Out Msg α) (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainSt P κ st)) =
      match st i with
      | none =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (k none) (plainSt P κ st))
      | some si =>
        (P.onInput κ i x si).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainSt P κ (Function.update st i (some p.2)))) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  have hstep : Machine.closeEval
      (((P.toProtocol κ ∅).handle (Sum.inl (i, x))).run (plainSt P κ st)) =
      match st i with
      | none => PMF.pure (none, plainSt P κ st)
      | some si => (P.onInput κ i x si).eval.bind fun p =>
          PMF.pure (p.1, plainSt P κ (Function.update st i (some p.2))) := by
    dsimp only [PlainNetProtocol.toProtocol, plainSt, StateT.run]
    cases st i with
    | none => simp only [Machine.closeEval_pure]
    | some si => simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases st i with
  | none => exact PMF.pure_bind _ _
  | some si =>
    exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind _ _))

private theorem runFrom_plain_step {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (src dst : Fin n)
    (k : RoutedNetR Out (Option Msg) → PlainComp n In Out Msg α) (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr (.step src dst)) >>= k) (plainSt P κ st)) =
      match st src with
      | none =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (.inr none)) (plainSt P κ st))
      | some s =>
        (P.send κ src dst s).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainSt P κ (Function.update st src (some p.2)))) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr (PlainNetQ.step src dst)))).run (plainSt P κ st)) =
      match st src with
      | none => PMF.pure (Sum.inr none, plainSt P κ st)
      | some s => (P.send κ src dst s).eval.bind fun p =>
          PMF.pure (Sum.inr p.1, plainSt P κ (Function.update st src (some p.2))) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin n)) (P.toProtocol κ ∅)
      (PlainNetQ.step src dst) st).trans ?_
    dsimp only [PlainNetProtocol.toProtocol, plainSt, StateT.run]
    cases st src with
    | none =>
      simp only [Machine.closeEval_pure, PMF.pure_map]
      rfl
    | some s =>
      simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases st src with
  | none => exact PMF.pure_bind _ _
  | some s =>
    exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind _ _))

private theorem runFrom_plain_deliver {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (src dst : Fin n) (m : Msg)
    (k : RoutedNetR Out (Option Msg) → PlainComp n In Out Msg α) (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr (.deliver src dst m)) >>= k) (plainSt P κ st)) =
      match st dst with
      | none =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (.inr none)) (plainSt P κ st))
      | some d =>
        (P.recv κ dst src m d).eval.bind fun d' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainSt P κ (Function.update st dst (some d')))) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr (PlainNetQ.deliver src dst m)))).run (plainSt P κ st)) =
      match st dst with
      | none => PMF.pure (Sum.inr none, plainSt P κ st)
      | some d => (P.recv κ dst src m d).eval.bind fun d' =>
          PMF.pure (Sum.inr none, plainSt P κ (Function.update st dst (some d'))) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin n)) (P.toProtocol κ ∅)
      (PlainNetQ.deliver src dst m) st).trans ?_
    dsimp only [PlainNetProtocol.toProtocol, plainSt, StateT.run]
    cases st dst with
    | none =>
      simp only [Machine.closeEval_pure, PMF.pure_map]
      rfl
    | some d =>
      simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases st dst with
  | none => exact PMF.pure_bind _ _
  | some d =>
    exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun d' => PMF.pure_bind _ _))

private theorem runFrom_runHonestSched {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sched : List (Fin n × Fin n))
    (k : Unit → PlainComp n In Out Msg α) (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched Msg sched >>= k) (plainSt P κ st)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (k ()) (plainSt P κ st')) :=
  by
  induction sched generalizing st with
  | nil => simp [runHonestSched, runDirectSched, PMF.pure_bind]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [runHonestSched, runDirectSched, directSchedStep, directDeliverStep, bind_assoc,
      ProbComp.eval_bind, PMF.bind_bind]
    rw [runFrom_plain_step]
    cases st src with
    | none => simpa only [pure_bind, ProbComp.eval_pure, PMF.pure_bind] using ih st
    | some s =>
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none => simpa only [pure_bind, ProbComp.eval_pure, PMF.pure_bind] using ih _
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_deliver]
        cases Function.update st src (some s') dst with
        | none => simpa only [pure_bind, ProbComp.eval_pure, PMF.pure_bind] using ih _
        | some d =>
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          exact congrArg (PMF.bind _) (funext fun _ => ih _)

private theorem runFrom_runHonestInputs {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (ops : List (Fin n × In))
    (k : Unit → PlainComp n In Out Msg α) (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runHonestInputs Msg ops >>= k) (plainSt P κ st)) =
      (runDirectInputs P κ ops st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (k ()) (plainSt P κ st')) :=
  by
  induction ops generalizing st with
  | nil => simp [runHonestInputs, runDirectInputs, PMF.pure_bind]
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    simp only [runHonestInputs, runDirectInputs, bind_assoc]
    rw [runFrom_plain_inl]
    cases st i with
    | none => exact ih st
    | some si =>
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => ih _)

private theorem runFrom_forgeSchedStep_deliver {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (k : (Fin n → Option S) → PlainComp n In Out Msg α) (stReal loc1 : Fin n → Option S)
    (locActive : Option S) (hloc : loc1 active = locActive) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (forgeDeliverStep P κ active src dst m loc1 >>= k) (plainSt P κ stReal)) =
      (directDeliverStep P κ src dst m (mergeSt active stReal loc1)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active locActive))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  subst hloc
  dsimp only [forgeDeliverStep, directDeliverStep]
  by_cases hd : dst = active
  · subst hd
    simp only [↓reduceIte, mergeSt_self, bind_assoc, pure_bind]
    rw [runFrom_plain_deliver]
    cases stReal dst with
    | none => simp only [ProbComp.eval_pure, PMF.pure_bind, uLoc, uReal]
    | some d =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        mergeSt, Function.update_idem, Function.update_self, Function.update_eq_self]
  · simp only [hd, ↓reduceIte, mergeSt_ne hd]
    cases loc1 dst with
    | none => simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, uLoc, uReal]
    | some d =>
      rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
      simp only [pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun d' => ?_)
      rw [← mergeSt_update_loc hd, uReal, ← Function.update_of_ne (Ne.symm hd) (some d') loc1, uLoc]

private theorem runFrom_forgeSchedStep {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n)
    (k : (Fin n → Option S) → PlainComp n In Out Msg α) (stReal loc : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (forgeSchedStep P κ active src dst loc >>= k) (plainSt P κ stReal)) =
      (directSchedStep P κ src dst (mergeSt active stReal loc)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active (loc active)))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  by_cases hs : src = active
  · subst hs
    simp only [forgeSchedStep, directSchedStep, ↓reduceIte, mergeSt_self, bind_assoc]
    rw [runFrom_plain_step]
    cases stReal src with
    | none => simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, uLoc, uReal]
    | some s =>
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none =>
        simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, mergeSt,
          Function.update_idem, Function.update_self, Function.update_eq_self]
      | some m =>
        simpa only [mergeSt_update_real, Function.update_idem] using
          runFrom_forgeSchedStep_deliver P κ src src dst m k
            (Function.update stReal src (some s')) loc (loc src) rfl
  · simp only [forgeSchedStep, directSchedStep, hs, ↓reduceIte, mergeSt_ne hs]
    cases loc src with
    | none => simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind, uLoc, uReal]
    | some s =>
      rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none =>
        simp only [pure_bind, ProbComp.eval_pure, PMF.pure_bind]
        rw [← mergeSt_update_loc hs, uReal, ← Function.update_of_ne (Ne.symm hs) _ loc, uLoc]
      | some m =>
        simpa only [mergeSt_update_loc hs] using
          runFrom_forgeSchedStep_deliver P κ active src dst m k stReal
            (Function.update loc src (some s')) (loc active)
            (Function.update_of_ne (Ne.symm hs) _ _)

private theorem runFrom_runForgeSched {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n))
    (k : (Fin n → Option S) → PlainComp n In Out Msg α) (stReal loc : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSched P κ active sched loc >>= k) (plainSt P κ stReal)) =
      (runDirectSched P κ sched (mergeSt active stReal loc)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active (loc active)))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  induction sched generalizing stReal loc with
  | nil =>
    simp only [runForgeSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
      uLoc, uReal]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [runForgeSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
    rw [runFrom_forgeSchedStep]
    refine congrArg (PMF.bind _) (funext fun st1 => ?_)
    simpa [mergeSt] using
      ih (Function.update stReal active (st1 active)) (Function.update st1 active (loc active))

private theorem runFrom_runForgeInputs {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × In))
    (k : (Fin n → Option S) → PlainComp n In Out Msg α) (stReal loc : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeInputs P κ active ops loc >>= k) (plainSt P κ stReal)) =
      (runDirectInputs P κ ops (mergeSt active stReal loc)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active (loc active)))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  induction ops generalizing stReal loc with
  | nil =>
    simp only [runForgeInputs, runDirectInputs, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
      uLoc, uReal]
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs, runDirectInputs]
    by_cases hi : i = active
    · subst hi
      simp only [↓reduceIte, mergeSt_self, bind_assoc]
      rw [runFrom_plain_inl]
      cases stReal i with
      | none => exact ih stReal loc
      | some si =>
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨_, si'⟩ => by
          simpa only [mergeSt_update_real, Function.update_idem] using
            ih (Function.update stReal i (some si')) loc)
    · simp only [hi, ↓reduceIte, mergeSt_ne hi]
      cases loc i with
      | none => exact ih stReal loc
      | some si =>
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨_, si'⟩ => by
          simpa only [mergeSt_update_loc hi, Function.update_of_ne (Ne.symm hi)] using
            ih stReal (Function.update loc i (some si')))

private theorem runFrom_runForgeSession_map {n : ℕ} {In Out S Msg α : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) (k : Bool → PlainComp n In Out Msg α)
    (stReal : Fin n → Option S)
    (hk : ∀ b v,
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (k b) (plainSt P κ (Function.update stReal active v)))).map Prod.fst =
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (k b) (plainSt P κ stReal))).map Prod.fst) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSession P κ active sc >>= k) (plainSt P κ stReal))).map Prod.fst =
      (initMap P κ ((List.finRange n).erase active) (fun _ => none)).eval.bind fun loc =>
        (directFrom P κ sc (mergeSt active stReal loc)).bind fun b =>
          (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k b) (plainSt P κ stReal))).map Prod.fst := by
  dsimp only [runForgeSession, directFrom, directFromComp]
  rw [bind_assoc, Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun loc => ?_)
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  rw [bind_assoc, runFrom_runForgeSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st1 => ?_)
  rw [bind_assoc, runFrom_runForgeInputs, PMF.map_bind]
  simp only [show mergeSt active (Function.update stReal active (st1 active))
      (Function.update st1 active (loc active)) = st1 by simp [mergeSt]]
  refine congrArg (PMF.bind _) (funext fun st2 => ?_)
  rw [bind_assoc, runFrom_runForgeSched, PMF.map_bind]
  have hst2 : ∀ st2' : Fin n → Option S,
      mergeSt active (Function.update (Function.update stReal active (st1 active)) active
          (st2' active))
        (Function.update st2' active (Function.update st1 active (loc active) active)) = st2' :=
    fun st2' => by simp [mergeSt]
  simp_rw [hst2]
  refine congrArg (PMF.bind _) (funext fun st3 => ?_)
  by_cases ht : sc.target = active
  · simp only [ht, ↓reduceIte, bind_assoc]
    rw [runFrom_plain_inl, Function.update_self]
    cases st3 active with
    | none => simp [hk, PMF.pure_bind]
    | some s =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind, pure_bind, Function.update_idem, hk]
  · simp only [ht, ↓reduceIte, Function.update_of_ne ht]
    cases st3 sc.target with
    | none => simp [hk, PMF.pure_bind]
    | some s =>
      rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind, pure_bind, Function.update_idem, hk]

private theorem runFrom_runForgeSession_pure_map {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) (f : Bool → Bool) (stReal : Fin n → Option S) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSession P κ active sc >>= fun b => pure (f b))
        (plainSt P κ stReal))).map Prod.fst =
      (initMap P κ ((List.finRange n).erase active) (fun _ => none)).eval.bind fun loc =>
        (directFrom P κ sc (mergeSt active stReal loc)).bind fun b => PMF.pure (f b) := by
  have h := runFrom_runForgeSession_map P κ active sc (fun b => pure (f b)) stReal
    (fun b v => by simp [Machine.runFrom_pure, Machine.closeEval_pure])
  refine h.trans (congrArg (PMF.bind _) (funext fun loc =>
    congrArg (PMF.bind _) (funext fun b => ?_)))
  simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-! ### Main real-world execution theorems -/

/-- Exact real-world execution law of `honestEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`. -/
public theorem eval_exec_real_honestEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (sc : ℕ → PlainNetScenario n In Out)
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (honestEnv Msg sc) κ z).eval =
      P.acceptGame κ (sc κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link, acceptGame_eq_bind_directFrom]
  uc_norm
  refine congrArg (PMF.bind _) (funext fun (st₀ : Fin n → Option S) => ?_)
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
    (honestEnv Msg sc κ z) (plainSt P κ st₀))).map Prod.fst = directFrom P κ (sc κ) st₀
  dsimp only [honestEnv, directFrom, directFromComp]
  simp only [ProbComp.eval_bind]
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st1 => ?_)
  rw [runFrom_runHonestInputs, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st2 => ?_)
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st3 => ?_)
  rw [runFrom_plain_inl]
  cases st3 (sc κ).target with
  | none => simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | some s =>
    simp only [PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
      ProbComp.eval_bind, ProbComp.eval_pure]

/-- Exact real-world execution law of `forgeEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`: identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (sc : ℕ → PlainNetScenario n In Out)
    (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (forgeEnv P sc) κ z).eval =
      P.acceptGame κ (sc κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  let t := (sc κ).target
  have hinner : ∀ st₀ : Fin n → Option S,
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (forgeEnv P sc κ z) (plainSt P κ st₀))).map Prod.fst =
      (initMap P κ ((List.finRange n).erase t) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ (sc κ) (Function.update loc t (st₀ t)) := fun st₀ => by
    simpa only [forgeEnv, id_eq, bind_pure, PMF.bind_pure, mergeSt] using
      runFrom_runForgeSession_pure_map P κ t (sc κ) id st₀
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (forgeEnv P sc κ z) (plainSt P κ st₀))).map Prod.fst) = _
  simp_rw [hinner]
  have hres := initMap_resample P κ t (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange t) (fun _ => none) (fun st₀ => pure st₀)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] at hres
  rw [hres, PMF.bind_bind]
  have hnot : t ∉ (List.finRange n).erase t := (List.nodup_finRange n).not_mem_erase
  have hconst (si : S) :
      (initMap P κ ((List.finRange n).erase t)
        (Function.update (fun _ => none) t (some si))).eval.bind (fun st₀ =>
          (initMap P κ ((List.finRange n).erase t) (fun _ => none)).eval.bind fun loc =>
            directFrom P κ (sc κ) (Function.update loc t (st₀ t))) =
      (initMap P κ ((List.finRange n).erase t) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ (sc κ) (Function.update loc t (some si)) :=
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => by
      rw [initMap_keep_of_notMem P κ _ hnot _ (Function.update_self t (some si) _) hst₀]).trans
      (_root_.PMF.bind_const _ _)
  simp_rw [hconst]
  exact acceptGame_eq_resample P κ t (sc κ)

private theorem mitmEnv_body {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) {owner target : Fin n} (hne : owner ≠ target)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool)
    (st₀ : Fin n → Option S) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (mitmEnv P owner target scA scB κ z) (plainSt P κ st₀))).map Prod.fst =
      ((initMap P κ ((List.finRange n).erase owner) (fun _ => none)).eval.bind fun locA =>
        directFrom P κ (scA κ) (Function.update locA owner (st₀ owner))).bind fun okA =>
        ((initMap P κ ((List.finRange n).erase target) (fun _ => none)).eval.bind fun locB =>
          directFrom P κ (scB κ) (Function.update locB target (st₀ target))).bind fun okB =>
            PMF.pure (okA && okB) := by
  dsimp only [mitmEnv]
  rw [runFrom_runForgeSession_map P κ owner (scA κ)
      (fun okA => runForgeSession P κ target (scB κ) >>= fun okB => pure (okA && okB)) st₀
      (fun okA v => by
        rw [runFrom_runForgeSession_pure_map, runFrom_runForgeSession_pure_map]
        simp only [mergeSt, Function.update_of_ne (Ne.symm hne)])]
  simp only [mergeSt, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun locA => congrArg (PMF.bind _) (funext fun okA => ?_))
  simpa only [mergeSt, PMF.bind_bind] using
    runFrom_runForgeSession_pure_map P κ target (scB κ) (fun okB => okA && okB) st₀

private theorem initMap_split_two {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) {owner target : Fin n} (hne : owner ≠ target) :
    (initMap P κ (List.finRange n) (fun _ => none)).eval =
      (P.init κ owner).eval.bind fun sA =>
        (P.init κ target).eval.bind fun sB =>
          (initMap P κ (((List.finRange n).erase owner).erase target)
            (Function.update (Function.update (fun _ => none) owner (some sA))
              target (some sB))).eval := by
  have ha := initMap_resample P κ owner (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange owner) (fun _ => none) (fun st₀ => pure st₀)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] at ha
  rw [ha]
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  have hb := initMap_resample P κ target ((List.finRange n).erase owner)
    ((List.nodup_finRange n).erase owner)
    ((List.mem_erase_of_ne (Ne.symm hne)).mpr (List.mem_finRange target))
    (Function.update (fun _ => none) owner (some sA)) (fun st => pure st)
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] using hb

/-- Exact real-world execution law of `mitmEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty` when `owner != target`: exact independent product of `acceptGame (scA k)` and
`acceptGame (scB k)`. -/
public theorem eval_exec_real_mitmEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) {owner target : Fin n} (hne : owner ≠ target)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P owner target scA scB) κ z).eval =
      (P.acceptGame κ (scA κ)).bind fun a =>
        (P.acceptGame κ (scB κ)).bind fun b => PMF.pure (a && b) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (mitmEnv P owner target scA scB κ z) (plainSt P κ st₀))).map Prod.fst) = _
  simp_rw [mitmEnv_body P hne scA scB κ z]
  let gA (v : Option S) : Game :=
    (initMap P κ ((List.finRange n).erase owner) (fun _ => none)).eval.bind fun locA =>
      directFrom P κ (scA κ) (Function.update locA owner v)
  let gB (v : Option S) : Game :=
    (initMap P κ ((List.finRange n).erase target) (fun _ => none)).eval.bind fun locB =>
      directFrom P κ (scB κ) (Function.update locB target v)
  have hnotS : owner ∉ ((List.finRange n).erase owner).erase target :=
    fun h => (List.nodup_finRange n).not_mem_erase (List.mem_of_mem_erase h)
  have hnotT : target ∉ ((List.finRange n).erase owner).erase target :=
    ((List.nodup_finRange n).erase owner).not_mem_erase
  have hinner (sA sB : S) :
      (initMap P κ (((List.finRange n).erase owner).erase target)
        (Function.update (Function.update (fun _ => none) owner (some sA))
          target (some sB))).eval.bind (fun st₀ =>
            (gA (st₀ owner)).bind fun a => (gB (st₀ target)).bind fun b => PMF.pure (a && b)) =
      (gA (some sA)).bind fun a => (gB (some sB)).bind fun b => PMF.pure (a && b) :=
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => by
      have hsA := initMap_keep_of_notMem P κ (i := owner) (v := some sA) _ hnotS _
        (by rw [Function.update_of_ne hne, Function.update_self]) hst₀
      have hsB := initMap_keep_of_notMem P κ (i := target) (v := some sB) _ hnotT _
        (Function.update_self target (some sB)
          (Function.update (fun _ => none) owner (some sA))) hst₀
      rw [hsA, hsB]).trans (_root_.PMF.bind_const _ _)
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
    (gA (st₀ owner)).bind fun a => (gB (st₀ target)).bind fun b => PMF.pure (a && b)) = _
  rw [initMap_split_two P κ hne, PMF.bind_bind]
  simp_rw [PMF.bind_bind, hinner]
  rw [← acceptGame_eq_resample P κ owner (scA κ), ← acceptGame_eq_resample P κ target (scB κ)]
  simp only [gA, gB, PMF.bind_bind]
  pmf_swap

/-- Exact real-world success probability of `mitmEnv` at `C = empty` when `owner != target`:
`P.acceptProb k (scA k) * P.acceptProb k (scB k)`. -/
public theorem succProbability_exec_real_mitmEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) {owner target : Fin n} (hne : owner ≠ target)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P owner target scA scB) κ z).eval =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) := by
  rw [eval_exec_real_mitmEnv P hne, Game.succProbability, PlainNetProtocol.acceptProb,
    PlainNetProtocol.acceptProb, Game.succProbability, Game.succProbability]
  have h := Cslib.Probability.PMF.bind_and_apply_true (P.acceptGame κ (scA κ))
    (P.acceptGame κ (scB κ)) id id
  simp only [id_eq, PMF.map_id] at h
  rw [h, ENNReal.toNNReal_mul]

end Cslib.Crypto.Protocols.UC.MultiPartyPlain
