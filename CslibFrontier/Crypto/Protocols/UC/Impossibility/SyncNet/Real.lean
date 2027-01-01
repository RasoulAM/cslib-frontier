/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Real-World Execution Laws for Plain-Model `fSyncNet` Impossibility

This module proves exact real-world execution distribution equalities at `C = empty` (against
`PlainSyncNetProtocol.toProtocol` and `dummyAdversary`) for `honestEnv`, `forgeEnv`, and
two-session `mitmEnv` (`CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs`), matching
`PlainSyncNetProtocol.acceptGame` and its independent product.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_honestEnv`: exact real-world
  equality between `honestEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_forgeEnv`: exact real-world
  equality between `forgeEnv` and `P.acceptGame`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_real_mitmEnv`: exact real-world
  independent-product law of `mitmEnv` when `sender != target`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.succProbability_exec_real_mitmEnv`: exact
  real-world acceptance probability `P.acceptProb (scA k) * P.acceptProb (scB k)` for `mitmEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-! ### Independent initialization resampling -/

private abbrev plainSt {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ)
    (st : Fin n → Option S) : (corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).State :=
  st

private theorem initMap_update_comm {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (i : Fin n) (v : Option S) (l : List (Fin n)) (hi : i ∉ l)
    (st : Fin n → Option S) {α : Type} (k : (Fin n → Option S) → ProbComp α) :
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

private theorem initMap_resample {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (i : Fin n) (l : List (Fin n)) (hnodup : l.Nodup) (hi : i ∈ l)
    (st : Fin n → Option S) {α : Type} (k : (Fin n → Option S) → ProbComp α) :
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
      rw [hswap, PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun si => congrArg (PMF.bind _) (funext fun sj => ?_))
      rw [Function.update_comm (Ne.symm hji)]

private theorem initMap_merge_eq {n : ℕ} {W S Msg α : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (i : Fin n) (v : S) (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ ((List.finRange n).erase i) (fun _ => none)).eval.bind (fun loc =>
      (k (Function.update loc i (some v))).eval) =
    (initMap P κ ((List.finRange n).erase i)
      (Function.update (fun _ => none) i (some v)) >>= k).eval := by
  have hnotMem : i ∉ (List.finRange n).erase i := (List.nodup_finRange n).not_mem_erase
  have h := initMap_update_comm P κ i (some v) ((List.finRange n).erase i) hnotMem (fun _ => none) k
  simpa only [ProbComp.eval_bind] using h.symm

private theorem initMap_keep_of_notMem {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) {i : Fin n} {v : Option S}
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

private abbrev updDelReal {n : ℕ} {S : Type} (active dst : Fin n)
    (sR : Fin n → Option S) (d' : S) : Fin n → Option S :=
  if dst = active then Function.update sR active (some d') else sR

private abbrev updDelLoc {n : ℕ} {S : Type} (active dst : Fin n)
    (l : Fin n → Option S) (d' : S) : Fin n → Option S :=
  if dst = active then l else Function.update l dst (some d')

private theorem mergeSt_deliver {n : ℕ} {S : Type} (active dst : Fin n)
    (sR l : Fin n → Option S) (v : Option S) :
    mergeSt active (if dst = active then Function.update sR active v else sR)
      (if dst = active then l else Function.update l dst v) =
    Function.update (mergeSt active sR l) dst v := by
  by_cases hd : dst = active
  · subst hd
    simp [mergeSt_update_real]
  · simp [hd, mergeSt_update_loc]

private theorem ite_deliver_loc_active {n : ℕ} {S : Type} (active dst : Fin n)
    (l : Fin n → Option S) (v : Option S) :
    (if dst = active then l else Function.update l dst v) active = l active := by
  by_cases hd : dst = active
  · simp [hd]
  · simp [hd, Function.update_of_ne (Ne.symm hd)]

private theorem ite_deliver_update_real {n : ℕ} {S : Type} (active dst : Fin n)
    (sR : Fin n → Option S) (v w : Option S) :
    Function.update (if dst = active then Function.update sR active v else sR) active w =
      Function.update sR active w := by
  by_cases hd : dst = active
  · simp [hd]
  · simp [hd]

private def directFromComp {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W)
    (st₀ : Fin n → Option S) : ProbComp Bool := do
  let st1 ← runDirectSched P κ sc.preSched st₀
  let st2 ← runDirectInputs P κ sc.inputs st1
  let st3 ← runDirectSched P κ sc.postSched st2
  match st3 sc.target with
  | none => pure (sc.pred none)
  | some s => do
    let (out, _) ← P.onInput κ sc.target .readInbox s
    pure (sc.pred out)

private noncomputable def directFrom {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W)
    (st₀ : Fin n → Option S) : Game :=
  (directFromComp P κ sc st₀).eval

private theorem acceptGame_eq_bind_directFrom {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W) :
    P.acceptGame κ sc =
      (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (directFrom P κ sc) := by
  dsimp only [PlainSyncNetProtocol.acceptGame, directFrom, directFromComp]
  exact ProbComp.eval_bind _ _

private theorem acceptGame_eq_resample {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (i : Fin n) (sc : SyncNetScenario n W) :
    (P.init κ i).eval.bind (fun si =>
      (initMap P κ ((List.finRange n).erase i) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ sc (Function.update loc i (some si))) = P.acceptGame κ sc := by
  have hm := fun si => initMap_merge_eq P κ i si (directFromComp P κ sc)
  have hres := initMap_resample P κ i (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange i) (fun _ => none) (directFromComp P κ sc)
  rw [acceptGame_eq_bind_directFrom]
  change _ = (initMap P κ (List.finRange n) (fun _ => none)).eval.bind
    (fun st => (directFromComp P κ sc st).eval)
  rw [← ProbComp.eval_bind, hres]
  exact congrArg (PMF.bind _) (funext hm)

/-! ### Single-step and runner execution laws -/

private theorem runFrom_plain_inl {n : ℕ} {W S Msg α : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (i : Fin n) (x : SyncNetIn W)
    (k : Option (SyncNetOut n W) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (st : Fin n → Option S) :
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
    dsimp only [PlainSyncNetProtocol.toProtocol, plainSt, StateT.run]
    cases st i with
    | none => simp only [Machine.closeEval_pure]
    | some si => simp only [Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases st i with
  | none => exact PMF.pure_bind _ _
  | some si =>
    exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind _ _))

private theorem runFrom_plain_step {n : ℕ} {W S Msg α : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (src dst : Fin n)
    (k : RoutedNetR (SyncNetOut n W) (Option Msg) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (st : Fin n → Option S) :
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
        (Sum.inr (Sum.inr (PlainSyncNetNetQ.step src dst)))).run (plainSt P κ st)) =
      match st src with
      | none => PMF.pure (Sum.inr none, plainSt P κ st)
      | some s => (P.send κ src dst s).eval.bind fun p =>
          PMF.pure (Sum.inr p.1, plainSt P κ (Function.update st src (some p.2))) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin n)) (P.toProtocol κ ∅)
      (PlainSyncNetNetQ.step src dst) st).trans ?_
    dsimp only [PlainSyncNetProtocol.toProtocol, plainSt, StateT.run]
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

private theorem runFrom_plain_deliver {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (src dst : Fin n) (m : Msg)
    (k : RoutedNetR (SyncNetOut n W) (Option Msg) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (st : Fin n → Option S) :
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
        (Sum.inr (Sum.inr (PlainSyncNetNetQ.deliver src dst m)))).run (plainSt P κ st)) =
      match st dst with
      | none => PMF.pure (Sum.inr none, plainSt P κ st)
      | some d => (P.recv κ dst src m d).eval.bind fun d' =>
          PMF.pure (Sum.inr none, plainSt P κ (Function.update st dst (some d'))) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin n)) (P.toProtocol κ ∅)
      (PlainSyncNetNetQ.deliver src dst m) st).trans ?_
    dsimp only [PlainSyncNetProtocol.toProtocol, plainSt, StateT.run]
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

private theorem runFrom_runHonestSched {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sched : List (Fin n × Fin n))
    (k : Unit → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (st : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched Msg sched >>= k) (plainSt P κ st)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom (k ()) (plainSt P κ st')) :=
  by
  induction sched generalizing st with
  | nil => simp [runHonestSched, runDirectSched, PMF.pure_bind]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [runHonestSched, runDirectSched, bind_assoc]
    rw [runFrom_plain_step]
    cases st src with
    | none => exact ih st
    | some s =>
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none => exact ih _
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_deliver]
        cases Function.update st src (some s') dst with
        | none => exact ih _
        | some d =>
          simp only [ProbComp.eval_bind, PMF.bind_bind]
          exact congrArg (PMF.bind _) (funext fun _ => ih _)

private theorem runFrom_runHonestInputs {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (ops : List (Fin n × SyncNetIn W))
    (k : Unit → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (st : Fin n → Option S) :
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

private theorem runFrom_deliverForgeStep {n : ℕ} {W S Msg β α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (f : (Fin n → Option S) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) β)
    (k : β → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (stReal loc1 : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        ((if dst = active then do
            let _ ← queryAdv (.inr (.deliver src active m))
            f loc1
          else
            match loc1 dst with
            | none => f loc1
            | some d => do
              let d' ← ProbOracleComp.sample (P.recv κ dst src m d)
              f (Function.update loc1 dst (some d'))) >>= k)
        (plainSt P κ stReal)) =
      match mergeSt active stReal loc1 dst with
      | none =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (f loc1 >>= k) (plainSt P κ stReal))
      | some d =>
        (P.recv κ dst src m d).eval.bind fun d' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (f (if dst = active then loc1 else Function.update loc1 dst (some d')) >>= k)
            (plainSt P κ
              (if dst = active then Function.update stReal active (some d') else stReal))) := by
  by_cases hd : dst = active
  · subst hd
    simp only [↓reduceIte, mergeSt_self, bind_assoc]
    rw [runFrom_plain_deliver]
  · simp only [hd, ↓reduceIte, mergeSt_ne hd]
    cases loc1 dst with
    | none => rfl
    | some d => rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]

private theorem runFrom_runForgeSched {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n))
    (k : (Fin n → Option S) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (stReal loc : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSched P κ active sched loc >>= k) (plainSt P κ stReal)) =
      (runDirectSched P κ sched (mergeSt active stReal loc)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active (loc active)))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  induction sched generalizing stReal loc with
  | nil =>
    simp only [runForgeSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
      mergeSt, Function.update_idem, Function.update_self, Function.update_eq_self]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    by_cases hs : src = active
    · subst hs
      simp only [runForgeSched, runDirectSched, ↓reduceIte, mergeSt_self, bind_assoc]
      rw [runFrom_plain_step]
      cases stReal src with
      | none => exact ih stReal loc
      | some s =>
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
        have h0 := ih (Function.update stReal src (some s')) loc
        simp only [mergeSt_update_real, Function.update_idem] at h0
        cases m? with
        | none => exact h0
        | some m =>
          refine (runFrom_deliverForgeStep P κ src src dst m
            (runForgeSched P κ src rest) k (Function.update stReal src (some s')) loc).trans ?_
          rw [← mergeSt_update_real]
          cases mergeSt src (Function.update stReal src (some s')) loc dst with
          | none => simpa only [mergeSt_update_real] using h0
          | some d =>
            simp only [ProbComp.eval_bind, PMF.bind_bind]
            exact congrArg (PMF.bind _) (funext fun d' => by
              have h := ih (updDelReal src dst (Function.update stReal src (some s')) d')
                (updDelLoc src dst loc d')
              simp_rw [mergeSt_deliver, ite_deliver_loc_active, ite_deliver_update_real] at h
              simpa only [updDelReal, updDelLoc, Function.update_idem] using h)
    · simp only [runForgeSched, runDirectSched, hs, ↓reduceIte, mergeSt_ne hs]
      cases loc src with
      | none => exact ih stReal loc
      | some s =>
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
        have h0 := ih stReal (Function.update loc src (some s'))
        simp only [mergeSt_update_loc hs, Function.update_of_ne (Ne.symm hs)] at h0
        cases m? with
        | none => exact h0
        | some m =>
          refine (runFrom_deliverForgeStep P κ active src dst m (runForgeSched P κ active rest)
            k stReal (Function.update loc src (some s'))).trans ?_
          rw [← mergeSt_update_loc hs]
          cases mergeSt active stReal (Function.update loc src (some s')) dst with
          | none => simpa only [mergeSt_update_loc hs] using h0
          | some d =>
            simp only [ProbComp.eval_bind, PMF.bind_bind]
            exact congrArg (PMF.bind _) (funext fun d' => by
              simpa only [mergeSt_deliver, ite_deliver_loc_active, ite_deliver_update_real,
                updDelReal, updDelLoc, mergeSt_update_loc hs,
                Function.update_of_ne (Ne.symm hs)] using
                ih (updDelReal active dst stReal d')
                  (updDelLoc active dst (Function.update loc src (some s')) d'))

private theorem runFrom_runForgeInputs {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × SyncNetIn W))
    (k : (Fin n → Option S) → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
    (stReal loc : Fin n → Option S) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeInputs P κ active ops loc >>= k) (plainSt P κ stReal)) =
      (runDirectInputs P κ ops (mergeSt active stReal loc)).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k (Function.update st' active (loc active)))
          (plainSt P κ (Function.update stReal active (st' active)))) := by
  induction ops generalizing stReal loc with
  | nil =>
    simp only [runForgeInputs, runDirectInputs, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
    have h1 : Function.update (mergeSt active stReal loc) active (loc active) = loc := by
      simp [mergeSt]
    have h2 : Function.update stReal active (mergeSt active stReal loc active) = stReal := by
      simp [mergeSt]
    rw [h1, h2]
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

private theorem runFrom_runForgeSession_map {n : ℕ} {W S Msg α : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    (k : Bool → ProbOracleComp
      (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) α)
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

private theorem runFrom_runForgeSession_pure_map {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    (f : Bool → Bool) (stReal : Fin n → Option S) :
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

private theorem runFrom_runForgeSession_pure_eq {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    (stReal : Fin n → Option S) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSession P κ active sc) (plainSt P κ stReal))).map Prod.fst =
      (initMap P κ ((List.finRange n).erase active) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ sc (mergeSt active stReal loc) := by
  have h := runFrom_runForgeSession_pure_map P κ active sc id stReal
  simpa only [id_eq, bind_pure, PMF.bind_pure] using h

private theorem runFrom_runForgeSession_congr {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    (f : Bool → Bool) {st1 st2 : Fin n → Option S} (heq : st1 active = st2 active) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runForgeSession P κ active sc >>= fun b => pure (f b)) st1)).map Prod.fst =
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (runForgeSession P κ active sc >>= fun b => pure (f b)) st2)).map Prod.fst := by
  rw [runFrom_runForgeSession_pure_map, runFrom_runForgeSession_pure_map]
  simp only [mergeSt, heq]

/-! ### Main real-world execution theorems -/

/-- Exact real-world execution law of `honestEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty`. -/
public theorem eval_exec_real_honestEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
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
public theorem eval_exec_real_forgeEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (forgeEnv P sc) κ z).eval =
      P.acceptGame κ (sc κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  let t := (sc κ).target
  have hinner : ∀ st₀ : Fin n → Option S,
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (forgeEnv P sc κ z) (plainSt P κ st₀))).map Prod.fst =
      (initMap P κ ((List.finRange n).erase t) (fun _ => none)).eval.bind fun loc =>
        directFrom P κ (sc κ) (Function.update loc t (st₀ t)) := fun st₀ =>
    runFrom_runForgeSession_pure_eq P κ t (sc κ) st₀
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (forgeEnv P sc κ z) (plainSt P κ st₀))).map Prod.fst) = _
  simp_rw [hinner]
  have hres := initMap_resample P κ t (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange t) (fun _ => none) (fun st₀ => pure st₀)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] at hres
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind _ = _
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

private theorem mitmEnv_body {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    {sender target : Fin n} (hne : sender ≠ target) (scA scB : ℕ → SyncNetScenario n W)
    (κ : ℕ) (z : List Bool) (st₀ : Fin n → Option S) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (mitmEnv P sender target scA scB κ z) (plainSt P κ st₀))).map Prod.fst =
      ((initMap P κ ((List.finRange n).erase sender) (fun _ => none)).eval.bind fun locA =>
        directFrom P κ (scA κ) (Function.update locA sender (st₀ sender))).bind fun okA =>
        ((initMap P κ ((List.finRange n).erase target) (fun _ => none)).eval.bind fun locB =>
          directFrom P κ (scB κ) (Function.update locB target (st₀ target))).bind fun okB =>
            PMF.pure (okA && okB) := by
  dsimp only [mitmEnv]
  rw [runFrom_runForgeSession_map P κ sender (scA κ)
      (fun okA => runForgeSession P κ target (scB κ) >>= fun okB => pure (okA && okB)) st₀
      (fun okA v => runFrom_runForgeSession_congr P κ target (scB κ) (fun okB => okA && okB)
        (Function.update_of_ne (Ne.symm hne) v st₀))]
  simp only [mergeSt, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun locA => congrArg (PMF.bind _) (funext fun okA => ?_))
  simpa only [mergeSt, PMF.bind_bind] using
    runFrom_runForgeSession_pure_map P κ target (scB κ) (fun okB => okA && okB) st₀

private theorem initMap_split_two {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) {sender target : Fin n} (hne : sender ≠ target) :
    (initMap P κ (List.finRange n) (fun _ => none)).eval =
      (P.init κ sender).eval.bind fun sA =>
        (P.init κ target).eval.bind fun sB =>
          (initMap P κ (((List.finRange n).erase sender).erase target)
            (Function.update (Function.update (fun _ => none) sender (some sA))
              target (some sB))).eval := by
  have ha := initMap_resample P κ sender (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange sender) (fun _ => none) (fun st₀ => pure st₀)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] at ha
  rw [ha]
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  have hb := initMap_resample P κ target ((List.finRange n).erase sender)
    ((List.nodup_finRange n).erase sender)
    ((List.mem_erase_of_ne (Ne.symm hne)).mpr (List.mem_finRange target))
    (Function.update (fun _ => none) sender (some sA)) (fun st => pure st)
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure] using hb

/-- Exact real-world execution law of `mitmEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty` when `sender != target`: exact independent product of `acceptGame (scA k)` and
`acceptGame (scB k)`. -/
public theorem eval_exec_real_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) {sender target : Fin n} (hne : sender ≠ target)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P sender target scA scB) κ z).eval =
      (P.acceptGame κ (scA κ)).bind fun a =>
        (P.acceptGame κ (scB κ)).bind fun b => PMF.pure (a && b) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  have hbody : ∀ st₀ : Fin n → Option S,
      (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
        (mitmEnv P sender target scA scB κ z) (plainSt P κ st₀))).map Prod.fst =
      ((initMap P κ ((List.finRange n).erase sender) (fun _ => none)).eval.bind fun locA =>
        directFrom P κ (scA κ) (Function.update locA sender (st₀ sender))).bind fun okA =>
        ((initMap P κ ((List.finRange n).erase target) (fun _ => none)).eval.bind fun locB =>
          directFrom P κ (scB κ) (Function.update locB target (st₀ target))).bind fun okB =>
            PMF.pure (okA && okB) :=
    mitmEnv_body P hne scA scB κ z
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
    (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (mitmEnv P sender target scA scB κ z) (plainSt P κ st₀))).map Prod.fst) = _
  simp_rw [hbody]
  let gA (v : Option S) : Game :=
    (initMap P κ ((List.finRange n).erase sender) (fun _ => none)).eval.bind fun locA =>
      directFrom P κ (scA κ) (Function.update locA sender v)
  let gB (v : Option S) : Game :=
    (initMap P κ ((List.finRange n).erase target) (fun _ => none)).eval.bind fun locB =>
      directFrom P κ (scB κ) (Function.update locB target v)
  have hnotS : sender ∉ ((List.finRange n).erase sender).erase target :=
    fun h => (List.nodup_finRange n).not_mem_erase (List.mem_of_mem_erase h)
  have hnotT : target ∉ ((List.finRange n).erase sender).erase target :=
    ((List.nodup_finRange n).erase sender).not_mem_erase
  have hinner (sA sB : S) :
      (initMap P κ (((List.finRange n).erase sender).erase target)
        (Function.update (Function.update (fun _ => none) sender (some sA))
          target (some sB))).eval.bind (fun st₀ =>
            (gA (st₀ sender)).bind fun a => (gB (st₀ target)).bind fun b => PMF.pure (a && b)) =
      (gA (some sA)).bind fun a => (gB (some sB)).bind fun b => PMF.pure (a && b) :=
    (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => by
      have hsA := initMap_keep_of_notMem P κ (i := sender) (v := some sA) _ hnotS _
        (by simp [Function.update_of_ne hne]) hst₀
      have hsB := initMap_keep_of_notMem P κ (i := target) (v := some sB) _ hnotT _
        (Function.update_self target (some sB)
          (Function.update (fun _ => none) sender (some sA))) hst₀
      rw [hsA, hsB]).trans (_root_.PMF.bind_const _ _)
  change (initMap P κ (List.finRange n) (fun _ => none)).eval.bind (fun st₀ =>
    (gA (st₀ sender)).bind fun a => (gB (st₀ target)).bind fun b => PMF.pure (a && b)) = _
  rw [initMap_split_two P κ hne, PMF.bind_bind]
  simp_rw [PMF.bind_bind, hinner]
  rw [← acceptGame_eq_resample P κ sender (scA κ), ← acceptGame_eq_resample P κ target (scB κ)]
  simp only [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun sA => ?_)
  refine (PMF.bind_comm (P.init κ target).eval (gA (some sA)) fun sB a =>
    (gB (some sB)).bind fun b => PMF.pure (a && b)).trans ?_
  simp only [gA, gB, PMF.bind_bind]

/-- Real-world acceptance probability of `mitmEnv` against `P.toProtocol` and `dummyAdversary` at
`C = empty` when `sender != target` equals `P.acceptProb (scA k) * P.acceptProb (scB k)`. -/
public theorem succProbability_exec_real_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) {sender target : Fin n} (hne : sender ≠ target)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec P.toProtocol (dummyAdversary n _ _) ∅ (mitmEnv P sender target scA scB) κ z).eval =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) := by
  rw [eval_exec_real_mitmEnv P hne, Game.succProbability, PlainSyncNetProtocol.acceptProb,
    PlainSyncNetProtocol.acceptProb, Game.succProbability, Game.succProbability,
    ← ENNReal.toNNReal_mul]
  congr 1
  simpa only [_root_.PMF.map_id, id_eq] using
    Cslib.Probability.PMF.bind_and_apply_true (P.acceptGame κ (scA κ)) (P.acceptGame κ (scB κ))
      id id

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
