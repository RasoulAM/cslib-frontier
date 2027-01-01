/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Exact Real-World Execution Laws for Plain-Model `fsyncSig` Impossibility

This module proves that passive honest execution (`honestSyncSigEnv` at `C = empty`), active
peer impersonation (`forgeSyncSigEnv` at any `C` with `recv notin C`), and active MITM message
substitution (`mitmSyncSigEnv` at any `C` with `recv notin C`) all induce the exact same output
distribution `PlainSyncSigProtocol.acceptGame` against `P.toProtocol` and `dummyAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_honestSyncSigEnv`: exact real-world law for
  passive honest relaying at `C = empty`.
* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_forgeSyncSigEnv`: exact real-world law for
  active peer impersonation at any `C` with `recv notin C`.
* `Cslib.Crypto.Protocols.UC.SyncSig.eval_exec_real_mitmSyncSigEnv`: exact real-world law for
  active MITM message substitution at any `C` with `recv notin C`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncSig

open Cslib.Crypto

/-! ### Vector masking and independent product-init lemmas -/

private def maskRecv {n : ℕ} {S : Type} (recv : Fin n) (st : Vector S n) :
    Vector (Option S) n :=
  Vector.ofFn fun i => if i = recv then none else some st[i]

private theorem getElem_maskRecv_ne {n : ℕ} {S : Type} {recv i : Fin n} (hi : i ≠ recv)
    (st : Vector S n) : (maskRecv recv st)[i] = some st[i] := by
  simp [maskRecv, hi]

private theorem set_maskRecv_ne {n : ℕ} {S : Type} {recv i : Fin n} (hi : i ≠ recv)
    (st : Vector S n) (s' : S) :
    (maskRecv recv st).set i (some s') = maskRecv recv (st.set i s') := by
  refine Vector.ext fun j hj => ?_
  by_cases hji : i.val = j
  · have hjeq : (⟨j, hj⟩ : Fin n) = i := Fin.ext hji.symm
    subst hji
    simp [maskRecv, hi]
  · simp [maskRecv, Vector.getElem_set_ne _ _ hji]

private theorem maskRecv_set_self {n : ℕ} {S : Type} (recv : Fin n) (st : Vector S n) (s' : S) :
    maskRecv recv (st.set recv s') = maskRecv recv st := by
  refine Vector.ext fun j hj => ?_
  by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
  · simp [maskRecv, hjr]
  · have hne : recv.val ≠ j := fun h => hjr (Fin.ext h.symm)
    simp [maskRecv, hjr, Vector.getElem_set_ne _ _ hne]

private theorem eval_bind_pi_shadow {m : ℕ} {S : Type} (f : Fin m → ProbComp S) (j : Fin m) :
    (ProbComp.eval (OracleComp.pi f)).bind (fun real =>
      (ProbComp.eval (OracleComp.pi fun i => if i = j then pure none else some <$> f i)).map
        fun shadow i => (shadow i).getD (real i)) =
      ProbComp.eval (OracleComp.pi f) := by
  let q : Fin m → ProbComp (Option S) := fun i => if i = j then pure none else some <$> f i
  have hmap :
      (ProbComp.eval (OracleComp.pi f)).bind (fun real =>
        (ProbComp.eval (OracleComp.pi q)).map fun shadow i => (shadow i).getD (real i)) =
      ((ProbComp.eval (OracleComp.pi f)).bind fun a =>
        (ProbComp.eval (OracleComp.pi q)).map fun b i => (a i, b i)).map
        (fun pair i => (pair i).2.getD (pair i).1) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hpi := ProbComp.eval_pi_map (α := fun _ => S × Option S) (β := fun _ => S)
    (fun i => do let a ← f i; let b ← q i; return (a, b)) (fun _ p => p.2.getD p.1)
  rw [hmap, ← ProbComp.eval_pi_pair]
  refine hpi.symm.trans (ProbComp.eval_pi_congr fun i => ?_)
  by_cases hi : i = j
  · simp [q, hi]
  · simp only [q, hi, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map, Option.getD_some,
      PMF.bind_pure, PMF.bind_const]

/-! ### Step-level `corruptRouter` laws -/

private def plainSyncSigSt {n : ℕ} {M S Msg : Type} (P : PlainSyncSigProtocol n M S Msg)
    (κ : ℕ) (C : Finset (Fin n)) (st : Vector S n) :
    (corruptRouter C (P.toProtocol κ C)).State :=
  st

private theorem runFrom_plain_inl {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : SyncSigIn n M)
    (k : Option (SyncSigOut n M) → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (queryParty i x >>= k) (plainSyncSigSt P κ C st)) =
      (P.onInput κ i x st[i]).eval.bind fun p =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k p.1) (plainSyncSigSt P κ C (st.set i p.2))) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inl_of_notMem C _ hi]
  have hstep : Machine.closeEval
      (((P.toProtocol κ C).handle (Sum.inl (i, x))).run (plainSyncSigSt P κ C st)) =
      (P.onInput κ i x st[i]).eval.bind fun p =>
        PMF.pure (p.1, plainSyncSigSt P κ C (st.set i p.2)) := by
    simp only [PlainSyncSigProtocol.toProtocol, plainSyncSigSt, StateT.run,
      Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  exact (congrArg (fun μ => PMF.bind μ _) hstep).trans <|
    (PMF.bind_bind (P.onInput κ i x st[i]).eval _ _).trans <|
      congrArg (PMF.bind _) (funext fun p =>
        PMF.pure_bind (p.1, plainSyncSigSt P κ C (st.set i p.2)) _)

private theorem runFrom_plain_inr {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (nq : PlainSyncSigNetQ n Msg)
    (k : RoutedNetR (SyncSigOut n M) (Option Msg) → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (queryAdv (.inr nq) >>= k) (plainSyncSigSt P κ C st)) =
      match nq with
      | .step src dst =>
        (P.send κ src dst st[src]).eval.bind fun p =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (.inr p.1)) (plainSyncSigSt P κ C (st.set src p.2)))
      | .deliver src dst m =>
        (P.recv κ dst src m st[dst]).eval.bind fun s' =>
          Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
            (k (.inr none)) (plainSyncSigSt P κ C (st.set dst s'))) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter C (P.toProtocol κ C)).handle (Sum.inr (Sum.inr nq))).run
        (plainSyncSigSt P κ C st)) =
      match nq with
      | .step src dst =>
        (P.send κ src dst st[src]).eval.bind fun p =>
          PMF.pure (Sum.inr p.1, plainSyncSigSt P κ C (st.set src p.2))
      | .deliver src dst m =>
        (P.recv κ dst src m st[dst]).eval.bind fun s' =>
          PMF.pure (Sum.inr none, plainSyncSigSt P κ C (st.set dst s')) := by
    refine (closeEval_corruptRouter_inr_inr C (P.toProtocol κ C) nq st).trans ?_
    cases nq <;>
      simp only [PlainSyncSigProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

private theorem runFrom_runHonestSched {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (sched : List (SyncSigSchedStep n M))
    (k : Unit → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (st : Vector S n) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched n M Msg sched >>= k) (plainSyncSigSt P κ ∅ st)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k ()) (plainSyncSigSt P κ ∅ st')) := by
  induction sched generalizing st with
  | nil =>
    simp only [runHonestSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inl P κ ∅ (Finset.notMem_empty i)]
      exact congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ih (st.set i s'))
    | relay src dst =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_)
      cases m? with
      | none => exact ih (st.set src s')
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun sDst' => ih ((st.set src s').set dst sDst'))

private theorem runFrom_forgeStep {n : ℕ} {M S Msg β γ α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (recv p : Fin n)
    (realQ : ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) γ)
    (shadowStep : S → ProbComp β) (projS : β → S) (projR : β → γ)
    (contReal : γ → Vector (Option S) n → ProbOracleComp (execSpec n (SyncSigIn n M)
      (SyncSigOut n M) (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (contShadow : β → Vector (Option S) n → ProbOracleComp (execSpec n (SyncSigIn n M)
      (SyncSigOut n M) (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (fallback : ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (realSt st : Vector S n) (hrecv : realSt[recv] = st[recv])
    (hcont : p = recv → ∀ r lSt, contReal (projR r) lSt = contShadow r lSt)
    (hreal : p = recv → ∀ (k' : γ → ProbOracleComp (execSpec n (SyncSigIn n M)
      (SyncSigOut n M) (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α),
      Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (realQ >>= k') (plainSyncSigSt P κ C realSt)) =
      (shadowStep realSt[recv]).eval.bind fun r =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k' (projR r)) (plainSyncSigSt P κ C (realSt.set recv (projS r))))) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
      (if p = recv then realQ >>= fun r => contReal r (maskRecv recv st)
       else match (maskRecv recv st)[p] with
         | some s => ProbOracleComp.sample (shadowStep s) >>= fun r =>
             contShadow r ((maskRecv recv st).set p (some (projS r)))
         | none => fallback)
      (plainSyncSigSt P κ C realSt)) =
    (shadowStep st[p]).eval.bind fun r =>
      let st' := st.set p (projS r)
      Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (contShadow r (maskRecv recv st'))
        (plainSyncSigSt P κ C (realSt.set recv st'[recv]))) := by
  by_cases hp : p = recv
  · simp only [hp, ↓reduceIte]
    rw [hreal hp]
    subst hp
    rw [hrecv]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [hcont rfl, ← maskRecv_set_self p st (projS r)]
    simp only [Fin.getElem_fin, Vector.getElem_set_self]
  · simp only [hp, ↓reduceIte, getElem_maskRecv_ne hp]
    rw [Machine.closeEval_runFrom_sample_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [set_maskRecv_ne hp]
    have hne : (st.set p (projS r))[recv] = realSt[recv] :=
      (Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hp)).trans hrecv.symm
    rw [hne]
    simp only [Fin.getElem_fin, Vector.set_getElem_self]

private def forgeDeliver {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv src dst : Fin n) (m : Msg)
    (rest : List (SyncSigSchedStep n M))
    (k : Vector (Option S) n → ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (lSt : Vector (Option S) n) :
    ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α :=
  if dst = recv then queryAdv (.inr (.deliver src recv m)) >>= fun _ =>
    runForgeSched P κ recv rest lSt >>= k
  else match lSt[dst] with
    | some sDst => ProbOracleComp.sample (P.recv κ dst src m sDst) >>= fun sDst' =>
        runForgeSched P κ recv rest (lSt.set dst (some sDst')) >>= k
    | none => runForgeSched P κ recv rest lSt >>= k

private theorem runForgeSched_partyInput_bind {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv i : Fin n) (x : SyncSigIn n M)
    (rest : List (SyncSigSchedStep n M)) (lSt : Vector (Option S) n)
    (k : Vector (Option S) n → ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α) :
    (runForgeSched P κ recv (.partyInput i x :: rest) lSt >>= k) =
      if i = recv then queryParty recv x >>= fun _ =>
        runForgeSched P κ recv rest lSt >>= k
      else match lSt[i] with
        | some s => ProbOracleComp.sample (P.onInput κ i x s) >>= fun p =>
            runForgeSched P κ recv rest (lSt.set i (some p.2)) >>= k
        | none => runForgeSched P κ recv rest lSt >>= k := by
  dsimp only [runForgeSched]
  split_ifs
  · rw [bind_assoc]
  · cases lSt[i] <;> simp [bind_assoc]

private theorem runForgeSched_relay_bind {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv src dst : Fin n)
    (rest : List (SyncSigSchedStep n M)) (lSt : Vector (Option S) n)
    (k : Vector (Option S) n → ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg))) α) :
    (runForgeSched P κ recv (.relay src dst :: rest) lSt >>= k) =
      if src = recv then queryAdv (.inr (.step recv dst)) >>= fun r =>
        match r with
        | .inr (some m) => forgeDeliver P κ recv src dst m rest k lSt
        | _ => runForgeSched P κ recv rest lSt >>= k
      else match lSt[src] with
        | some sSrc => ProbOracleComp.sample (P.send κ src dst sSrc) >>= fun ⟨m?, sSrc'⟩ =>
            match m? with
            | some m => forgeDeliver P κ recv src dst m rest k (lSt.set src (some sSrc'))
            | none => runForgeSched P κ recv rest (lSt.set src (some sSrc')) >>= k
        | none => runForgeSched P κ recv rest lSt >>= k := by
  dsimp only [runForgeSched]
  by_cases hsrc : src = recv
  · subst hsrc
    simp only [↓reduceIte, bind_assoc]
    refine congrArg (Bind.bind _) (funext fun r => ?_)
    rcases r with _ | (_ | m) <;> try rfl
    by_cases hdst : dst = src <;> simp only [forgeDeliver, hdst, ↓reduceIte, bind_assoc]
    cases lSt[dst] <;> simp only [bind_assoc]
  · simp only [hsrc, ↓reduceIte]
    cases lSt[src] with | none => rfl | some sSrc => ?_
    rw [bind_assoc]
    refine congrArg (ProbOracleComp.sample (P.send κ src dst sSrc) >>= ·)
      (funext fun ⟨m?, sSrc'⟩ => ?_)
    cases m? with | none => rfl | some m => ?_
    by_cases hdst : dst = recv <;> simp only [forgeDeliver, hdst, ↓reduceIte, bind_assoc]
    cases (lSt.set src (some sSrc'))[dst] <;> simp only [bind_assoc]

private theorem runFrom_runForgeSched {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : List (SyncSigSchedStep n M))
    (k : Vector (Option S) n → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (realSt st : Vector S n) (hrecv : realSt[recv] = st[recv]) :
    Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (runForgeSched P κ recv sched (maskRecv recv st) >>= k)
        (plainSyncSigSt P κ C realSt)) =
      (runDirectSched P κ sched st).eval.bind fun st' =>
        Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
          (k (maskRecv recv st')) (plainSyncSigSt P κ C (realSt.set recv st'[recv]))) := by
  induction sched generalizing realSt st with
  | nil =>
    simp only [runForgeSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [← hrecv]
    simp only [Fin.getElem_fin, Vector.set_getElem_self]
  | cons step rest ih =>
    let cont : ∀ {γ : Type}, γ → Vector (Option S) n → ProbOracleComp _ α :=
      fun _ lSt => runForgeSched P κ recv rest lSt >>= k
    have hset (v : Vector S n) (x y : S) : (v.set recv x).set recv y = v.set recv y :=
      Vector.set_set x recv.isLt
    cases step with
    | partyInput i x =>
      dsimp only [runDirectSched]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      rw [runForgeSched_partyInput_bind]
      exact (runFrom_forgeStep P κ C recv i (queryParty recv x) (P.onInput κ i x)
        Prod.snd Prod.fst cont cont (cont () (maskRecv recv st)) realSt st hrecv
        (fun _ _ _ => rfl) fun hi k' => by
          subst hi
          exact runFrom_plain_inl P κ C hR x k' realSt).trans
        (congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => by
          simpa only [hset] using ih (realSt.set recv (st.set i s')[recv]) (st.set i s') (by simp)))
    | relay src dst =>
      dsimp only [runDirectSched]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      rw [runForgeSched_relay_bind]
      refine (runFrom_forgeStep P κ C recv src (queryAdv (.inr (.step recv dst)))
        (P.send κ src dst) Prod.snd (fun p => Sum.inr p.1)
        (fun r lSt => match r with
          | .inr (some m) => forgeDeliver P κ recv src dst m rest k lSt | _ => cont () lSt)
        (fun p lSt => match p.1 with
          | some m => forgeDeliver P κ recv src dst m rest k lSt | none => cont () lSt)
        (cont () (maskRecv recv st)) realSt st hrecv
        (fun hsrc ⟨m?, _⟩ _ => by
          subst hsrc
          cases m? <;> rfl)
        (fun hsrc k' => by
          subst hsrc
          exact runFrom_plain_inr P κ C (.step src dst) k' realSt)).trans
        (congrArg (PMF.bind _) (funext fun ⟨m?, s'⟩ => ?_))
      cases m? with
      | none =>
        simpa only [hset] using ih (realSt.set recv (st.set src s')[recv]) (st.set src s') (by simp)
      | some m =>
        dsimp only [forgeDeliver]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact (runFrom_forgeStep P κ C recv dst (queryAdv (.inr (.deliver src recv m)))
          (P.recv κ dst src m) (fun x => x) (fun _ => Sum.inr none) cont cont
          (cont () (maskRecv recv (st.set src s')))
          (realSt.set recv (st.set src s')[recv]) (st.set src s') (by simp)
          (fun _ _ _ => rfl) (fun hdst k' => by
            subst hdst
            exact runFrom_plain_inr P κ C (.deliver src dst m) k' _)).trans
          (congrArg (PMF.bind _) (funext fun sDst' => by
            simpa only [hset] using ih ((realSt.set recv (st.set src s')[recv]).set recv
              ((st.set src s').set dst sDst')[recv]) ((st.set src s').set dst sDst') (by simp)))

private theorem runFrom_activatePeersRound0_const {n : ℕ} {M S Msg α : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n))
    (sender recv : Fin n) (m₀ : M) (ps : List (Fin n)) (hps : ∀ i ∈ ps, i ≠ recv)
    (k : Unit → ProbOracleComp
      (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) α)
    (μ : S → PMF α)
    (hk : ∀ st : Vector S n,
      (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (k ()) (plainSyncSigSt P κ C st))).map Prod.fst = μ st[recv])
    (st : Vector S n) :
    (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (activatePeersRound0 (Msg := Msg) sender m₀ ps >>= k)
        (plainSyncSigSt P κ C st))).map Prod.fst = μ st[recv] := by
  induction ps generalizing st with
  | nil => simpa [activatePeersRound0] using hk st
  | cons i rest ih =>
    have hi : i ≠ recv := hps i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, j ≠ recv := fun j hj => hps j (List.mem_cons_of_mem _ hj)
    dsimp only [activatePeersRound0]
    rw [bind_assoc]
    by_cases hiC : i ∈ C
    · rw [queryParty, Machine.closeEval_runFrom_query_bind,
        corruptRouter_handle_inl_of_mem C _ hiC, StateT.run_pure, Machine.closeEval_pure,
        PMF.pure_bind]
      exact ih hrest st
    · rw [runFrom_plain_inl P κ C hiC, PMF.map_bind]
      refine (congrArg (PMF.bind _) (funext fun ⟨_, s'⟩ => ?_)).trans (PMF.bind_const _ _)
      have hi_get : (st.set i s')[recv] = st[recv] :=
        Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hi)
      exact (ih hrest (st.set i s')).trans (congrArg μ hi_get)

/-! ### Exact real-world execution laws -/

/-- Exact real-world execution law of `honestSyncSigEnv` against `P.toProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_honestSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) ∅
        (honestSyncSigEnv n M Msg recv sched m) κ z).eval =
      P.acceptGame κ recv (sched κ) (m κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin n)) (P.toProtocol κ ∅)).init =
      ((fun f => plainSyncSigSt P κ ∅ (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [PlainSyncSigProtocol.acceptGame, honestSyncSigEnv,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  dsimp only [Function.comp_def]
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom _
    (plainSyncSigSt P κ ∅ (Vector.ofFn f)))).map Prod.fst = _
  rw [runFrom_runHonestSched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st' => ?_)
  rw [runFrom_plain_inl P κ ∅ (Finset.notMem_empty recv)]
  simp only [PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
    ProbComp.eval_pure]

private noncomputable def forgeBodyPMF {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n) (sched : List (SyncSigSchedStep n M))
    (m : M) (κ : ℕ) (sRecv : S) : PMF Bool :=
  (ProbComp.eval (OracleComp.pi fun i =>
    if i = recv then pure none else some <$> P.init κ i)).bind fun shadow =>
      let merged : Vector S n := Vector.ofFn fun i => (shadow i).getD sRecv
      (runDirectSched P κ sched merged).eval.bind fun st' =>
        (P.onInput κ recv .readInbox st'[recv]).eval.bind fun p =>
          PMF.pure (hasInboxMsg m p.1)

private theorem eval_forge_body_eq {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : ℕ → List (SyncSigSchedStep n M))
    (m : ℕ → M) (κ : ℕ) (realSt : Vector S n) :
    (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
      (do
        let localSt ← ProbOracleComp.sample (initShadow P κ recv)
        let _ ← runForgeSched P κ recv (sched κ) localSt
        let out ← queryParty recv .readInbox
        pure (hasInboxMsg (m κ) out))
      (plainSyncSigSt P κ C realSt))).map Prod.fst =
      forgeBodyPMF P recv (sched κ) (m κ) κ realSt[recv] := by
  rw [Machine.closeEval_runFrom_sample_bind, initShadow, ProbComp.eval_map, PMF.bind_map,
    PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun shadow hsh => ?_
  dsimp only [Function.comp_def]
  have hsh' := (ProbComp.mem_support_pi_iff _ shadow).mp hsh
  have h0 : shadow recv = none := by
    simpa [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hsh' recv
  have hmask : Vector.ofFn shadow =
      maskRecv recv (Vector.ofFn fun i => (shadow i).getD realSt[recv]) := by
    refine Vector.ext fun j hj => ?_
    by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
    · simp [maskRecv, hjr, h0]
    · have hi := hsh' ⟨j, hj⟩
      simp only [hjr, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hi
      obtain ⟨s, _, hs⟩ := hi
      simp [maskRecv, hjr, ← hs]
  have hagree : realSt[recv] = (Vector.ofFn fun i => (shadow i).getD realSt[recv])[recv] := by
    simp [h0]
  rw [hmask, runFrom_runForgeSched P κ C hR (sched κ) _ realSt _ hagree, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun st' => ?_)
  rw [runFrom_plain_inl P κ C hR]
  simp only [Fin.getElem_fin, Vector.getElem_set_self, PMF.map_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of the active peer-impersonation environment `forgeSyncSigEnv`
against `P.toProtocol` and `dummyAdversary` at any corruption set `C` with `recv notin C` (in
particular `C = empty`): identical to `P.acceptGame`. -/
public theorem eval_exec_real_forgeSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    {recv : Fin n} (hR : recv ∉ C) (sched : ℕ → List (SyncSigSchedStep n M))
    (m : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) C
        (forgeSyncSigEnv P recv sched m) κ z).eval =
      P.acceptGame κ recv (sched κ) (m κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter C (P.toProtocol κ C)).init =
      ((fun f => plainSyncSigSt P κ C (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [PlainSyncSigProtocol.acceptGame, forgeSyncSigEnv,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map]
  have hrew : (ProbComp.eval (OracleComp.pi (P.init κ))).bind (fun real =>
      (Machine.closeEval ((corruptRouter C (P.toProtocol κ C)).runFrom
        (do
          let localSt ← ProbOracleComp.sample (initShadow P κ recv)
          let _ ← runForgeSched P κ recv (sched κ) localSt
          let out ← queryParty recv .readInbox
          pure (hasInboxMsg (m κ) out))
        (plainSyncSigSt P κ C (Vector.ofFn real)))).map Prod.fst) =
      ((ProbComp.eval (OracleComp.pi (P.init κ))).bind fun real =>
        (ProbComp.eval (OracleComp.pi fun i =>
          if i = recv then pure none else some <$> P.init κ i)).map
          fun shadow i => (shadow i).getD (real i)).bind fun f =>
            (runDirectSched P κ (sched κ) (Vector.ofFn f)).eval.bind fun st' =>
              (P.onInput κ recv .readInbox st'[recv]).eval.bind fun p =>
                PMF.pure (hasInboxMsg (m κ) p.1) := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun real => ?_)
    rw [eval_forge_body_eq P C hR sched m κ (Vector.ofFn real), forgeBodyPMF]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun shadow hsh => ?_
    have hsh' := (ProbComp.mem_support_pi_iff _ shadow).mp hsh
    have hvec : (Vector.ofFn fun i => (shadow i).getD (Vector.ofFn real)[recv]) =
        Vector.ofFn fun i => (shadow i).getD (real i) := by
      refine Vector.ext fun j hj => ?_
      by_cases hjr : (⟨j, hj⟩ : Fin n) = recv
      · simp [hjr]
      · have hi := hsh' ⟨j, hj⟩
        simp only [hjr, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hi
        obtain ⟨s, _, hs⟩ := hi
        simp [← hs]
    rw [hvec]
  refine hrew.trans ?_
  rw [eval_bind_pi_shadow (P.init κ) recv]
  rfl

/-- Exact real-world execution law of the active MITM message-substitution environment
`mitmSyncSigEnv` against `P.toProtocol` and `dummyAdversary` at any corruption set `C` with
`recv notin C`: activating peers `i != recv` in round `0` leaves honest `recv`'s state untouched,
so the output law is identical to `P.acceptGame` for `m1 kappa`. -/
public theorem eval_exec_real_mitmSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (C : Finset (Fin n))
    (sender : Fin n) {recv : Fin n} (hR : recv ∉ C)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary n _ _) C
        (mitmSyncSigEnv P sender recv sched m₀ m₁) κ z).eval =
      P.acceptGame κ recv (sched κ) (m₁ κ) := by
  rw [← eval_exec_real_forgeSyncSigEnv P C hR sched m₁ κ z]
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.run, Machine.run, Machine.link,
    Machine.link]
  uc_norm
  rw [show (corruptRouter C (P.toProtocol κ C)).init =
      ((fun f => plainSyncSigSt P κ C (Vector.ofFn f)) <$> OracleComp.pi (P.init κ)) from rfl]
  simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  dsimp only [mitmSyncSigEnv, forgeSyncSigEnv]
  refine congrArg (PMF.bind _) (funext fun real => ?_)
  have hps : ∀ i ∈ (List.finRange n).filter (· ≠ recv), i ≠ recv := fun i hi => by
    simpa [List.mem_filter] using hi
  exact (runFrom_activatePeersRound0_const P κ C sender recv (m₀ κ)
    ((List.finRange n).filter (· ≠ recv)) hps _
    (forgeBodyPMF P recv (sched κ) (m₁ κ) κ)
    (eval_forge_body_eq P C hR sched m₁ κ) (Vector.ofFn real)).trans
    (eval_forge_body_eq P C hR sched m₁ κ (Vector.ofFn real)).symm

end Cslib.Crypto.Protocols.UC.SyncSig
