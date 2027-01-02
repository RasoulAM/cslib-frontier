/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.SliceTrack
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Adaptive Pseudorandomness Bounds for Salted Public-Key VRFs

This module proves concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness bounds for the salted
public-key unique-proof VRF defined in `CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs`,
supporting both pre-challenge and post-challenge `eval` queries on any `x ≠ xStar` and reducing
pseudorandomness directly to the adaptive proof-hitting experiment `saltedVrfHitExperiment` and
the equivalent publicly verifiable proof-extraction experiment `saltedVrfForgeExperiment`.

All bounds hold unconditionally at every boundary `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_pkProb`: general `(P, T)`-`BF-ROM` bound
  `P * pMax / |Salt| + Pr[Hit]` for any key generator with public-key max-probability `pMax`.
* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le`: arbitrary-`keyGen` bound `P / |Salt| + Pr[Hit]`.
* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_of_injective`: uniform-secret-key bound
  `P / (|Salt| * |SK|) + Pr[Hit]` when `spec.pkOf` is injective.
* `Cslib.Crypto.AIROM.bfrom_saltedVrfHit_eq_forge`: exact equivalence between proof-hitting and
  publicly verifiable proof extraction (`saltedVrfForgeExperiment`).
* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge`,
  `Cslib.Crypto.AIROM.bfrom_saltedVrf_le_forge_of_injective`: `BF-ROM` bounds stated directly in
  terms of `saltedVrfForgeExperiment`.
* `Cslib.Crypto.AIROM.succProbability_saltedVrfHit_eq_zero_of_zero_queries`: any `0`-RO-query
  online adversary has zero hitting probability for every `q : ℕ`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp SaltedVRF
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### VRF Loop Unfolding, Slice Coupling, and Log Bridge -/

section VRFSlice

variable {Salt PK SK X Out Proof State : Type}

private theorem saltedVrfPostLoop_eq [DecidableEq X]
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) (xStar : X) (r : ℕ)
    (st : Option (State × ((Out × Proof) ⊕ Out))) :
    saltedVrfPostLoop spec a sk B xStar r st =
      B (a, spec.pkOf sk, st) >>= fun resp =>
        match resp with
        | .guess b => pure b
        | .challenge _ _ => pure false
        | .eval x st' =>
          match r with
          | 0 => pure false
          | r' + 1 =>
            if x = xStar then pure false
            else ProbOracleComp.query (a, spec.pkOf sk, x, spec.prove sk x) >>= fun y =>
              saltedVrfPostLoop spec a sk B xStar r' (some (st', .inl (y, spec.prove sk x))) := by
  cases r <;> rw [saltedVrfPostLoop] <;>
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)

private noncomputable def trackLoopBody [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK SK X Proof) (isReal : Bool) (a : Salt) (sk : SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) (r : ℕ) (evalLog : List X)
    (resp : SaltedVRFAction X State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) (Bool × Option X) :=
  match resp with
  | .guess b => pure (b, none)
  | .challenge xStar stStar =>
    if xStar ∈ evalLog then pure (false, none)
    else
      (if isReal then ProbOracleComp.query (a, spec.pkOf sk, xStar, spec.prove sk xStar)
       else ProbOracleComp.sample ($ᵗ Out)) >>= fun yStar =>
        saltedVrfPostLoop spec a sk B xStar r (some (stStar, .inr yStar)) >>=
          fun b => pure (b, some xStar)
  | .eval x st' =>
    match r with
    | 0 => pure (false, none)
    | r' + 1 =>
      let π := spec.prove sk x
      ProbOracleComp.query (a, spec.pkOf sk, x, π) >>= fun y =>
        saltedVrfTrackLoop spec isReal a sk B r' (x :: evalLog) (some (st', .inl (y, π)))

private theorem saltedVrfTrackLoop_eq [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK SK X Proof) (isReal : Bool) (a : Salt) (sk : SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) (r : ℕ) (evalLog : List X)
    (st : Option (State × ((Out × Proof) ⊕ Out))) :
    saltedVrfTrackLoop spec isReal a sk B r evalLog st =
      B (a, spec.pkOf sk, st) >>= trackLoopBody spec isReal a sk B r evalLog := by
  cases r <;> rw [saltedVrfTrackLoop] <;>
    exact congrArg (_ >>= ·) (funext fun resp => by
      cases resp <;> cases isReal <;> simp [trackLoopBody])

private theorem simulate_saltedVrfTrackLoop_eq
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (spec : SaltedVRFSpec PK SK X Proof) (isReal : Bool) (a : Salt) (sk : SK)
    (H₀ : SaltedVRFDomain Salt PK X Proof → Out) (B : SaltedVRFOnline Salt PK X Out Proof State)
    (r : ℕ) (evalLog : List X) (st : Option (State × ((Out × Proof) ⊕ Out))) :
    ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
        (Prod.fst <$> saltedVrfTrackLoop spec isReal a sk B r evalLog st) =
      ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
        (B (a, spec.pkOf sk, st)) >>= fun resp =>
        match resp with
        | .guess b => pure b
        | .challenge xStar stStar =>
          if xStar ∈ evalLog then pure false
          else
            (if isReal then ProbOracleComp.query (xStar, spec.prove sk xStar)
             else ProbOracleComp.sample ($ᵗ Out)) >>= fun yStar =>
              ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
                (saltedVrfPostLoop spec a sk B xStar r (some (stStar, .inr yStar)))
        | .eval x st' =>
          match r with
          | 0 => pure false
          | r' + 1 =>
            let π := spec.prove sk x
            ProbOracleComp.query (x, π) >>= fun y =>
              ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
                (Prod.fst <$> saltedVrfTrackLoop spec isReal a sk B r' (x :: evalLog)
                  (some (st', .inl (y, π)))) := by
  rw [saltedVrfTrackLoop_eq, map_bind, simulate_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | guess b => simp [trackLoopBody]
  | challenge xStar stStar =>
    by_cases hm : xStar ∈ evalLog <;> cases isReal <;>
      simp [trackLoopBody, hm, sliceHandler, map_bind, Functor.map_map, bind_pure_comp,
        simulate_bind, simulate_query, simulate_sample, simulate_pure]
  | eval x st' =>
    cases r <;> simp [trackLoopBody, sliceHandler, map_bind, simulate_bind, simulate_query,
      simulate_pure]

/-- Slice-level hit loop matching `saltedVrfHitExperiment` on an unfixed `(a, pk)`-slice. -/
private noncomputable def hitSliceLoop
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] [DecidableEq Proof]
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (H₀ : SaltedVRFDomain Salt PK X Proof → Out)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ℕ → List X → List (X × Proof) → Option (State × ((Out × Proof) ⊕ Out)) →
      ProbOracleComp (fun _ : X × Proof => Out) Bool
  | r, evalLog, seen, st =>
    bindTrack (ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
      (B (a, spec.pkOf sk, st))) seen fun resp seen' =>
        match resp with
        | .guess _ => pure false
        | .challenge xStar stStar =>
          if xStar ∈ evalLog then pure false
          else
            ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
              bindTrack (ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
                (saltedVrfPostLoop spec a sk B xStar r (some (stStar, .inr yStar)))) seen'
                fun _ s => pure (decide ((xStar, spec.prove sk xStar) ∈ s))
        | .eval x st' =>
          match r with
          | 0 => pure false
          | r' + 1 =>
            let π := spec.prove sk x
            ProbOracleComp.query (x, π) >>= fun y =>
              hitSliceLoop spec a sk H₀ B r' (x :: evalLog) ((x, π) :: seen')
                (some (st', .inl (y, π)))

private theorem run_hitSliceLoop_eq_runState
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] [DecidableEq Proof]
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (H₀ : SaltedVRFDomain Salt PK X Proof → Out) (f : X × Proof → Out)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ∀ (r : ℕ) (evalLog : List X) (st : Option (State × ((Out × Proof) ⊕ Out)))
      (seen : List (X × Proof)) (pre : List (SaltedVRFDomain Salt PK X Proof × Out)),
      (∀ pStar : X × Proof, decide (pStar ∈ seen) =
        pre.any fun q => decide (q.1 = (a, spec.pkOf sk, pStar))) →
      (hitSliceLoop spec a sk H₀ B r evalLog seen st).run (fun p => pure (f p)) =
        ((saltedVrfTrackLoop spec false a sk B r evalLog st).runState
          (fun d l => pure (plantOracle a (spec.pkOf sk) H₀ f d,
            l ++ [(d, plantOracle a (spec.pkOf sk) H₀ f d)]))).run pre >>=
          fun z => match z.1.2 with
            | none => pure false
            | some xStar => pure (z.2.any fun q =>
                decide (q.1 = (a, spec.pkOf sk, xStar, spec.prove sk xStar)))
  | r, evalLog, st, seen, pre, hseen => by
    let logH : SaltedVRFDomain Salt PK X Proof →
        StateT (List (SaltedVRFDomain Salt PK X Proof × Out)) ProbComp Out :=
      fun d l => pure (plantOracle a (spec.pkOf sk) H₀ f d,
        l ++ [(d, plantOracle a (spec.pkOf sk) H₀ f d)])
    let k₂ (resp : SaltedVRFAction X State)
        (pre' : List (SaltedVRFDomain Salt PK X Proof × Out)) : ProbComp Bool :=
      ((trackLoopBody spec false a sk B r evalLog resp).runState logH).run pre' >>= fun z =>
        match z.1.2 with
        | none => pure false
        | some xStar => pure (z.2.any fun q =>
            decide (q.1 = (a, spec.pkOf sk, xStar, spec.prove sk xStar)))
    rw [hitSliceLoop, saltedVrfTrackLoop_eq, runState_bind, StateT.run_bind, bind_assoc]
    refine run_bindTrack_simulate_eq_runState a (spec.pkOf sk) H₀ f (B (a, spec.pkOf sk, st)) _ k₂
      seen pre hseen fun resp seen' pre' hseen' => ?_
    dsimp only [k₂, logH, trackLoopBody]
    cases resp with
    | guess b => simp [runState_pure, StateT.run_pure]
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm, runState_pure, StateT.run_pure]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true, run_bind, run_sample, runState_bind,
          runState_sample, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc, runState_pure,
          StateT.run_pure]
        refine congrArg (($ᵗ Out) >>= ·) (funext fun yStar => ?_)
        exact run_bindTrack_simulate_eq_runState a (spec.pkOf sk) H₀ f _ _
          (fun _ pre'' => pure (pre''.any fun q =>
            decide (q.1 = (a, spec.pkOf sk, xStar, spec.prove sk xStar))))
          seen' pre' hseen' fun _ _ _ hs => by simp [run_pure, hs]
    | eval x st' =>
      cases r with
      | zero => simp [runState_pure, StateT.run_pure]
      | succ r' =>
        let π := spec.prove sk x
        have hseen'' (pStar : X × Proof) : decide (pStar ∈ (x, π) :: seen') =
            (pre' ++ [((a, spec.pkOf sk, x, π), f (x, π))]).any fun q =>
              decide (q.1 = (a, spec.pkOf sk, pStar)) := by
          simp only [List.mem_cons, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
            Prod.mk.injEq, true_and, ← hseen' pStar]
          by_cases hx : pStar = (x, π) <;> simp [hx, Ne.symm]
        simp only [plantOracle, run_bind, run_query, runState_bind, runState_query, StateT.run_bind]
        change (hitSliceLoop spec a sk H₀ B r' (x :: evalLog) ((x, π) :: seen')
            (some (st', .inl (f (x, π), π)))).run (fun q => pure (f q)) =
          (pure (f (x, π), pre' ++ [((a, spec.pkOf sk, x, π), f (x, π))]) >>= fun x_1 =>
            ((saltedVrfTrackLoop spec false a sk B r' (x :: evalLog)
              (some (st', .inl (x_1.1, π)))).runState logH).run x_1.2) >>= _
        rw [pure_bind]
        exact run_hitSliceLoop_eq_runState spec a sk H₀ f B r' (x :: evalLog)
          (some (st', .inl (f (x, π), π))) ((x, π) :: seen')
          (pre' ++ [((a, spec.pkOf sk, x, π), f (x, π))]) hseen''

private theorem abs_cylinderAcc_challenge_step_le
    [Fintype X] [DecidableEq X] [Fintype Proof] [DecidableEq Proof]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (pStar : X × Proof) (post : Out → ProbOracleComp (fun _ : X × Proof => Out) Bool)
    (J : Finset (X × Proof)) (z : X × Proof → Out) (seen : List (X × Proof))
    (hpMem : pStar ∈ J → pStar ∈ seen) :
    |cylinderAcc (uniformOracle (X × Proof) Out) J z (ProbOracleComp.query pStar >>= post) -
      cylinderAcc (uniformOracle (X × Proof) Out) J z (ProbOracleComp.sample ($ᵗ Out) >>= post)| ≤
      cylinderAcc (uniformOracle (X × Proof) Out) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
          bindTrack (post yStar) seen fun _ s => pure (decide (pStar ∈ s))) := by
  by_cases hp : pStar ∈ J
  · have hrhs : cylinderAcc (uniformOracle (X × Proof) Out) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= fun yStar =>
          bindTrack (post yStar) seen fun _ s => pure (decide (pStar ∈ s))) =
        Pr[uniformOracle (X × Proof) Out, {H | ∀ x ∈ J, H x = z x}] := by
      simp only [cylinderAcc_sample_unif_eq, cylinderAcc_bindTrack_mem _ pStar _ _ _ (hpMem hp),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by
          exact_mod_cast Fintype.card_ne_zero (α := Out) : (Fintype.card Out : ℝ) ≠ 0)]
    rw [hrhs]
    have h1 := cylinderAcc_le_cylinder (uniformOracle (X × Proof) Out) J z
      (ProbOracleComp.query pStar >>= post)
    have h2 := cylinderAcc_le_cylinder (uniformOracle (X × Proof) Out) J z
      (ProbOracleComp.sample ($ᵗ Out) >>= post)
    have hnn1 := cylinderAcc_nonneg (uniformOracle (X × Proof) Out) J z
      (ProbOracleComp.query pStar >>= post)
    have hnn2 := cylinderAcc_nonneg (uniformOracle (X × Proof) Out) J z
      (ProbOracleComp.sample ($ᵗ Out) >>= post)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · change |cylinderAcc _ J z (OracleComp.query (Sum.inr pStar) >>= post) - _| ≤ _
    rw [cylinderAcc_split_coord _ z hp, cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun yStar _ =>
      abs_cylinderAcc_insert_sub_le_bindTrack pStar yStar (post yStar) J hp z seen)

private theorem abs_cylinderAcc_vrfLoop_sub_le
    [Fintype X] [DecidableEq X] [Fintype Proof] [DecidableEq Proof]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [DecidableEq Salt] [DecidableEq PK]
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (H₀ : SaltedVRFDomain Salt PK X Proof → Out)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ∀ (r : ℕ) (evalLog : List X) (st : Option (State × ((Out × Proof) ⊕ Out)))
      (J : Finset (X × Proof)) (z : X × Proof → Out) (seen : List (X × Proof)),
      (∀ p ∈ J, p.1 ∈ evalLog ∨ p ∈ seen) →
      |cylinderAcc (uniformOracle (X × Proof) Out) J z
          (ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
            (Prod.fst <$> saltedVrfTrackLoop spec true a sk B r evalLog st)) -
        cylinderAcc (uniformOracle (X × Proof) Out) J z
          (ProbOracleComp.simulate (sliceHandler a (spec.pkOf sk) H₀)
            (Prod.fst <$> saltedVrfTrackLoop spec false a sk B r evalLog st))| ≤
        cylinderAcc (uniformOracle (X × Proof) Out) J z
          (hitSliceLoop spec a sk H₀ B r evalLog seen st)
  | r, evalLog, st, J, z, seen, hinv => by
    rw [simulate_saltedVrfTrackLoop_eq, simulate_saltedVrfTrackLoop_eq, hitSliceLoop]
    refine abs_cylinderAcc_bind_sub_le _ _ _ _ J z seen fun resp J' z' seen' hsub hJ' => ?_
    have hinv' : ∀ p ∈ J', p.1 ∈ evalLog ∨ p ∈ seen' := fun p hp =>
      (hJ' p hp).elim (fun hpJ => (hinv p hpJ).imp_right (hsub p)) Or.inr
    cases resp with
    | guess b => simp
    | challenge xStar stStar =>
      by_cases hm : xStar ∈ evalLog
      · simp [hm]
      · simp only [hm, ↓reduceIte, Bool.false_eq_true]
        exact abs_cylinderAcc_challenge_step_le (xStar, spec.prove sk xStar) _ J' z' seen'
          fun hpJ' => (hinv' _ hpJ').resolve_left hm
    | eval x st' =>
      cases r with
      | zero => simp
      | succ r' =>
        set p : X × Proof := (x, spec.prove sk x)
        change |cylinderAcc _ J' z' (OracleComp.query (Sum.inr p) >>= _) -
            cylinderAcc _ J' z' (OracleComp.query (Sum.inr p) >>= _)| ≤
          cylinderAcc _ J' z' (OracleComp.query (Sum.inr p) >>= _)
        by_cases hp : p ∈ J'
        · rw [cylinderAcc_query_inr_mem _ z' hp, cylinderAcc_query_inr_mem _ z' hp,
            cylinderAcc_query_inr_mem _ z' hp]
          exact abs_cylinderAcc_vrfLoop_sub_le spec a sk H₀ B r' (x :: evalLog) _ J' z'
            (p :: seen') fun q hq =>
              (hinv' q hq).imp (List.mem_cons_of_mem x) (List.mem_cons_of_mem p)
        · rw [cylinderAcc_split_coord _ z' hp, cylinderAcc_split_coord _ z' hp,
            cylinderAcc_split_coord _ z' hp, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ =>
            abs_cylinderAcc_vrfLoop_sub_le spec a sk H₀ B r' (x :: evalLog) _ (insert p J')
              (Function.update z' p y) (p :: seen') fun q hq =>
                (Finset.mem_insert.mp hq).elim (fun hqp => Or.inl (hqp ▸ List.mem_cons_self))
                  fun hqJ' => (hinv' q hqJ').imp (List.mem_cons_of_mem x) (List.mem_cons_of_mem p))

private theorem adv_unfixed_slice_le
    [Fintype Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    [Fintype Out] [Nonempty Out] [Fintype Proof] [DecidableEq Proof]
    {P : ℕ} (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (q : ℕ)
    (B : SaltedVRFOnline Salt PK X Out Proof State) (a : Salt) (sk : SK)
    (hfree : ∀ p : X × Proof, (a, spec.pkOf sk, p) ∉ O.fixed) :
    let pk := spec.pkOf sk
    let hitRun (H : SaltedVRFDomain Salt PK X Proof → Out) : Game :=
      ProbComp.eval (((simulateState logHandler
        (saltedVrfTrackLoop spec false a sk B q [] none)).run []).run fun d => pure (H d)) >>=
        fun z => match z.1.2 with
          | none => PMF.pure false
          | some xStar =>
            PMF.pure (z.2.any fun p => decide (p.1 = (a, pk, xStar, spec.prove sk xStar)))
    (Game.advantage
      (O.toPMF.bind fun H => ProbComp.eval
        ((Prod.fst <$> saltedVrfTrackLoop spec true a sk B q [] none).run fun d => pure (H d)))
      (O.toPMF.bind fun H => ProbComp.eval
        ((Prod.fst <$> saltedVrfTrackLoop spec false a sk B q [] none).run fun d => pure (H d))) :
      ℝ) ≤
      (Game.succProbability (O.toPMF.bind hitRun) : ℝ) := by
  classical
  intro pk hitRun
  have hhit_eq (H₀ : SaltedVRFDomain Salt PK X Proof → Out) (f : X × Proof → Out) :
      Pr[(hitSliceLoop spec a sk H₀ B q [] [] none).run fun p => pure (f p)] =
        (hitRun (plantOracle a pk H₀ f) true).toReal :=
    congrArg (fun ν : Game => (ν true).toReal) <| by
      dsimp only [hitRun]
      rw [run_hitSliceLoop_eq_runState spec a sk H₀ f B q [] none [] [] (by simp),
        ProbComp.eval_bind, run_simulateState]
      exact congrArg (PMF.bind _) (funext fun z => by cases z.1.2 <;> simp [pk, ProbComp.eval_pure])
  simp only [Game.coe_advantage, Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  rw [sum_toReal_plantOracle_eq O a pk hfree (fun H =>
        Pr[(Prod.fst <$> saltedVrfTrackLoop spec true a sk B q [] none).run fun d => pure (H d)]),
    sum_toReal_plantOracle_eq O a pk hfree (fun H =>
        Pr[(Prod.fst <$> saltedVrfTrackLoop spec false a sk B q [] none).run fun d => pure (H d)]),
    sum_toReal_plantOracle_eq O a pk hfree (fun H => (hitRun H true).toReal),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H₀ _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      run_simulate_sliceHandler, hhit_eq] using abs_cylinderAcc_vrfLoop_sub_le spec a sk H₀ B q []
      none ∅ (fun _ => Classical.choice ‹Nonempty Out›) []
      (fun _ hm => absurd hm (Finset.notMem_empty _))) ENNReal.toReal_nonneg

end VRFSlice

/-! ### Main `BF-ROM` Bounds, Proof Extraction Equivalence, and Zero-Query Lemma -/

section MainBFROM

variable {Salt PK SK X Out Proof State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
  [Fintype Out] [Nonempty Out] [Fintype Proof] [DecidableEq Proof]

private theorem bind_comm_pair {α β γ δ : Type} (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ)
    (k : α → β → γ → PMF δ) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => k h a b) =
      (ν₁.bind fun a => ν₂.bind fun b => PMF.pure (a, b)).bind fun p =>
        μ.bind fun h => k h p.1 p.2 := by
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₁) (funext fun _ => PMF.bind_comm ..)

omit [Fintype PK] [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
  [Fintype Proof] [DecidableEq Proof] in
private theorem bad_pairs_mass_le [Finite PK] {P : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) {pMax : ℝ}
    (hpMax : ∀ pk : PK, (ProbComp.eval (spec.pkOf <$> keyGen) pk).toReal ≤ pMax) :
    let bad := O.fixed.image fun d => (d.1, d.2.1)
    let μ : PMF (Salt × SK) :=
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval keyGen).bind fun sk =>
        PMF.pure (a, sk)
    ((μ.bind fun p => PMF.pure (decide ((p.1, spec.pkOf p.2) ∈ bad))) true).toReal ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) := by
  let _ : Fintype PK := Fintype.ofFinite PK
  intro bad μ
  obtain ⟨sk₀, -⟩ := (ProbComp.eval keyGen).support_nonempty
  have henn : (μ.bind fun p => PMF.pure (decide ((p.1, spec.pkOf p.2) ∈ bad))) true =
      (Fintype.card Salt : ℝ≥0∞)⁻¹ * ∑ a : Salt, ∑ pk : PK,
        if (a, pk) ∈ bad then ProbComp.eval (spec.pkOf <$> keyGen) pk else 0 := by
    simp only [μ, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply,
      tsum_fintype, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have hm := congrArg (fun ν : Game => ν true) (PMF.bind_map (ProbComp.eval keyGen) spec.pkOf
      fun pk => PMF.pure (decide ((a, pk) ∈ bad)))
    rw [← ProbComp.eval_map, PMF.bind_apply, PMF.bind_apply, tsum_fintype] at hm
    exact hm.symm.trans (Finset.sum_congr rfl fun pk _ => by
      by_cases h : (a, pk) ∈ bad <;> simp [h, PMF.pure_apply])
  have hne (a : Salt) (pk : PK) :
      (if (a, pk) ∈ bad then ProbComp.eval (spec.pkOf <$> keyGen) pk else 0) ≠ ⊤ := by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]
  rw [henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul,
    ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun pk _ => hne a pk]
  simp_rw [ENNReal.toReal_sum fun pk _ => hne _ pk, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  refine mul_le_mul_of_nonneg_left (by
    rw [← Fintype.sum_prod_type']
    exact ((Finset.sum_le_sum (g := fun p : Salt × PK => if p ∈ bad then pMax else 0)
      fun p _ => by split_ifs <;> [exact hpMax p.2; exact le_rfl]).trans_eq <|
      by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le.trans O.card_le)
          (ENNReal.toReal_nonneg.trans (hpMax (spec.pkOf sk₀))))) (by positivity)

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound (general `keyGen` with max public-key
probability `pMax`).** Supports both pre-challenge and post-challenge `eval` queries on `x ≠ xStar`
and holds unconditionally at all boundaries `P = 0`, `q = 0`, `T = 0`, and `|Salt| = 1`. -/
public theorem bfrom_saltedVrf_le_of_pkProb {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) {pMax : ℝ}
    (hpMax : ∀ pk : PK, (ProbComp.eval (spec.pkOf <$> keyGen) pk).toReal ≤ pMax)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec keyGen q) B)
      (bfromGame O (saltedVrfIdealExperiment spec keyGen q) B) : ℝ) ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q) B) : ℝ) := by
  let bad := O.fixed.image fun d => (d.1, d.2.1)
  let μ : PMF (Salt × SK) :=
    (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval keyGen).bind fun sk => PMF.pure (a, sk)
  let expAt (b : Bool) (p : Salt × SK) : Game := O.toPMF.bind fun H => ProbComp.eval
    ((Prod.fst <$> saltedVrfTrackLoop spec b p.1 p.2 B q [] none).run fun d => pure (H d))
  let hitAt (p : Salt × SK) : Game := O.toPMF.bind fun H =>
    ProbComp.eval (((simulateState logHandler
      (saltedVrfTrackLoop spec false p.1 p.2 B q [] none)).run []).run fun d => pure (H d)) >>=
      fun z => match z.1.2 with
        | none => PMF.pure false
        | some xStar => PMF.pure (z.2.any fun r =>
            decide (r.1 = (p.1, spec.pkOf p.2, xStar, spec.prove p.2 xStar)))
  have hpt (p : Salt × SK) : (Game.advantage (expAt true p) (expAt false p) : ℝ≥0∞) ≤
      PMF.pure (decide ((p.1, spec.pkOf p.2) ∈ bad)) true + hitAt p true := by
    by_cases hp : (p.1, spec.pkOf p.2) ∈ bad
    · simpa only [hp, decide_true, PMF.pure_apply_self] using
        (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simpa only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add] using
        (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).mp
          (by simpa only [ENNReal.coe_toReal, Game.coe_succProbability] using
            adv_unfixed_slice_le O spec q B p.1 p.2 fun x hx =>
              hp (Finset.mem_image.mpr ⟨(p.1, spec.pkOf p.2, x), hx, rfl⟩))
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    ((Game.coe_advantage_bind_le_tsum μ (expAt true) (expAt false)).trans <|
      (tsum_le_tsum fun p => (mul_le_mul_of_nonneg_left (hpt p) zero_le).trans_eq
        (mul_add ..)).trans (by rw [tsum_add, ← PMF.bind_apply, ← PMF.bind_apply]))
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.coe_toReal] at hr
  rw [show bfromGame O (saltedVrfRealExperiment spec keyGen q) B = μ.bind (expAt true) by
        simpa only [bfromGame, evalAgainstOracle, saltedVrfRealExperiment, run_bind, run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform] using bind_comm_pair O.toPMF _ _ _,
    show bfromGame O (saltedVrfIdealExperiment spec keyGen q) B = μ.bind (expAt false) by
        simpa only [bfromGame, evalAgainstOracle, saltedVrfIdealExperiment, run_bind, run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform] using bind_comm_pair O.toPMF _ _ _,
    show bfromGame O (saltedVrfHitExperiment spec keyGen q) B = μ.bind hitAt by
        simpa only [bfromGame, evalAgainstOracle, saltedVrfHitExperiment, run_bind, run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform] using (bind_comm_pair O.toPMF _ _ _).trans
          (congrArg (PMF.bind μ) (funext fun p => congrArg (PMF.bind O.toPMF) (funext fun H =>
            congrArg (PMF.bind _) (funext fun z => by
              cases z.1.2 <;> simp [run_pure, ProbComp.eval_pure])))),
    Game.coe_succProbability]
  exact hr.trans (add_le_add (bad_pairs_mass_le O spec keyGen hpMax) le_rfl)

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound (arbitrary `keyGen`).** -/
public theorem bfrom_saltedVrf_le {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec keyGen q) B)
      (bfromGame O (saltedVrfIdealExperiment spec keyGen q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q) B) : ℝ) := by
  simpa only [mul_one] using bfrom_saltedVrf_le_of_pkProb O spec keyGen (pMax := 1)
    (fun pk => Probability.PMF.toReal_apply_le_one _ pk) B

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound (uniform `sk` with injective `pkOf`).** -/
public theorem bfrom_saltedVrf_le_of_injective [Fintype SK] [Nonempty SK] {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec ($ᵗ SK) q) B)
      (bfromGame O (saltedVrfIdealExperiment spec ($ᵗ SK) q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) +
        (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec ($ᵗ SK) q) B) : ℝ) := by
  have hpMax (pk : PK) : (ProbComp.eval (spec.pkOf <$> ($ᵗ SK)) pk).toReal ≤
      (Fintype.card SK : ℝ)⁻¹ := by
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype]
    by_cases h : ∃ sk : SK, spec.pkOf sk = pk
    · obtain ⟨sk₀, rfl⟩ := h
      rw [Finset.sum_eq_single sk₀]
      · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      · intro sk _ hne
        simp [Ne.symm (hinj.ne hne)]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    · push Not at h
      rw [Finset.sum_eq_zero fun sk _ => by simp [Ne.symm (h sk)], ENNReal.toReal_zero]
      positivity
  have hb := bfrom_saltedVrf_le_of_pkProb (q := q) O spec ($ᵗ SK) hpMax B
  have heq : (P : ℝ) * (Fintype.card SK : ℝ)⁻¹ / (Fintype.card Salt : ℝ) =
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) := by
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (Fintype.card SK : ℝ), ← div_eq_mul_inv]
  rwa [heq] at hb

/-- Proof-hitting (`saltedVrfHitExperiment`) and publicly verifiable proof extraction
(`saltedVrfForgeExperiment`) induce identical `BF-ROM` games by uniqueness and completeness. -/
public theorem bfrom_saltedVrfHit_eq_forge {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    bfromGame O (saltedVrfHitExperiment spec keyGen q) B =
      bfromGame O (saltedVrfForgeExperiment spec keyGen q) B := by
  simp only [bfromGame, evalAgainstOracle, saltedVrfHitExperiment, saltedVrfForgeExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun z => ?_))))
  cases z.1.2 with
  | none => rfl
  | some xStar =>
    simp only [run_pure, ProbComp.eval_pure]
    refine congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
    simp only [List.any_eq_true, decide_eq_true_eq]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rcases p with ⟨⟨a', pk', x', π'⟩, y'⟩
    constructor
    · intro h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, rfl, rfl, spec.complete sk xStar⟩
    · rintro ⟨ha, hpk, hx, hv⟩
      subst ha
      subst hpk
      subst hx
      have hπ : π' = spec.prove sk x' :=
        spec.unique (spec.pkOf sk) x' π' (spec.prove sk x') hv (spec.complete sk x')
      simp [hπ]

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound (publicly verifiable proof extraction).** -/
public theorem bfrom_saltedVrf_le_forge {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec keyGen q) B)
      (bfromGame O (saltedVrfIdealExperiment spec keyGen q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec keyGen q) B) : ℝ) := by
  rw [← bfrom_saltedVrfHit_eq_forge O spec keyGen B]
  exact bfrom_saltedVrf_le O spec keyGen B

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound (uniform `sk`, injective `pkOf`,
publicly verifiable proof extraction).** -/
public theorem bfrom_saltedVrf_le_forge_of_injective [Fintype SK] [Nonempty SK] {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    (Game.advantage (bfromGame O (saltedVrfRealExperiment spec ($ᵗ SK) q) B)
      (bfromGame O (saltedVrfIdealExperiment spec ($ᵗ SK) q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) +
        (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec ($ᵗ SK) q) B) : ℝ) := by
  rw [← bfrom_saltedVrfHit_eq_forge O spec ($ᵗ SK) B]
  exact bfrom_saltedVrf_le_of_injective O spec hinj B

private theorem runState_log_eq_of_zero {Q M α : Type} (H : Q → M)
    {p : ProbOracleComp (fun _ : Q => M) α} (hp : p.IsQueryBounded 0)
    (l : List (Q × M)) {z : α × List (Q × M)}
    (hz : z ∈ (ProbComp.eval ((p.runState fun q m => pure (H q, m ++ [(q, H q)])).run l)).support) :
    z.2 = l := by
  change z ∈ (ProbComp.eval ((p.runState fun q m =>
    (fun r => (r, m ++ [(q, r)])) <$> pure (H q)).run l)).support at hz
  rw [runState_log_append, ProbComp.eval_map, PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hp.length_runLog_le _ w hw))
  simp [hnil]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
  [Fintype X] [Fintype Out] [Nonempty Out] [Fintype Proof] [DecidableEq Proof] in
private theorem runState_postLoop_ne_xStar
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (xStar : X) (H : SaltedVRFDomain Salt PK X Proof → Out) :
    ∀ (r : ℕ) (st : Option (State × ((Out × Proof) ⊕ Out)))
      (l : List (SaltedVRFDomain Salt PK X Proof × Out))
      (z : Bool × List (SaltedVRFDomain Salt PK X Proof × Out)),
      (∀ p ∈ l, p.1.2.2.1 ≠ xStar) →
      z ∈ (ProbComp.eval (((saltedVrfPostLoop spec a sk B xStar r st).runState
        fun d m => pure (H d, m ++ [(d, H d)])).run l)).support →
      ∀ p ∈ z.2, p.1.2.2.1 ≠ xStar
  | r, st, l, z, hl, hz => by
    rw [saltedVrfPostLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have hwl : w.2 = l := runState_log_eq_of_zero H (hB _) l hw
    cases hresp : w.1 with
    | guess b =>
      simp only [hresp, runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hzw
      exact (Prod.mk.inj hzw).2 ▸ hwl ▸ hl
    | challenge _ _ =>
      simp only [hresp, runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hzw
      exact (Prod.mk.inj hzw).2 ▸ hwl ▸ hl
    | eval x st' =>
      cases r with
      | zero =>
        simp only [hresp, runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hzw
        exact (Prod.mk.inj hzw).2 ▸ hwl ▸ hl
      | succ r' =>
        by_cases hx : x = xStar
        · simp only [hresp, hx, ↓reduceIte, runState_pure, StateT.run_pure, ProbComp.eval_pure,
            PMF.support_pure, Set.mem_singleton_iff] at hzw
          exact (Prod.mk.inj hzw).2 ▸ hwl ▸ hl
        · simp only [hresp, hx, ↓reduceIte, runState_bind, runState_query, StateT.run_bind] at hzw
          change z ∈ (ProbComp.eval (pure (H (a, spec.pkOf sk, x, spec.prove sk x),
            w.2 ++ [((a, spec.pkOf sk, x, spec.prove sk x),
              H (a, spec.pkOf sk, x, spec.prove sk x))]) >>= _)).support at hzw
          rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hzw
          refine runState_postLoop_ne_xStar spec a sk hB xStar H r' _ _ z (fun p hp => ?_) hzw
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hl p (hwl ▸ hp1)
          · simp only [List.mem_singleton] at hp2
            simpa [hp2] using hx

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
  [Fintype X] [Fintype Proof] [DecidableEq Proof] in
private theorem runState_trackLoop_ne_xStar
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (H : SaltedVRFDomain Salt PK X Proof → Out) :
    ∀ (r : ℕ) (evalLog : List X) (st : Option (State × ((Out × Proof) ⊕ Out)))
      (l : List (SaltedVRFDomain Salt PK X Proof × Out))
      (z : (Bool × Option X) × List (SaltedVRFDomain Salt PK X Proof × Out)),
      (∀ p ∈ l, p.1.2.2.1 ∈ evalLog) →
      z ∈ (ProbComp.eval (((saltedVrfTrackLoop spec false a sk B r evalLog st).runState
        fun d m => pure (H d, m ++ [(d, H d)])).run l)).support →
      ∀ xStar, z.1.2 = some xStar → ∀ p ∈ z.2, p.1.2.2.1 ≠ xStar
  | r, evalLog, st, l, z, hl, hz, xStar, hchal => by
    rw [saltedVrfTrackLoop_eq, runState_bind, StateT.run_bind, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    have hwl : w.2 = l := runState_log_eq_of_zero H (hB _) l hw
    dsimp only [trackLoopBody] at hzw
    cases hresp : w.1 with
    | guess b =>
      simp only [hresp, runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hzw
      obtain ⟨hz1, -⟩ := Prod.mk.inj hzw
      rw [hz1] at hchal
      simp at hchal
    | challenge x' st' =>
      by_cases hm : x' ∈ evalLog
      · simp only [hresp, hm, ↓reduceIte, runState_pure, StateT.run_pure, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hzw
        obtain ⟨hz1, -⟩ := Prod.mk.inj hzw
        rw [hz1] at hchal
        simp at hchal
      · simp only [hresp, hm, ↓reduceIte, Bool.false_eq_true, runState_bind, runState_sample,
          StateT.run_bind, StateT.run_lift, runState_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.mem_support_bind_iff] at hzw
        obtain ⟨yStar, hyStar, u, hu, hzu⟩ := hzw
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hyStar hzu
        obtain ⟨y0, -, hyEq⟩ := hyStar
        obtain ⟨hz1, hz2⟩ := Prod.mk.inj hzu
        rw [hz1] at hchal
        cases hchal
        rw [hz2]
        rw [hyEq] at hu
        exact runState_postLoop_ne_xStar spec a sk hB xStar H r _ w.2 u
          (fun p hp heq => hm (heq ▸ hl p (hwl ▸ hp))) hu
    | eval x st' =>
      cases r with
      | zero =>
        simp only [hresp, runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hzw
        obtain ⟨hz1, -⟩ := Prod.mk.inj hzw
        rw [hz1] at hchal
        simp at hchal
      | succ r' =>
        simp only [hresp, runState_bind, runState_query, StateT.run_bind] at hzw
        change z ∈ (ProbComp.eval (pure (H (a, spec.pkOf sk, x, spec.prove sk x),
          w.2 ++ [((a, spec.pkOf sk, x, spec.prove sk x),
            H (a, spec.pkOf sk, x, spec.prove sk x))]) >>= _)).support at hzw
        rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hzw
        refine runState_trackLoop_ne_xStar spec a sk hB H r' (x :: evalLog) _ _ z
          (fun p hp => ?_) hzw xStar hchal
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_cons_of_mem x (hl p (hwl ▸ hp1))
        · simp only [List.mem_singleton] at hp2
          simp [hp2]

/-- Any `0`-RO-query online adversary has zero hitting probability in `saltedVrfHitExperiment`,
even with arbitrarily many adaptive pre- and post-challenge `eval` queries `q`. -/
public theorem succProbability_saltedVrfHit_eq_zero_of_zero_queries {P q : ℕ}
    (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P)
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q) B) = 0 := by
  have hgame : bfromGame O (saltedVrfHitExperiment spec keyGen q) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedVrfHitExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun z hz => ?_).trans (PMF.bind_const _ _)
    cases hc : z.1.2 with
    | none => simp [run_pure, ProbComp.eval_pure]
    | some xStar =>
      simp only [run_pure, ProbComp.eval_pure]
      rw [run_simulateState] at hz
      have hne :=
        runState_trackLoop_ne_xStar spec a sk hB H q [] none [] z (by simp) hz xStar hc
      have hfalse : (z.2.any fun p =>
          decide (p.1 = (a, spec.pkOf sk, xStar, spec.prove sk xStar))) = false :=
        List.any_eq_false.mpr fun p hp h => by
          have heq := of_decide_eq_true h
          exact hne p hp (by simp [heq])
      rw [hfalse]
  simp [hgame, Game.succProbability]

end MainBFROM

end Cslib.Crypto.AIROM
