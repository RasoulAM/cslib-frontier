/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Planting, Hitting, and Cylinder Engine for Salted Password Hashing

Internal engine (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash`) proving
the good-salt planting coupling, hitting-probability bounds, cylinder-acceptance induction, and
bad-salt probability split used for the main `BF-ROM` theorems.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Deterministic execution of `buildPwdFile` against an oracle `H` (internal). -/
public theorem run_buildPwdFile {U K PW Out : Type} [Fintype U] (H : K × PW → Out)
    (a : U → K) (pw : U → PW) :
    (buildPwdFile a pw).run (fun x => pure (H x)) = pure (fun j => (a j, H (a j, pw j))) := by
  simp only [buildPwdFile, run_bind, ProbOracleComp.run_pi_query, pure_bind, run_pure,
    Equiv.symm_apply_apply]


section Helpers

variable {U K PW Out : Type}

private noncomputable def plantVec (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) : K × PW → Out :=
  Function.extend (fun j : U => (a j, pw j)) y H

private theorem plantVec_apply_pair {a : U → K} (hinj : Function.Injective a)
    (pw : U → PW) (y : U → Out) (H : K × PW → Out) (j : U) :
    plantVec a pw y H (a j, pw j) = y j :=
  Function.Injective.extend_apply (fun _ _ h => hinj (congrArg Prod.fst h)) y H j

private theorem plantVec_of_not_exists (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) {q : K × PW} (hq : ¬ ∃ j : U, q = (a j, pw j)) :
    plantVec a pw y H q = H q :=
  Function.extend_apply' y H q fun ⟨j, hj⟩ => hq ⟨j, hj.symm⟩

private theorem sum_plantVec_eq [Fintype U] [DecidableEq U] [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW]
    [Fintype Out] [Nonempty Out] {P : ℕ} (O : BitFixingOracle (K × PW) Out P)
    {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (pw : U → PW)
    (k : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) Bool) :
    ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= k).run fun x => pure (H x)] =
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
          Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)] := by
  have hp := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (O.toPMF_bind_bind_extend (e := fun j : U => (a j, pw j))
      (fun _ _ h => hinj (congrArg Prod.fst h))
      (fun j hm => hfree j _ hm rfl)
      fun H => ProbComp.eval ((buildPwdFile a pw >>= k).run fun x => pure (H x))).symm
  simp only [uniformOracle, Probability.PMF.bind_apply_toReal] at hp
  refine hp.trans (Finset.sum_congr rfl fun H _ => congrArg _ (Finset.sum_congr rfl fun y _ =>
    congrArg _ ?_))
  rw [run_bind, run_buildPwdFile, pure_bind]
  change Pr[(k fun j => (a j, plantVec a pw y H (a j, pw j))).run
      fun x => pure (plantVec a pw y H x)] =
    Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)]
  simp only [plantVec_apply_pair hinj]

private noncomputable def flagPwdOracle (a : U → K) (pw : U → PW) (H : K × PW → Out) :
    (K × PW) → StateT Bool ProbComp Out :=
  open Classical in fun q s => pure (H q, s || decide (∃ j : U, q = (a j, pw j)))

private noncomputable def evalHitExact (a : U → K) (pw : U → PW) (H : K × PW → Out) (s : Bool)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagPwdOracle a pw H)).run s >>= fun vh => pure (vh.2 || check vh.1)

private theorem prob_evalHitExact_inl (a : U → K) (pw : U → PW) (H : K × PW → Out) (s : Bool)
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (check : U × PW → Bool) :
    Pr[evalHitExact a pw H s (OracleComp.query (Sum.inl m) >>= cont) check] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHitExact a pw H s (cont c) check] := by
  have heq : evalHitExact a pw H s (OracleComp.query (Sum.inl m) >>= cont) check =
      ProbComp.unifFin m >>= fun c => evalHitExact a pw H s (cont c) check := by
    simp only [evalHitExact, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalHitExact_true (a : U → K) (pw : U → PW) (H : K × PW → Out)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) :
    Pr[evalHitExact a pw H true p check] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalHitExact, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalHitExact a pw H true (OracleComp.query (Sum.inl m) >>= cont) check] = 1
      rw [prob_evalHitExact_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalHitExact a pw H true (ProbOracleComp.query q >>= cont) check] = 1
      simp only [evalHitExact, runState_bind, runState_query] at ih ⊢
      exact ih (H q)

private theorem prob_evalHitExact_inr (a : U → K) (pw : U → PW) (H : K × PW → Out) (q : K × PW)
    (cont : Out → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) (check : U × PW → Bool) :
    Pr[evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) check] =
      open Classical in
      if ∃ j : U, q = (a j, pw j) then 1 else Pr[evalHitExact a pw H false (cont (H q)) check] := by
  classical
  have heq : evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) check =
      evalHitExact a pw H (decide (∃ j : U, q = (a j, pw j))) (cont (H q)) check := by
    change evalHitExact a pw H false (ProbOracleComp.query q >>= cont) check = _
    simp only [evalHitExact, runState_bind, runState_query]
    rfl
  rw [heq]
  by_cases h : ∃ j : U, q = (a j, pw j) <;> simp [h, prob_evalHitExact_true]

private theorem sum_hit_coord_le [Fintype U] [DecidableEq U] [Fintype PW] (D : ProbComp PW)
    {pMax : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    {a : U → K} (hinj : Function.Injective a) (q : K × PW) :
    ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
        (open Classical in if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0) ≤ pMax := by
  classical
  obtain ⟨x₀, _⟩ := (ProbComp.eval D).support_nonempty
  have hp0 : 0 ≤ pMax := ENNReal.toReal_nonneg.trans (hpMax x₀)
  by_cases hj : ∃ j0 : U, q.1 = a j0
  · obtain ⟨j0, hj0⟩ := hj
    have hiff (pw : U → PW) : (∃ j : U, q = (a j, pw j)) ↔ pw j0 = q.2 :=
      ⟨fun ⟨j, e⟩ => by
        have hjj : j = j0 := hinj ((congrArg Prod.fst e).symm.trans hj0)
        simpa [hjj] using (congrArg Prod.snd e).symm,
       fun h => ⟨j0, Prod.ext hj0 h.symm⟩⟩
    simp_rw [hiff, ProbComp.eval_sampleEach]
    rw [Probability.PMF.sum_pi_mul_eval (fun _ : U => ProbComp.eval D) j0
      fun p => if p = q.2 then (1 : ℝ) else 0]
    simpa using hpMax q.2
  · have hno (pw : U → PW) : ¬ ∃ j : U, q = (a j, pw j) := fun ⟨j, e⟩ =>
      hj ⟨j, congrArg Prod.fst e⟩
    simp [hno, hp0]

private theorem expect_evalHitExact_le [Fintype U] [DecidableEq U] [Fintype PW] (D : ProbComp PW)
    {pMax c : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    {a : U → K} (hinj : Function.Injective a) (H : K × PW → Out)
    (check : (U → PW) → U × PW → Bool)
    (hcheck : ∀ res : U × PW,
        ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
          (if check pw res then (1 : ℝ) else 0) ≤ c)
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
        Pr[evalHitExact a pw H false p (check pw)] ≤ (k : ℝ) * pMax + c := by
  classical
  obtain ⟨x₀, _⟩ := (ProbComp.eval D).support_nonempty
  have hp0 : 0 ≤ pMax := ENNReal.toReal_nonneg.trans (hpMax x₀)
  induction hp with
  | pure res n =>
    have hrew (pw : U → PW) :
        Pr[evalHitExact a pw H false (pure res) (check pw)] =
          if check pw res then (1 : ℝ) else 0 := by
      change Pr[(ProbOracleComp.runState (pure res) (flagPwdOracle a pw H)).run false >>=
        fun vh => pure (vh.2 || check pw vh.1)] = _
      rw [runState_pure]
      simp only [StateT.run_pure, pure_bind, Bool.false_or]
      cases check pw res <;> simp
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun pw _ => congrArg
      (((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal * ·) (hrew pw)
    linarith [hcheck res, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp0, hs]
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      have hrew := Finset.sum_congr (s₁ := Finset.univ) rfl fun pw _ => congrArg
        (((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal * ·)
        (prob_evalHitExact_inl a pw H false m cont (check pw))
      simp_rw [hrew, mul_left_comm _ (((m + 1 : ℕ) : ℝ)⁻¹), Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hstep (pw : U → PW) :
          Pr[evalHitExact a pw H false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (check pw)] ≤
            (if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0) +
              Pr[evalHitExact a pw H false (cont (H q)) (check pw)] := by
        change Pr[evalHitExact a pw H false (OracleComp.query (Sum.inr q) >>= cont) (check pw)] ≤ _
        rw [prob_evalHitExact_inr]
        split_ifs
        · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · exact (zero_add _).symm.le
      calc ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
              Pr[evalHitExact a pw H false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (check pw)]
          ≤ (∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
                (if ∃ j : U, q = (a j, pw j) then (1 : ℝ) else 0)) +
              ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
                Pr[evalHitExact a pw H false (cont (H q)) (check pw)] := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun pw _ => by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (hstep pw) ENNReal.toReal_nonneg
        _ ≤ pMax + ((n : ℝ) * pMax + c) :=
            add_le_add (sum_hit_coord_le D hpMax hinj q) (ih (H q))
        _ = ((n + 1 : ℕ) : ℝ) * pMax + c := by
            push_cast
            ring

private noncomputable def appendCheckQuery (a : U → K)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) (U × PW) :=
  p >>= fun res => ProbOracleComp.query (a res.1, res.2) >>= fun _ => pure res

private theorem isQueryBounded_appendCheckQuery (a : U → K) {T : ℕ}
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} (hp : p.IsQueryBounded T) :
    (appendCheckQuery a p).IsQueryBounded (T + 1) :=
  hp.bind fun res => (IsQueryBounded.query (a res.1, res.2)).bind fun _ => .pure res 0

private noncomputable def preimgCheck (a : U → K) (y : U → Out)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open Classical in
  p >>= fun res => ProbOracleComp.query (a res.1, res.2) >>= fun y' => pure (decide (y' = y res.1))

private noncomputable def hitPreimgProg (a : U → K) (y : U → Out) :
    ProbOracleComp (fun _ : K × PW => Out) (U × PW) →
      ProbOracleComp (fun _ : K × PW => Out) Bool
  | .pure _ => pure false
  | .liftBind (Sum.inl m) cont =>
    PFunctor.FreeM.liftBind (Sum.inl m) fun c => hitPreimgProg a y (cont c)
  | .liftBind (Sum.inr q) cont =>
    open Classical in
    PFunctor.FreeM.liftBind (Sum.inr q) fun r =>
      if ∃ j : U, q.1 = a j ∧ r = y j then pure true else hitPreimgProg a y (cont r)

private theorem hitPreimgProg_pure (a : U → K) (y : U → Out) (res : U × PW) :
    hitPreimgProg a y (pure res) = pure false := rfl

private theorem hitPreimgProg_inl (a : U → K) (y : U → Out) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    hitPreimgProg a y (OracleComp.query (Sum.inl m) >>= cont) =
      (OracleComp.query (Sum.inl m) :
        ProbOracleComp (fun _ : K × PW => Out) (Fin (m + 1))) >>=
        fun c => hitPreimgProg a y (cont c) := by
  change hitPreimgProg a y (PFunctor.FreeM.liftBind (Sum.inl m) cont) = _
  rw [hitPreimgProg]
  rfl

private theorem hitPreimgProg_inr (a : U → K) (y : U → Out) (q : K × PW)
    (cont : Out → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    hitPreimgProg a y (OracleComp.query (Sum.inr q) >>= cont) =
      open Classical in
      (OracleComp.query (Sum.inr q) : ProbOracleComp (fun _ : K × PW => Out) Out) >>= fun r =>
        if ∃ j : U, q.1 = a j ∧ r = y j then pure true else hitPreimgProg a y (cont r) := by
  change hitPreimgProg a y (PFunctor.FreeM.liftBind (Sum.inr q) cont) = _
  rw [hitPreimgProg]
  rfl

private theorem prob_hitPreimg_inr (a : U → K) (y : U → Out) (H : K × PW → Out) (q : K × PW)
    (cont : Out → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    Pr[(hitPreimgProg a y (appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont))).run
        fun x => pure (H x)] =
      open Classical in
      if ∃ j : U, q.1 = a j ∧ H q = y j then 1
      else Pr[(hitPreimgProg a y (appendCheckQuery a (cont (H q)))).run fun x => pure (H x)] := by
  classical
  have hap : appendCheckQuery a (OracleComp.query (Sum.inr q) >>= cont) =
      (OracleComp.query (Sum.inr q) : ProbOracleComp (fun _ : K × PW => Out) Out) >>=
        fun r => appendCheckQuery a (cont r) :=
    bind_assoc _ _ _
  rw [hap, hitPreimgProg_inr, prob_run_query_inr]
  split_ifs <;> simp

private theorem plant_preimg_pure_le (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) (check : U × PW → Bool) (res : U × PW) :
    Pr[(preimgCheck a y (pure res)).run fun x => pure (plantVec a pw y H x)] ≤
      Pr[evalHitExact a pw H false (appendCheckQuery a (pure res)) check] +
        Pr[(hitPreimgProg a y (appendCheckQuery a (pure res))).run fun x => pure (H x)] := by
  classical
  have h1 : Pr[(preimgCheck a y (pure res)).run fun x => pure (plantVec a pw y H x)] =
      if plantVec a pw y H (a res.1, res.2) = y res.1 then 1 else 0 := by
    simp only [preimgCheck, pure_bind, run_bind, run_query, run_pure, ProbComp.eval_pure]
    split_ifs <;> simp [*]
  have h2 : (if ∃ j : U, (a res.1, res.2) = (a j, pw j) then (1 : ℝ) else 0) ≤
      Pr[evalHitExact a pw H false
        (OracleComp.query (Sum.inr (a res.1, res.2)) >>= fun _ => pure res) check] := by
    rw [prob_evalHitExact_inr]
    split_ifs <;> simp [evalHitExact, runState_pure]
  have h3 : Pr[(hitPreimgProg a y
      (OracleComp.query (Sum.inr (a res.1, res.2)) >>= fun _ => pure res)).run
        fun x => pure (H x)] =
      if ∃ j : U, a res.1 = a j ∧ H (a res.1, res.2) = y j then 1 else 0 := by
    rw [hitPreimgProg_inr, prob_run_query_inr]
    split_ifs <;> simp [hitPreimgProg_pure]
  change Pr[(preimgCheck a y (pure res)).run fun x => pure (plantVec a pw y H x)] ≤
    Pr[evalHitExact a pw H false
      (OracleComp.query (Sum.inr (a res.1, res.2)) >>= fun _ => pure res) check] +
    Pr[(hitPreimgProg a y
      (OracleComp.query (Sum.inr (a res.1, res.2)) >>= fun _ => pure res)).run
        fun x => pure (H x)]
  rw [h1, h3]
  by_cases he : ∃ j : U, (a res.1, res.2) = (a j, pw j)
  · rw [ite_eq_left he] at h2
    split_ifs <;> linarith
  · rw [ite_eq_right he] at h2
    rw [plantVec_of_not_exists a pw y H he]
    split_ifs with hy hhit <;> first | linarith | exact absurd ⟨res.1, rfl, hy⟩ hhit

private theorem plant_le_evalHit (a : U → K) (pw : U → PW) (y : U → Out)
    (H : K × PW → Out) (check : U × PW → Bool) (isPreimg : Bool)
    (p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    Pr[(if isPreimg then preimgCheck a y p else p >>= fun res => pure (check res)).run
        fun x => pure (plantVec a pw y H x)] ≤
      Pr[evalHitExact a pw H false (if isPreimg then appendCheckQuery a p else p) check] +
        Pr[(if isPreimg then hitPreimgProg a y (appendCheckQuery a p) else pure false).run
          fun x => pure (H x)] := by
  classical
  induction p using OracleComp.induction with
  | pure res =>
    cases isPreimg
    · simp [evalHitExact, runState_pure]
    · exact plant_preimg_pure_le a pw y H check res
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont =
        OracleComp.query (Sum.inl m) >>= cont from rfl]
      cases isPreimg
      · simp only [Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ENNReal.toReal_zero, add_zero] at ih ⊢
        rw [bind_assoc, prob_run_query_inl, prob_evalHitExact_inl]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
      · simp only [↓reduceIte] at ih ⊢
        rw [show appendCheckQuery a (OracleComp.query (Sum.inl m) >>= cont) =
            (OracleComp.query (Sum.inl m) :
              ProbOracleComp (fun _ : K × PW => Out) (Fin (m + 1))) >>=
              fun c => appendCheckQuery a (cont c) from bind_assoc _ _ _,
          show preimgCheck a y (OracleComp.query (Sum.inl m) >>= cont) =
            (OracleComp.query (Sum.inl m) :
              ProbOracleComp (fun _ : K × PW => Out) (Fin (m + 1))) >>=
              fun c => preimgCheck a y (cont c) from bind_assoc _ _ _,
          hitPreimgProg_inl, prob_run_query_inl, prob_evalHitExact_inl, prob_run_query_inl,
          ← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q =>
      rw [show PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont =
        OracleComp.query (Sum.inr q) >>= cont from rfl]
      cases isPreimg
      · simp only [Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ENNReal.toReal_zero, add_zero] at ih ⊢
        rw [bind_assoc, prob_run_query_inr, prob_evalHitExact_inr]
        by_cases hq : ∃ j : U, q = (a j, pw j)
        · rw [ite_eq_left hq]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right hq, plantVec_of_not_exists a pw y H hq]
          exact ih (H q)
      · simp only [↓reduceIte] at ih ⊢
        rw [prob_hitPreimg_inr]
        simp only [preimgCheck, appendCheckQuery, bind_assoc]
        rw [prob_run_query_inr, prob_evalHitExact_inr]
        by_cases he : ∃ j : U, q = (a j, pw j)
        · rw [ite_eq_left he]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by split_ifs <;> positivity))
        · rw [ite_eq_right he, plantVec_of_not_exists a pw y H he]
          split_ifs
          · exact (Probability.PMF.toReal_apply_le_one _ _).trans
              (le_add_of_nonneg_left ENNReal.toReal_nonneg)
          · exact ih (H q)

private def NoHit (a : U → K) (y : U → Out) (J : Finset (K × PW)) (z : K × PW → Out) : Prop :=
  ∀ q ∈ J, ∀ j : U, q.1 = a j → z q ≠ y j

private theorem cylinderAcc_hitPreimgProg_le [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW] [Fintype Out] [DecidableEq Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (y : U → Out)
    {p : ProbOracleComp (fun _ : K × PW => Out) (U × PW)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J, Disjoint J O.fixed → ∀ z, NoHit a y J z →
      cylinderAcc O.toPMF J z (hitPreimgProg a y p) ≤
        ((k : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  classical
  induction hp with
  | pure _ n =>
    intro J _ z _
    rw [show hitPreimgProg a y (pure _) = pure false from rfl, cylinderAcc_pure_false]
    positivity
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]
      rw [hitPreimgProg_inl, cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hz)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul])
    | inr q =>
      simp only [Sum.elim_inr]
      change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r =>
        if ∃ j : U, q.1 = a j ∧ r = y j then pure true else hitPreimgProg a y (cont r)) ≤ _
      have hmono : ((n : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) ≤
          (((n + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ)) * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
        gcongr
        exact_mod_cast Nat.le_succ n
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI,
          ite_eq_right fun ⟨j, hj, _⟩ => hfree j q hqI hj]
        exact (ih (O.vals q) J hJI z hz).trans hmono
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ,
            ite_eq_right fun ⟨j, hj, hy⟩ => hz q hqJ j hj hy]
          exact (ih (z q) J hJI z hz).trans hmono
        · refine cylinderAcc_query_inr_hit_le O hJI hqI hqJ
            (fun r => ∃ j : U, q.1 = a j ∧ r = y j)
            (fun r₁ r₂ ⟨j₁, hj₁, hr₁⟩ ⟨j₂, hj₂, hr₂⟩ => by
              rw [hr₁, hr₂, hinj (hj₁.symm.trans hj₂)])
            (fun r => hitPreimgProg a y (cont r)) fun r hr => ?_
          rw [← Finset.card_insert_of_notMem hqJ]
          refine ih r (insert q J) (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩)
            (Function.update z q r) fun u hu j huj => ?_
          rcases Finset.mem_insert.mp hu with rfl | huJ
          · simpa [Function.update_self] using fun h => hr ⟨j, huj, h⟩
          · simpa [Function.update_of_ne (ne_of_mem_of_not_mem huJ hqJ)] using hz u huJ j huj

private theorem badSalt_prob_le [Fintype U] [DecidableEq U] [Fintype K] [Nonempty K]
    {P : ℕ} (O : BitFixingOracle (K × PW) Out P) :
    Pr[PMF.uniformOfFintype (U → K),
        {a | (∃ j : U, ∃ q ∈ O.fixed, q.1 = a j) ∨ ¬ Function.Injective a}] ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  set S_fix : Set (U → K) := {a | ∃ j : U, ∃ q ∈ O.fixed, q.1 = a j}
  set S_col : Set (U → K) := {a | ¬ Function.Injective a}
  let targets : U → List K := fun _ => O.fixed.toList.map Prod.fst
  have hfix : (PMF.uniformOfFintype (U → K)).toOuterMeasure S_fix ≤
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
    have hsub : S_fix ⊆ {a : U → K | ∃ j : U, a j ∈ targets j} := fun a ⟨j, q, hq, hqa⟩ =>
      ⟨j, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, hqa⟩⟩
    refine (MeasureTheory.measure_mono hsub).trans
      ((Probability.PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le targets).trans ?_)
    simp only [targets, List.length_map, Finset.length_toList, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.div_le_div_right (by exact_mod_cast Nat.mul_le_mul_left _ O.card_le) _
  have htot : (PMF.uniformOfFintype (U → K)).toOuterMeasure (S_fix ∪ S_col) ≤
      ((Fintype.card U * P : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) +
        ((Fintype.card U).choose 2 : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) :=
    (MeasureTheory.measure_union_le S_fix S_col).trans
      (add_le_add hfix (Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le U K))
  have hne : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have h1 : Pr[PMF.uniformOfFintype (U → K), S_fix ∪ S_col] ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((Fintype.card U).choose 2 : ℝ) / (Fintype.card K : ℝ) := by
    ennreal_to_real using htot
  refine h1.trans_eq ?_
  rw [Nat.cast_choose_two (K := ℝ)]
  field_simp [hK.ne']

private theorem sum_plantVec_le [Fintype U] [DecidableEq U] [Fintype K] [Fintype PW]
    [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (K × PW) Out P)
    {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) (pw : U → PW)
    (k : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) Bool)
    (g : (U → Out) → (K × PW → Out) → ℝ)
    (hg : ∀ y H, Pr[(k fun j => (a j, y j)).run fun x => pure (plantVec a pw y H x)] ≤ g y H) :
    ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= k).run fun x => pure (H x)] ≤
      ∑ y : U → Out, ((PMF.uniformOfFintype (U → Out)) y).toReal *
        ∑ H : K × PW → Out, (O.toPMF H).toReal * g y H := by
  rw [sum_plantVec_eq O hinj hfree pw]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y H) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg).trans_eq ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_triple_swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (f : α → β → γ → ℝ) :
    ∑ x : α, wa x * ∑ y : β, wb y * ∑ z : γ, wc z * f x y z =
      ∑ y : β, wb y * ∑ z : γ, wc z * ∑ x : α, wa x * f x y z := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Good-salt multi-user exact password recovery bound (internal engine). -/
public theorem bfrom_multiUser_exact_good_salt [Fintype U] [DecidableEq U] [Fintype K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P T : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    {pMax : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) :
    ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= fun file => B file >>= fun res =>
          open Classical in pure (decide (res.2 = pw res.1))).run fun x => pure (H x)] ≤
      ((T + 1 : ℕ) : ℝ) * pMax := by
  classical
  refine (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
    (sum_plantVec_le O hinj hfree pw _ _ fun y H => by
      simpa using plant_le_evalHit a pw y H (fun res => decide (res.2 = pw res.1)) false
        (B fun j => (a j, y j)))
    ENNReal.toReal_nonneg).trans ?_
  rw [sum_triple_swap]
  refine Probability.PMF.sum_mul_le _ _ _ fun y =>
    Probability.PMF.sum_mul_le _ _ _ fun H => ?_
  refine (expect_evalHitExact_le D hpMax hinj H (fun pw res => decide (res.2 = pw res.1))
    (fun res => by
      rw [ProbComp.eval_sampleEach, Probability.PMF.sum_pi_mul_eval (fun _ : U => ProbComp.eval D)
        res.1 fun p => if decide (res.2 = p) then (1 : ℝ) else 0]
      simpa [eq_comm] using hpMax res.2)
    (hB fun j => (a j, y j))).trans_eq ?_
  push_cast
  ring

/-- Good-salt multi-user hash-preimage cracking bound (internal engine). -/
public theorem bfrom_multiUser_preimg_good_salt [Fintype U] [DecidableEq U] [Fintype K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out]
    {P T : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    {pMax : ℝ} (hpMax : ∀ x, ((ProbComp.eval D) x).toReal ≤ pMax)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW))
    (hB : ∀ file, (B file).IsQueryBounded T) {a : U → K} (hinj : Function.Injective a)
    (hfree : ∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) :
    ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
      ∑ H : K × PW → Out, (O.toPMF H).toReal *
        Pr[(buildPwdFile a pw >>= fun file => B file >>= fun res =>
          ProbOracleComp.query (a res.1, res.2) >>= fun y' =>
            open Classical in pure (decide (y' = (file res.1).2))).run fun x => pure (H x)] ≤
      ((T + 1 : ℕ) : ℝ) * pMax + ((T + 1 : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  classical
  let fH (pw : U → PW) (y : U → Out) (H : K × PW → Out) : ℝ :=
    Pr[evalHitExact a pw H false (appendCheckQuery a (B fun j => (a j, y j))) (fun _ => false)]
  let fP (y : U → Out) (H : K × PW → Out) : ℝ :=
    Pr[(hitPreimgProg a y (appendCheckQuery a (B fun j => (a j, y j)))).run fun x => pure (H x)]
  refine (Finset.sum_le_sum fun pw _ => mul_le_mul_of_nonneg_left
    (sum_plantVec_le O hinj hfree pw _ (fun y H => fH pw y H + fP y H) fun y H => by
      have hp := plant_le_evalHit a pw y H (fun _ => false) true (B fun j => (a j, y j))
      simp only [preimgCheck, ↓reduceIte] at hp
      convert hp using 8)
    ENNReal.toReal_nonneg).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_triple_swap _ _ _ fH]
  refine add_le_add ?_ ?_
  · refine Probability.PMF.sum_mul_le _ _ _ fun y =>
      Probability.PMF.sum_mul_le _ _ _ fun H => ?_
    simpa using expect_evalHitExact_le D hpMax hinj H (c := 0) (fun _ _ => false) (by simp)
      (isQueryBounded_appendCheckQuery a (hB fun j => (a j, y j)))
  · refine Probability.PMF.sum_mul_le _ _ _ fun pw =>
      Probability.PMF.sum_mul_le _ _ _ fun y => ?_
    simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Finset.card_empty, pow_zero, div_one, mul_one] using
      cylinderAcc_hitPreimgProg_le O hinj hfree y
        (isQueryBounded_appendCheckQuery a (hB fun j => (a j, y j)))
        ∅ (Finset.disjoint_empty_left _) O.vals (fun _ h => absurd h (Finset.notMem_empty _))

/-- Split multi-user `BF-ROM` probability into bad-salt and good-salt events (internal). -/
public theorem bfrom_multiUser_avg_split [Fintype U] [DecidableEq U] [Fintype K] [Nonempty K]
    [Fintype PW] [DecidableEq K] [DecidableEq PW] [Fintype Out] [Nonempty Out] {P : ℕ}
    (O : BitFixingOracle (K × PW) Out P) (D : ProbComp PW)
    (cont : (U → K) → (U → PW) → ProbOracleComp (fun _ : K × PW => Out) Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ a : U → K, Function.Injective a → (∀ j : U, ∀ q ∈ O.fixed, q.1 ≠ a j) →
      ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
        ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤ ε) :
    (Game.succProbability (evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ (U → K)) >>= fun a =>
        ProbOracleComp.sample (ProbComp.sampleEach fun _ : U => D) >>= cont a)) : ℝ) ≤
      ((Fintype.card U * P : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / (2 * (Fintype.card K : ℝ)) + ε := by
  let bad : Set (U → K) := {a | (∃ j : U, ∃ q ∈ O.fixed, q.1 = a j) ∨ ¬ Function.Injective a}
  have heq : (Game.succProbability (evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ (U → K)) >>= fun a =>
        ProbOracleComp.sample (ProbComp.sampleEach fun _ : U => D) >>= cont a)) : ℝ) =
      ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
    exact sum_triple_swap _ _ _ _
  rw [heq]
  have hle : ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤
      ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ((if a ∈ bad then (1 : ℝ) else 0) + ε) := by
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : a ∈ bad
    · rw [ite_eq_left ha]
      have h1 : ∑ pw : U → PW, ((ProbComp.eval (ProbComp.sampleEach fun _ : U => D)) pw).toReal *
          ∑ H : K × PW → Out, (O.toPMF H).toReal * Pr[(cont a pw).run fun x => pure (H x)] ≤ 1 :=
        Probability.PMF.sum_mul_le _ _ _ fun pw => Probability.PMF.sum_mul_le _ _ _ fun H =>
          Probability.PMF.toReal_apply_le_one _ _
      linarith
    · rw [ite_eq_right ha, zero_add]
      have hnot := not_or.mp ha
      exact hgood a (not_not.mp hnot.2) fun j q hq hqa => hnot.1 ⟨j, q, hq, hqa⟩
  refine hle.trans ?_
  have hsum : ∑ a : U → K, ((PMF.uniformOfFintype (U → K)) a).toReal *
        ((if a ∈ bad then (1 : ℝ) else 0) + ε) =
      Pr[PMF.uniformOfFintype (U → K), bad] + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      Probability.PMF.sum_toReal (PMF.uniformOfFintype (U → K)), one_mul]
    congr 1
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ bad <;> simp [h]
  rw [hsum]
  exact add_le_add (badSalt_prob_le O) le_rfl

end Helpers

end Cslib.Crypto.AIROM
