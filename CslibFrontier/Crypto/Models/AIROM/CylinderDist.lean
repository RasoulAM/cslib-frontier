/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared `cylinderAcc` Distance and Query-Step Helpers for Uniform Random Oracles

This module factors polymorphic `cylinderAcc` and `ProbComp Bool` lemmas shared across salted
`BF-ROM` / `AI-ROM` blind Encrypt-then-MAC and uniform-oracle reductions (such as
`SaltedAE`, `SaltedGCM`, and `SaltedSigncryption`):

* `Cslib.Crypto.AIROM.eval_true_eq_one_of_prob_eq_one`: extract `ProbComp.eval p true = 1` from
  `Pr[p] = 1`.
* `Cslib.Crypto.AIROM.abs_cylinderAcc_used_le`: distance bound when a sampled coordinate already
  lies in `J`.
* `Cslib.Crypto.AIROM.abs_cylinderAcc_query_unif_le`,
  `Cslib.Crypto.AIROM.abs_cylinderAcc_query_unif_eq`: lift a cylinder-vs-uniform-`ProbComp`
  distance bound across a fresh oracle query `x ∉ J` and equivalence `eqv : R ≃ R`.
* `Cslib.Crypto.AIROM.abs_cylinderAcc_pure_bool`: exact zero distance for `pure b`.
* `Cslib.Crypto.AIROM.cylinderAcc_tagVerify_le`: cylinder bound for verifying a single `(k, t)` tag
  against a ciphertext log.
* `Cslib.Crypto.AIROM.cylinderAcc_query_le_of_step`: split `cylinderAcc` across an oracle query
  `p ∈ J` vs `p ∉ J`.
* `Cslib.Crypto.AIROM.abs_cylinderAcc_unifSample_collision_le`: split a uniform sample `e ← $ᵗ E`
  between colliding `e ∈ used` and fresh `e ∉ used`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Extract `ProbComp.eval p true = 1` from `Pr[p] = 1`. -/
-- game-spelling: exempt[raw-eval-true] (bridges Pr[p] = 1 to ENNReal for PMF.bind_apply_of_forall)
public theorem eval_true_eq_one_of_prob_eq_one {p : ProbComp Bool} (h : Pr[p] = 1) :
    ProbComp.eval p true = 1 :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (by rw [h, ENNReal.ofReal_one])

/-- Distance bound between `cylinderAcc (uniformOracle D R) J z p` and `(1 / |R| ^ |J|) * Pr[q0]`,
used when a sampled element already lies in the tracked `used` set. -/
public theorem abs_cylinderAcc_used_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    (J : Finset D) (z : D → R) (p : ProbOracleComp (fun _ : D => R) Bool) (q0 : ProbComp Bool) :
    |cylinderAcc (uniformOracle D R) J z p -
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[q0]| ≤ 1 / (Fintype.card R : ℝ) ^ J.card := by
  have h1 : cylinderAcc (uniformOracle D R) J z p ≤ 1 / (Fintype.card R : ℝ) ^ J.card :=
    (cylinderAcc_le_cylinder (uniformOracle D R) J z p).trans_eq (uniformOracle_cylinder_toReal J z)
  have h2 : (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (Fintype.card R : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity)
      (Probability.PMF.toReal_apply_le_one (ProbComp.eval q0) true)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [show 0 ≤ (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[q0] by positivity],
     by linarith [cylinderAcc_nonneg (uniformOracle D R) J z p]⟩

/-- Lift a cylinder-vs-uniform-`ProbComp` distance bound across one fresh oracle query `x ∉ J`
and an equivalence `eqv : R ≃ R`. -/
public theorem abs_cylinderAcc_query_unif_le {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    (eqv : R ≃ R) (J : Finset D) (z : D → R) {x : D} (hx : x ∉ J)
    (p : R → ProbOracleComp (fun _ : D => R) Bool)
    (q0 : R → ProbComp Bool) {B0 : ℝ}
    (h : ∀ u, |cylinderAcc (uniformOracle D R) (insert x J)
        (Function.update z x u) (p u) -
        (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) * Pr[q0 (eqv u)]| ≤
        B0 / (Fintype.card R : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (uniformOracle D R) J z (ProbOracleComp.query x >>= p) -
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[($ᵗ R) >>= q0]| ≤
      B0 / (Fintype.card R : ℝ) ^ J.card := by
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    ← Equiv.sum_comp eqv (fun c => Pr[q0 c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (Fintype.card R : ℝ) ^ J.card) * (Pr[q0 (eqv u)] / (Fintype.card R : ℝ)) =
      ∑ u, (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) * Pr[q0 (eqv u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ]
        ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, pow_succ]
  field_simp [hRpos.ne']

/-- Exact (`= 0`) version of `abs_cylinderAcc_query_unif_le`. -/
public theorem abs_cylinderAcc_query_unif_eq {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    (eqv : R ≃ R) (J : Finset D) (z : D → R) {x : D} (hx : x ∉ J)
    (p : R → ProbOracleComp (fun _ : D => R) Bool)
    (q0 : R → ProbComp Bool)
    (h : ∀ u, |cylinderAcc (uniformOracle D R) (insert x J)
        (Function.update z x u) (p u) -
        (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) * Pr[q0 (eqv u)]| = 0) :
    |cylinderAcc (uniformOracle D R) J z (ProbOracleComp.query x >>= p) -
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[($ᵗ R) >>= q0]| = 0 :=
  le_antisymm ((abs_cylinderAcc_query_unif_le eqv J z hx p q0 (B0 := 0) fun u => by
    simpa only [zero_div] using (h u).le).trans_eq (zero_div _)) (abs_nonneg _)

/-- Cylinder acceptance of `pure b` matches `(1 / |R| ^ |J|) * Pr[pure b]` exactly. -/
public theorem abs_cylinderAcc_pure_bool {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    (J : Finset D) (z : D → R) (b : Bool) :
    |cylinderAcc (uniformOracle D R) J z (pure b) -
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[pure b]| = 0 := by
  cases b with
  | false => simp [cylinderAcc_pure_false, ProbComp.eval_pure]
  | true =>
    rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
    simp [ProbComp.eval_pure]

/-- Cylinder acceptance bound for verifying a single `(k, t)` tag against a ciphertext `log`,
assuming `J` tracks keys already committed in `log` via `mkCt`. -/
public theorem cylinderAcc_tagVerify_le {K Ct R : Type}
    [Fintype K] [DecidableEq K] [DecidableEq Ct] [Fintype R] [Nonempty R] [DecidableEq R]
    (mkCt : K → R → Ct) (log : List Ct) (J : Finset K) (z : K → R) (k : K) (t : R)
    (hinv : ∀ p ∈ J, mkCt p (z p) ∈ log) :
    cylinderAcc (uniformOracle K R) J z
      (ProbOracleComp.query k >>= fun t' => pure (decide (mkCt k t ∉ log ∧ t' = t))) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr k) >>= _) ≤ _
  by_cases hk : k ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hk]
    have hf : ¬ (mkCt k t ∉ log ∧ z k = t) := fun ⟨hn, he⟩ =>
      hn (by simpa only [he] using hinv k hk)
    rw [decide_eq_false hf, cylinderAcc_pure_false]
    positivity
  · rw [cylinderAcc_split_coord _ z hk, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · by_cases hnot : mkCt k t ∉ log
      · simp only [hnot, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hk, pow_succ]
        exact le_of_eq (by field_simp [hRpos.ne'])
      · rw [decide_eq_false fun h => hnot h.1, cylinderAcc_pure_false]
        positivity
    · intro _ _ hne
      simp [hne, cylinderAcc_pure_false]

/-- Bound `cylinderAcc` across an oracle query `p` by splitting on `p ∈ J` vs `p ∉ J`. -/
public theorem cylinderAcc_query_le_of_step {K R : Type}
    [Fintype K] [DecidableEq K] [Fintype R] [Nonempty R] [DecidableEq R]
    (J : Finset K) (z : K → R) (p : K) (cont : R → ProbOracleComp (fun _ : K => R) Bool)
    {C : ℝ}
    (hmem : p ∈ J → cylinderAcc (uniformOracle K R) J z (cont (z p)) ≤
      C * (1 / (Fintype.card R : ℝ) ^ J.card))
    (hfst : p ∉ J → ∀ t : R,
      cylinderAcc (uniformOracle K R) (insert p J) (Function.update z p t) (cont t) ≤
        C * (1 / (Fintype.card R : ℝ) ^ (J.card + 1))) :
    cylinderAcc (uniformOracle K R) J z (ProbOracleComp.query p >>= cont) ≤
      C * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= cont) ≤ _
  by_cases hp : p ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hp]
    exact hmem hp
  · rw [cylinderAcc_split_coord _ z hp]
    refine (Finset.sum_le_sum fun t _ => hfst hp t).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
    field_simp [hRpos.ne']

/-- Bound the `cylinderAcc`-vs-`ProbComp` distance across a uniform draw `e ← $ᵗ E` by splitting
between colliding `e ∈ used` and fresh `e ∉ used`. -/
public theorem abs_cylinderAcc_unifSample_collision_le {D E R : Type}
    [Fintype D] [DecidableEq D] [Fintype E] [Nonempty E]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (J : Finset D) (z : D → R) (used : Finset E) (r' : ℕ)
    (p : E → ProbOracleComp (fun _ : D => R) Bool) (q0 : E → ProbComp Bool)
    (hfst : ∀ e ∉ used,
      |cylinderAcc (uniformOracle D R) J z (p e) -
        (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[q0 e]| ≤
        ((((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card E : ℝ)) /
          (Fintype.card R : ℝ) ^ J.card) :
    |cylinderAcc (uniformOracle D R) J z (ProbOracleComp.sample ($ᵗ E) >>= p) -
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[($ᵗ E) >>= q0]| ≤
      ((used.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
        ((Fintype.card E : ℝ) * (Fintype.card R : ℝ) ^ J.card) := by
  classical
  have hEpos : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  have hRpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card E : ℝ)
  rw [cylinderAcc_sample_unif_eq, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul (∑ _, _),
    mul_left_comm (1 / (Fintype.card R : ℝ) ^ J.card),
    Finset.mul_sum (s := Finset.univ) (a := 1 / (Fintype.card R : ℝ) ^ J.card), ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  have hite : ∑ e : E, ((if e ∈ used then (1 : ℝ) else B0) / (Fintype.card R : ℝ) ^ J.card) ≤
      (used.card : ℝ) / (Fintype.card R : ℝ) ^ J.card +
        (Fintype.card E : ℝ) * (B0 / (Fintype.card R : ℝ) ^ J.card) := by
    rw [← Finset.sum_div, Fintype.sum_ite_mem_const, mul_one, add_div, mul_div_assoc]
    gcongr
    exact sub_le_self _ (Nat.cast_nonneg (α := ℝ) used.card)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun e _ => ?_).trans hite) (by positivity)).trans_eq ?_
  · by_cases he : e ∈ used
    · rw [ite_eq_left he]
      exact abs_cylinderAcc_used_le J z (p e) (q0 e)
    · rw [ite_eq_right he]
      exact hfst e he
  · have hchoose : used.card + ((used.card + 1) * r' + r'.choose 2) =
        used.card * (r' + 1) + (r' + 1).choose 2 := by
      nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
    dsimp only [B0]
    rw [← hchoose]
    push_cast
    field_simp [hEpos.ne', (pow_ne_zero J.card hRpos.ne')]

end Cslib.Crypto.AIROM
