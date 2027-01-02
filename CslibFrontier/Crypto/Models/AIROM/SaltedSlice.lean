/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Salted-Slice Engine, Cylinder Helpers, and Unsalted-Table Lemmas for `AI-ROM`

This module provides generic infrastructure shared across salted `AI-ROM` / `BF-ROM` security proofs
over `(Salt x K x X -> R)` random oracles:

* `cylinderAcc` and `uniformOracle` helpers (`cylinderAcc_sample_le`,
  `cylinderAcc_bind_le_of_zero`, `abs_cylinderAcc_sample_sub_le`,
  `abs_cylinderAcc_sample_sub_tsum_le`, `cylinderAcc_or_le`,
  `uniformOracle_cylinder_toReal`, `sum_uniformOracle_sumElim`,
  `blindMacLoop`, `cylinderAcc_verify_le`, `cylinderAcc_blindMacLoop_le`).
* Presampling balance and asymptotic step helpers (`exp_log_two_le_two`,
  `airom_sqrt_of_exp_le`, `airom_sqrt_of_two_mul_le`, `airom_asymp_step`).
* Single-salt slice planting and uniform-table cylinder sums (`plantSlice`,
  `extend_eq_plantSlice`, `cylSum`, `cylSum_empty`, `cylSum_nonneg`, `cylSum_congr`,
  `cylSum_congr_le`, `cylSum_le`, `cylSum_const_mul`, `cylSum_fin_sum`, `cylSum_split`,
  `cylSum_split_le`, `cylSum_update_avg`, `cylSum_insert_const`).
* `(a, k)`-slice planting and key-hit flagging (`plantOracle`, `toPMF_bind_plantOracle`,
  `flagKeyOracle`, `evalFlag`, `prob_evalFlag_inl`, `evalFlag_true`, `prob_evalFlag_inr`,
  `abs_plant_step_le`, `sum_evalFlag_le`, `sum_toReal_plantOracle_eq`,
  `bfrom_weighted_resample_le`, `bfrom_slice_avg_diff_le`, `bfrom_slice_avg_le`,
  `sum_toReal_extend_eq`, `bfrom_salted_adv_eq_avg`).
* Unsalted-table hitting, embedding, expected-image-size, and 3-way majority-bit helpers
  (`tableEmb`, `prob_uniformOracle_apply_eq`, `prob_uniformOracle_exists_eq`,
  `expected_image_card_uniformOracle`, `image_card_le_sum_extend`,
  `prob_uniformOracle_majBit_agree`, `one_sub_inv_pow_le_two_fifths`,
  `negligible_bitString_two_pow`, `bind_comm_triple`, `pmf_uniform_first_bit_beq`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `cylinderAcc` and `uniformOracle` Helpers -/

private theorem sample_query_bind {D R α : Type} (m : ℕ)
    (contP : unifSpec m → ProbComp α) (cont : α → ProbOracleComp (fun _ : D => R) Bool) :
    ProbOracleComp.sample (OracleComp.query m >>= contP) >>= cont =
      OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= cont := by
  rw [show ProbOracleComp.sample (OracleComp.query m >>= contP) =
      OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) from
        OracleComp.substitute_bind _ _ _]
  exact bind_assoc (m := ProbOracleComp (fun _ : D => R)) _ _ _

/-- Upper bound on `cylinderAcc` after a private `ProbComp` sample. -/
public theorem cylinderAcc_sample_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (cont : α → ProbOracleComp (fun _ : D => R) Bool) {C : ℝ}
    (h : ∀ v, cylinderAcc μ J z (cont v) ≤ C) :
    cylinderAcc μ J z (ProbOracleComp.sample p >>= cont) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m contP ih =>
    rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) contP) >>= cont =
        OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= cont from
          sample_query_bind m contP cont,
      cylinderAcc_query_inl]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih a)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- Upper bound on `cylinderAcc` after any zero-query prefix (strictly generalizing
`cylinderAcc_sample_le`). -/
public theorem cylinderAcc_bind_le_of_zero {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D)
    (z : D → R) {p : ProbOracleComp (fun _ : D => R) α} (hp : p.IsQueryBounded 0)
    (k : α → ProbOracleComp (fun _ : D => R) Bool) {C : ℝ}
    (hk : ∀ v, cylinderAcc μ J z (k v) ≤ C) : cylinderAcc μ J z (p >>= k) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using hk v
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    cases q with
    | inl m =>
      change cylinderAcc μ J z ((OracleComp.query (Sum.inl m) >>= cont) >>= k) ≤ C
      rw [bind_assoc, cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        ih a (by simpa using hcont a)) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q => simp at hq

/-- Difference bound comparing `cylinderAcc` against a scaled `ProbComp` after a private sample. -/
public theorem abs_cylinderAcc_sample_sub_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (f : α → ProbOracleComp (fun _ : D => R) Bool) (g : α → ProbComp Bool)
    {c C : ℝ} (h : ∀ v, |cylinderAcc μ J z (f v) - c * Pr[g v]| ≤ C) :
    |cylinderAcc μ J z (ProbOracleComp.sample p >>= f) - c * Pr[p >>= g]| ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m contP ih =>
    have hunif (next : Fin (m + 1) → ProbComp Bool) :
        Pr[OracleComp.query m >>= next] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), Pr[next a] := by
      change Pr[ProbComp.unifFin m >>= next] = _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
    rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) contP) >>= f =
        OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= f from
          sample_query_bind m contP f,
      show PFunctor.FreeM.bind (OracleComp.query m) contP >>= g =
        OracleComp.query m >>= fun a => contP a >>= g from bind_assoc (m := ProbComp) _ _ _,
      cylinderAcc_query_inl, hunif, mul_left_comm c,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => ih a)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- Difference bound comparing `cylinderAcc` against a scaled `ProbComp` with a pointwise error
function `e` after a private `ProbComp` sample. -/
public theorem abs_cylinderAcc_sample_sub_tsum_le {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (f : α → ProbOracleComp (fun _ : D => R) Bool) (g : α → ProbComp Bool)
    (e : α → ℝ) (he : ∀ v, 0 ≤ e v ∧ e v ≤ 1) {c : ℝ}
    (hpt : ∀ v, |cylinderAcc μ J z (f v) - c * Pr[g v]| ≤ c * e v) :
    |cylinderAcc μ J z (ProbOracleComp.sample p >>= f) - c * Pr[p >>= g]| ≤
      c * ∑' v, (ProbComp.eval p v).toReal * e v := by
  induction p using OracleComp.induction with
  | pure v =>
    have hts : ∑' v', (ProbComp.eval (pure v) v').toReal * e v' = e v := by
      rw [tsum_eq_single v]
      · simp [ProbComp.eval_pure]
      · intro v' hne
        simp [ProbComp.eval_pure, PMF.pure_apply, hne]
    exact (hpt v).trans_eq (by rw [hts])
  | query_bind d cont ih =>
    have hunif (next : Fin (d + 1) → ProbComp Bool) :
        Pr[OracleComp.query d >>= next] =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (d + 1), Pr[next a] := by
      change Pr[ProbComp.unifFin d >>= next] = _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
    rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) cont) >>= f =
        OracleComp.query (Sum.inl d) >>= fun a => ProbOracleComp.sample (cont a) >>= f from
          sample_query_bind d cont f,
      show PFunctor.FreeM.bind (OracleComp.query d) cont >>= g =
        OracleComp.query d >>= fun a => cont a >>= g from bind_assoc (m := ProbComp) _ _ _,
      cylinderAcc_query_inl, hunif, ProbComp.tsum_bind_unifFin_mul cont e he,
      mul_left_comm c, mul_left_comm c, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => ih a

/-- Union bound on `cylinderAcc` for the disjunction of two Boolean oracle computations. -/
public theorem cylinderAcc_or_le {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p₁ p₂ : ProbOracleComp (fun _ : D => R) Bool) :
    cylinderAcc μ J z (p₁ >>= fun b₁ => p₂ >>= fun b₂ => pure (b₁ || b₂)) ≤
      cylinderAcc μ J z p₁ + cylinderAcc μ J z p₂ := by
  unfold cylinderAcc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · rw [ite_eq_left hJ, ite_eq_left hJ, ite_eq_left hJ, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [run_bind, run_pure, ProbComp.probability_bind, ProbComp.eval_pure, PMF.pure_apply]
    have h1 := Probability.PMF.sum_toReal (ProbComp.eval (p₁.run fun x => pure (H x)))
    have h2 := Probability.PMF.sum_toReal (ProbComp.eval (p₂.run fun x => pure (H x)))
    simp only [Fintype.sum_bool] at h1 h2 ⊢
    simp only [Bool.true_or, Bool.false_or, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero]
    nlinarith [ENNReal.toReal_nonneg (a := ProbComp.eval (p₁.run fun x => pure (H x)) true),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₁.run fun x => pure (H x)) false),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₂.run fun x => pure (H x)) true),
      ENNReal.toReal_nonneg (a := ProbComp.eval (p₂.run fun x => pure (H x)) false)]
  · rw [ite_eq_right hJ, ite_eq_right hJ, ite_eq_right hJ, add_zero]

/-- Exact probability of a cylinder event under the uniform random oracle. -/
public theorem uniformOracle_cylinder_toReal {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (J : Finset D) (w : D → R) :
    Pr[uniformOracle D R, {f | ∀ x ∈ J, f x = w x}] = 1 / (Fintype.card R : ℝ) ^ J.card := by
  classical
  have hevent : {f : D → R | ∀ x ∈ J, f x = w x} =
      (fun f : D → R => J.restrict f) ⁻¹' {J.restrict w} := by
    ext f
    exact ⟨fun h => funext fun x => h x.val x.property, fun h x hx => congrFun h ⟨x, hx⟩⟩
  rw [uniformOracle, hevent, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_restrict, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply]
  simp

/-- Split a uniform random oracle over a sum domain `A + B` into independent uniform functions
on `A` and `B` via `Sum.elim`. -/
public theorem sum_uniformOracle_sumElim {A B R : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype R] [Nonempty R] (φ : (A ⊕ B → R) → ℝ) :
    ∑ f : A ⊕ B → R, (uniformOracle (A ⊕ B) R f).toReal * φ f =
      ∑ fA : A → R, (uniformOracle A R fA).toReal *
        ∑ fB : B → R, (uniformOracle B R fB).toReal * φ (Sum.elim fA fB) := by
  let e : (A → R) × (B → R) ≃ (A ⊕ B → R) := (Equiv.sumArrowEquivProdArrow A B R).symm
  have hmap : (PMF.uniformOfFintype ((A → R) × (B → R))).map e = uniformOracle (A ⊕ B) R := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv e
  rw [← hmap, Probability.PMF.sum_map_mul, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun fA _ => Finset.sum_congr rfl fun fB _ => ?_
  have hw : (PMF.uniformOfFintype ((A → R) × (B → R)) (fA, fB)).toReal =
      (uniformOracle A R fA).toReal * (uniformOracle B R fB).toReal := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod,
      Nat.cast_mul, mul_inv]
  rw [hw, mul_assoc]
  rfl

/-- Adaptive `r`-signing-query blind MAC game running against a uniform random oracle `M -> R`,
with each round's adversary interaction abstracted into `step`. -/
@[expose] public noncomputable def blindMacLoop {M R State : Type} [DecidableEq M] [DecidableEq R]
    (step : Option (State × R) → ProbComp ((M × State) ⊕ (M × R))) :
    ℕ → List M → Option (State × R) → ProbOracleComp (fun _ : M => R) Bool
  | r, log, st => do
    match ← ProbOracleComp.sample (step st) with
    | Sum.inr (m, t) =>
      let t' ← ProbOracleComp.query m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        blindMacLoop step r' (m :: log) (some (st', t))

/-- Cylinder acceptance bound for a single fresh-message MAC forgery verification. -/
public theorem cylinderAcc_verify_le {M R : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (log : List M) (z : M → R) (m : M) (t : R) :
    cylinderAcc (uniformOracle M R) log.toFinset z
      (ProbOracleComp.query m >>= fun t' => pure (decide (m ∉ log ∧ t' = t))) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  by_cases hm : m ∈ log.toFinset
  · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_query_inr_mem _ z hm]
    simp only [List.mem_toFinset.mp hm, not_true_eq_false, false_and, decide_false,
      cylinderAcc_pure_false]
    positivity
  · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_split_coord _ z hm, Finset.sum_eq_single t]
    · simp only [show m ∉ log from fun h => hm (List.mem_toFinset.mpr h), not_false_eq_true,
        true_and, decide_true, cylinderAcc_pure_true, uniformOracle_cylinder_toReal,
        Finset.card_insert_of_notMem hm, pow_succ]
      exact (show (1 : ℝ) / ((Fintype.card R : ℝ) ^ log.toFinset.card * (Fintype.card R : ℝ)) =
        1 / (Fintype.card R : ℝ) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) by
          field_simp [hR_pos.ne']).le
    · intro y _ hne
      simp [hne, cylinderAcc_pure_false]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Cylinder acceptance bound for `blindMacLoop` against a uniform random oracle `M -> R`. -/
public theorem cylinderAcc_blindMacLoop_le {M R State : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (step : Option (State × R) → ProbComp ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)) (z : M → R),
      cylinderAcc (uniformOracle M R) log.toFinset z (blindMacLoop step r log st) ≤
        (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card)
  | 0, log, st, z => by
    unfold blindMacLoop
    refine cylinderAcc_sample_le _ _ _ _ _ ?_
    rintro (p | p)
    · rw [cylinderAcc_pure_false]
      positivity
    · exact cylinderAcc_verify_le log z p.1 p.2
  | r' + 1, log, st, z => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    unfold blindMacLoop
    refine cylinderAcc_sample_le _ _ _ _ _ ?_
    rintro (⟨m, st'⟩ | ⟨m, t⟩)
    · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
      by_cases hm : m ∈ log.toFinset
      · have hfin : (m :: log).toFinset = log.toFinset := by
          rw [List.toFinset_cons, Finset.insert_eq_of_mem hm]
        rw [cylinderAcc_query_inr_mem _ z hm]
        simpa only [hfin] using
          cylinderAcc_blindMacLoop_le step r' (m :: log) (some (st', z m)) z
      · rw [cylinderAcc_split_coord _ z hm]
        calc ∑ y : R, cylinderAcc (uniformOracle M R) (insert m log.toFinset)
                (Function.update z m y) (blindMacLoop step r' (m :: log) (some (st', y)))
            ≤ ∑ _y : R, (1 / (Fintype.card R : ℝ)) *
                (1 / (Fintype.card R : ℝ) ^ (log.toFinset.card + 1)) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hstep := cylinderAcc_blindMacLoop_le step r' (m :: log) (some (st', y))
                (Function.update z m y)
              rwa [List.toFinset_cons, Finset.card_insert_of_notMem hm] at hstep
          _ = (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
              field_simp [hR_pos.ne']
    · exact cylinderAcc_verify_le log z m t

private theorem presample_budget_bounds {SK num : ℝ} (hSK : 0 < SK) (hnum : 0 ≤ num) :
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
    1 ≤ P ∧ Real.sqrt (num * SK) ≤ (P : ℝ) ∧ (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
  intro P
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum, Real.sqrt_mul hnum]
    field_simp [(Real.sqrt_pos.mpr hSK).ne', hSK.ne']
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK.le, mul_one]
  exact ⟨le_max_left _ _, hP_ge, hterm1⟩

/-- Optimize the presampling budget `P` in an exponential `AI-ROM` distinguishing bound into a
balanced square-root bound. -/
public theorem airom_sqrt_of_exp_le {adv SK num rest slack : ℝ}
    (hSK : 0 < SK) (hnum : 0 ≤ num)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / SK + rest +
        2 * (1 - Real.exp (-(Real.log 2 * num / (P : ℝ)))) + (2 : ℝ) ^ (-slack)) :
    adv ≤ (1 + 2 * Real.log 2) * Real.sqrt (num / SK) + 1 / SK + rest +
      (2 : ℝ) ^ (-slack) := by
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  obtain ⟨hP1, hP_ge, hterm1⟩ := presample_budget_bounds hSK hnum
  have h1 := hbd P hP1
  have hlin : 1 - Real.exp (-(Real.log 2 * num / (P : ℝ))) ≤ Real.log 2 * num / (P : ℝ) := by
    linarith [Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))]
  have hterm2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum (Ne.symm hnum0)
      have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
        (div_le_div_of_nonneg_left hnum (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK))
          hP_ge).trans_eq <| by
          rw [Real.sqrt_mul hnum, Real.sqrt_div hnum]
          field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hSK).ne']
          rw [Real.sq_sqrt hnum_pos.le]
      calc 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
        _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

/-- In the regime `(S + slack) * T_exp ≤ P` with `0 < slack` and `0 < T_exp`, `1 ≤ P` and
`exp (log 2 * (S + slack) * T_exp / P) ≤ 2`. -/
public theorem exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < (T_exp : ℝ) := by exact_mod_cast hT
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-- Optimize the presampling budget `P` in a multiplicative-regime `AI-ROM` search bound into a
balanced square-root bound. -/
public theorem airom_sqrt_of_two_mul_le {adv SK num rest slack : ℝ}
    (hSK : 0 < SK) (hnum : 0 ≤ num) (hadv : adv ≤ 1) (hrest : 0 ≤ rest)
    (hbd : ∀ P : ℕ, 1 ≤ P → num ≤ (P : ℝ) →
      adv ≤ 2 * ((P : ℝ) / SK + rest) + (2 : ℝ) ^ (-slack)) :
    adv ≤ 2 * (Real.sqrt (num / SK) + 1 / SK + rest) + (2 : ℝ) ^ (-slack) := by
  by_cases hbig : SK ≤ num
  · have h1 : (1 : ℝ) ≤ Real.sqrt (num / SK) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      exact (one_le_div hSK).mpr hbig
    have hnn : 0 ≤ 1 / SK + rest := by positivity
    linarith [Real.rpow_nonneg zero_le_two (-slack)]
  · push Not at hbig
    set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
    obtain ⟨hP1, hP_ge, hterm1⟩ := presample_budget_bounds hSK hnum
    have hnum_le_P : num ≤ (P : ℝ) :=
      (by
        rw [Real.le_sqrt hnum (by positivity)]
        nlinarith : num ≤ Real.sqrt (num * SK)).trans hP_ge
    linarith [hbd P hP1 hnum_le_P]

/-- One-step asymptotic reduction from an exponential `AI-ROM` distinguishing bound to a
`Negligible`-ready square-root bound with an optional additive term `extra <= extraNum / 2 ^ n`.
-/
public theorem airom_asymp_step {S q T Scard Kcard n : ℕ} {c adv extra extraNum : ℝ}
    (hc : 0 ≤ c) (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard)
    (hextra : extra ≤ extraNum / (2 : ℝ) ^ n)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + extra +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
            (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) +
      (1 + c * ((q + 1) * T : ℕ) + extraNum) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_pos : 0 < Kcard := Nat.lt_of_lt_of_le (by positivity) hK
  have hsqrt := airom_sqrt_of_exp_le
    (adv := adv)
    (SK := (Scard : ℝ) * (Kcard : ℝ))
    (num := ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ))
    (rest := c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + extra)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by positivity) fun P hP => by
      have hp := hbd P hP
      have harg : Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
          (P : ℝ) = Real.log 2 * (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ)) /
          (P : ℝ) := by ring
      rw [harg] at hp
      linarith
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left Kcard hS_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have ht_sqrt : (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (((q + 1) * T + q : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) ≤
      3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have h1_le : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have hK_le : c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤
      c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      extraNum / (2 : ℝ) ^ n = (1 + c * ((q + 1) * T : ℕ) + extraNum) / (2 : ℝ) ^ n by ring]

/-! ### Single-Salt Slice Planting and Cylinder Sums on Uniform Function Tables -/

section CylSum

/-- Replace the salt-`a` slice of `H0 : Salt × X → R` with `h : X → R`. -/
@[expose] public def plantSlice {Salt X R : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × X → R) (h : X → R) : Salt × X → R :=
  fun p => if p.1 = a then h p.2 else H0 p

/-- Rewriting `Function.extend (fun x => (a, x)) h H0` as `plantSlice a H0 h`. -/
public theorem extend_eq_plantSlice {Salt X R : Type} [DecidableEq Salt]
    (a : Salt) (H0 : Salt × X → R) (h : X → R) :
    Function.extend (fun x : X => (a, x)) h H0 = plantSlice a H0 h := by
  funext ⟨a', x'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective (fun x : X => (a', x)) := fun _ _ hx => by simpa using hx
    simp [plantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ x : X, (a, x) = (a', x') := by
      rintro ⟨_, hx⟩
      cases hx
      exact ha rfl
    simp [plantSlice, ha, Function.extend_apply' _ _ _ hnot]

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] [DecidableEq β]

/-- Weighted sum of `g : (α → β) → ℝ` over the uniform-oracle cylinder agreeing with `z` on `J`.
-/
@[expose] public noncomputable def cylSum (J : Finset α) (z : α → β) (g : (α → β) → ℝ) : ℝ :=
  ∑ h : α → β, if ∀ s ∈ J, h s = z s then (uniformOracle α β h).toReal * g h else 0

/-- Unfold `cylSum` on the empty cylinder `∅`. -/
public theorem cylSum_empty (z : α → β) (g : (α → β) → ℝ) :
    cylSum ∅ z g = ∑ h : α → β, (uniformOracle α β h).toReal * g h := by
  simp [cylSum]

/-- Nonnegativity of `cylSum` when `g` is pointwise nonnegative. -/
public theorem cylSum_nonneg (J : Finset α) (z : α → β) {g : (α → β) → ℝ}
    (hg : ∀ h, 0 ≤ g h) : 0 ≤ cylSum J z g :=
  Finset.sum_nonneg fun h _ => by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (hg h)
    · exact le_rfl

/-- Congruence of `cylSum` on functions agreeing on the cylinder `(J, z)`. -/
public theorem cylSum_congr (J : Finset α) (z : α → β) {g₁ g₂ : (α → β) → ℝ}
    (h : ∀ f, (∀ s ∈ J, f s = z s) → g₁ f = g₂ f) :
    cylSum J z g₁ = cylSum J z g₂ :=
  Finset.sum_congr rfl fun f _ => by
    by_cases hf : ∀ s ∈ J, f s = z s
    · rw [ite_eq_left hf, ite_eq_left hf, h f hf]
    · rw [ite_eq_right hf, ite_eq_right hf]

/-- Congruence-monotonicity of `cylSum` on functions agreeing on the cylinder `(J, z)`. -/
public theorem cylSum_congr_le (J : Finset α) (z : α → β) {g₁ g₁' g₂ g₂' : (α → β) → ℝ}
    (h₁ : ∀ h, (∀ s ∈ J, h s = z s) → g₁ h = g₁' h)
    (h₂ : ∀ h, (∀ s ∈ J, h s = z s) → g₂ h = g₂' h)
    (hle : cylSum J z g₁' ≤ cylSum J z g₂') :
    cylSum J z g₁ ≤ cylSum J z g₂ := by
  rwa [cylSum_congr J z h₁, cylSum_congr J z h₂]

/-- Pointwise monotonicity of `cylSum` on the cylinder `(J, z)`. -/
public theorem cylSum_le (J : Finset α) (z : α → β) {g₁ g₂ : (α → β) → ℝ}
    (h : ∀ f, (∀ s ∈ J, f s = z s) → g₁ f ≤ g₂ f) :
    cylSum J z g₁ ≤ cylSum J z g₂ :=
  Finset.sum_le_sum fun f _ => by
    by_cases hf : ∀ s ∈ J, f s = z s
    · rw [ite_eq_left hf, ite_eq_left hf]
      exact mul_le_mul_of_nonneg_left (h f hf) ENNReal.toReal_nonneg
    · rw [ite_eq_right hf, ite_eq_right hf]

/-- Pull a constant scalar factor out of `cylSum`. -/
public theorem cylSum_const_mul (J : Finset α) (z : α → β) (c : ℝ) (g : (α → β) → ℝ) :
    cylSum J z (fun h => c * g h) = c * cylSum J z g := by
  unfold cylSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- Commute a finite sum with `cylSum`. -/
public theorem cylSum_fin_sum {ι : Type*} [Fintype ι] (J : Finset α) (z : α → β)
    (g : ι → (α → β) → ℝ) :
    cylSum J z (fun h => ∑ i : ι, g i h) = ∑ i : ι, cylSum J z (g i) := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : ∀ s ∈ J, h s = z s
  · rw [ite_eq_left hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (ite_eq_left hh).symm
  · rw [ite_eq_right hh]
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right hh).symm

/-- Partition a cylinder `(J, z)` along an unfixed coordinate `s` not in `J`. -/
public theorem cylSum_split (J : Finset α) (z : α → β) {s : α} (hs : s ∉ J) (g : (α → β) → ℝ) :
    cylSum J z g = ∑ c : β, cylSum (insert s J) (Function.update z s c) g := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : ∀ u ∈ J, h u = z u
  · rw [ite_eq_left hh, Finset.sum_eq_single (h s)]
    · have hins : ∀ u ∈ insert s J, h u = Function.update z s (h s) u := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · simp
        · simp [show u ≠ s from fun e => hs (e ▸ huJ), hh u huJ]
      rw [ite_eq_left hins]
    · intro c _ hne
      have hnot : ¬ ∀ u ∈ insert s J, h u = Function.update z s c u := fun hf =>
        hne (by simpa using (hf s (Finset.mem_insert_self s J)).symm)
      rw [ite_eq_right hnot]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hh]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ ∀ u ∈ insert s J, h u = Function.update z s c u := fun hf =>
      hh fun u huJ => by
        simpa [show u ≠ s from fun e => hs (e ▸ huJ)] using hf u (Finset.mem_insert_of_mem huJ)
    rw [ite_eq_right hnot]

/-- Split-cylinder congruence-monotonicity helper on `seen : List α`. -/
public theorem cylSum_split_le (seen : List α) (z : α → β) {s : α} (hs : s ∉ seen)
    {g₁ g₂ : (α → β) → ℝ} {g₁' g₂' : β → (α → β) → ℝ}
    (h₁ : ∀ c f, f s = c → g₁ f = g₁' c f) (h₂ : ∀ c f, f s = c → g₂ f = g₂' c f)
    (hle : ∀ c, cylSum (s :: seen).toFinset (Function.update z s c) (g₁' c) ≤
      cylSum (s :: seen).toFinset (Function.update z s c) (g₂' c)) :
    cylSum seen.toFinset z g₁ ≤ cylSum seen.toFinset z g₂ := by
  have hs' : s ∉ seen.toFinset := fun h => hs (List.mem_toFinset.mp h)
  rw [cylSum_split seen.toFinset z hs', cylSum_split seen.toFinset z hs']
  refine Finset.sum_le_sum fun c _ => cylSum_congr_le _ _
    (fun f hf => h₁ c f (by simpa using hf s (Finset.mem_insert_self s _)))
    (fun f hf => h₂ c f (by simpa using hf s (Finset.mem_insert_self s _))) ?_
  rw [← List.toFinset_cons]
  exact hle c

/-- Re-sample an unfixed coordinate `s` not in `J` uniformly inside `cylSum`. -/
public theorem cylSum_update_avg (J : Finset α) (z : α → β) {s : α} (hs : s ∉ J)
    (g : (α → β) → ℝ) :
    cylSum J z g =
      (Fintype.card β : ℝ)⁻¹ * ∑ c : β, cylSum J z (fun h => g (Function.update h s c)) := by
  let f h := if ∀ u ∈ J, h u = z u then g h else 0
  have hupd := congrArg (fun ν : PMF (α → β) => ∑ h, (ν h).toReal * f h)
    (Probability.PMF.uniformOfFintype_update (ι := α) (γ := β) s).symm
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    mul_assoc, ← Finset.mul_sum, Finset.sum_mul] at hupd
  rw [show cylSum J z g = (Fintype.card (α → β) : ℝ)⁻¹ * ∑ h, f h by
      simp [cylSum, uniformOracle, f, Finset.mul_sum, apply_ite], hupd, Finset.sum_comm]
  refine congrArg ((Fintype.card β : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun c _ => ?_)
  rw [Probability.PMF.sum_map_mul]
  refine Finset.sum_congr rfl fun h0 _ => ?_
  have hiff : (∀ u ∈ J, Function.update h0 s c u = z u) ↔ ∀ u ∈ J, h0 u = z u :=
    forall₂_congr fun u hu => by simp [show u ≠ s from fun e => hs (e ▸ hu)]
  simp only [f, uniformOracle, hiff]
  split_ifs <;> simp

/-- Mass of a cylinder after inserting one unfixed coordinate `s ∉ J`. -/
public theorem cylSum_insert_const (J : Finset α) (z : α → β) {s : α} (hs : s ∉ J) (c : β) :
    cylSum (insert s J) (Function.update z s c) (fun _ => 1) =
      (Fintype.card β : ℝ)⁻¹ * cylSum J z (fun _ => 1) := by
  have heq (c' : β) : cylSum (insert s J) (Function.update z s c') (fun _ => 1) =
      cylSum (insert s J) (Function.update z s c) (fun _ => 1) := by
    let e := Equiv.piCongrRight fun u : α => if u = s then Equiv.swap c c' else Equiv.refl β
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hiff : (∀ u ∈ insert s J, e f u = Function.update z s c u) ↔
        ∀ u ∈ insert s J, f u = Function.update z s c' u := forall₂_congr fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huJ
      · simp [e, Equiv.swap_apply_eq_iff]
      · simp [e, show u ≠ s from fun h => hs (h ▸ huJ)]
    exact if_congr hiff.symm (by simp [uniformOracle]) rfl
  have hsp := cylSum_split J z hs (fun _ => 1)
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsp
  rw [hsp, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := β)), one_mul]

end CylSum

/-! ### Slice-Planting and Key-Hit Engine -/

section SliceEngine

variable {Salt K X R : Type}

/-- Replace the `(a, k)`-slice of `H` with `f`. -/
@[expose] public def plantOracle [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : Salt × K × X → R) (f : X → R) : Salt × K × X → R :=
  fun (a', k', x') => if a' = a ∧ k' = k then f x' else H (a', k', x')

private theorem extend_eq_plantOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H : Salt × K × X → R) (f : X → R) :
    Function.extend (fun x : X => (a, k, x)) f H = plantOracle a k H f := by
  funext ⟨a', k', x'⟩
  by_cases h : a' = a ∧ k' = k
  · have hinj : Function.Injective (fun x : X => (a, k, x)) := fun _ _ hx => by simpa using hx
    simp [plantOracle, h.1, h.2, hinj.extend_apply]
  · have hnot : ¬ ∃ x : X, (a, k, x) = (a', k', x') := by
      rintro ⟨_, hx⟩
      cases hx
      exact h ⟨rfl, rfl⟩
    simp [plantOracle, h, Function.extend_apply' _ _ _ hnot]

/-- Re-sampling the unfixed `(a, k)`-slice preserves `O.toPMF`. -/
public theorem toPMF_bind_plantOracle
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) (a : Salt) (k : K)
    (hfree : ∀ x : X, (a, k, x) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle X R).map fun f => plantOracle a k H f) =
      O.toPMF := by
  simpa only [PMF.map, Function.comp_def, extend_eq_plantOracle, PMF.bind_pure] using
    O.toPMF_bind_bind_extend (e := fun x : X => (a, k, x))
      (fun _ _ h => by simpa using h) hfree PMF.pure

/-- Stateful oracle answering with `H` and latching `true` on any query to slice `(a, k)`. -/
@[expose] public def flagKeyOracle [DecidableEq Salt] [DecidableEq K] (H : Salt × K × X → R)
    (a : Salt) (k : K) : Salt × K × X → StateT Bool ProbComp R :=
  fun (a', k', x') s => pure (H (a', k', x'), s || decide (a' = a ∧ k' = k))

/-- Run `p` against `flagKeyOracle H a k` starting at flag `s`, returning `true` if hit
and otherwise running `next`. -/
@[expose] public def evalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagKeyOracle H a k)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem evalFlag_query_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (s : Bool) (q : Salt × K × X)
    (cont : R → ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) :
    evalFlag H a k s (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a k (s || decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
  change evalFlag H a k s (ProbOracleComp.query q >>= cont) next = _
  rw [evalFlag, runState_bind, runState_query, evalFlag]
  congr 1

/-- Unfold `evalFlag` on a private random-coin query `Sum.inl m`. -/
public theorem prob_evalFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : Salt × K × X => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k s (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalFlag H a k s (cont c) next] := by
  have heq : evalFlag H a k s (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalFlag H a k s (cont c) next := by
    simp only [evalFlag, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

/-- Once the key-hit latch is `true`, `evalFlag` returns `true` with probability `1`. -/
public theorem evalFlag_true {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inl m) >>= cont) next] = 1
      rw [prob_evalFlag_inl]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    | inr q =>
      change Pr[evalFlag H a k true (OracleComp.query (Sum.inr q) >>= cont) next] = 1
      rw [evalFlag_query_inr, Bool.true_or]
      exact ih (H q)

/-- Unfold `evalFlag` starting from `false` on an oracle query `Sum.inr (qa, qk, qx)`. -/
public theorem prob_evalFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) (k : K) (qa : Salt) (qk : K) (qx : X)
    (cont : R → ProbOracleComp (fun _ : Salt × K × X => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) next] =
      if qa = a ∧ qk = k then 1 else Pr[evalFlag H a k false (cont (H (qa, qk, qx))) next] := by
  rw [evalFlag_query_inr, Bool.false_or]
  by_cases h : qa = a ∧ qk = k <;> simp [h, evalFlag_true]

/-- Separate a planted-slice step from a blind step by the key-hit probability. -/
public theorem abs_plant_step_le {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (f : X → R) (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : Salt × K × X => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : Salt × K × X => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v,
      |Pr[(c₁ v).run fun x => pure (plantOracle a k H f x)] -
        Pr[(c₂ v).run fun x => pure (H x)]| ≤ Pr[h v]) :
    |Pr[(p >>= c₁).run fun x => pure (plantOracle a k H f x)] -
      Pr[(p >>= c₂).run fun x => pure (H x)]| ≤ Pr[evalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[evalFlag H a k false (OracleComp.query (Sum.inl m) >>= cont) h]
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalFlag_inl,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      rcases q with ⟨qa, qk, qx⟩
      change |Pr[ProbOracleComp.run
          (OracleComp.query (Sum.inr (qa, qk, qx)) >>= fun v => cont v >>= c₁) _] -
        Pr[ProbOracleComp.run
          (OracleComp.query (Sum.inr (qa, qk, qx)) >>= fun v => cont v >>= c₂) _]| ≤
          Pr[evalFlag H a k false (OracleComp.query (Sum.inr (qa, qk, qx)) >>= cont) h]
      rw [prob_run_query_inr, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : qa = a ∧ qk = k
      · rw [ite_eq_left hqk]
        have hadv : (Game.advantage
            (ProbComp.eval (ProbOracleComp.run (cont (plantOracle a k H f (qa, qk, qx)) >>= c₁)
              fun x => pure (plantOracle a k H f x)))
            (ProbComp.eval (ProbOracleComp.run (cont (H (qa, qk, qx)) >>= c₂)
              fun x => pure (H x))) : ℝ) ≤ 1 :=
          NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
        rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv
      · rw [ite_eq_right hqk,
          show plantOracle a k H f (qa, qk, qx) = H (qa, qk, qx) by simp [plantOracle, hqk]]
        exact ih (H (qa, qk, qx))

/-- Union bound on the sum over keys `k` of `evalFlag` for an `n`-query program. -/
public theorem sum_evalFlag_le {α : Type} [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × X → R) (a : Salt) {p : ProbOracleComp (fun _ : Salt × K × X => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[evalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have hrew (k : K) : Pr[evalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [hrew]
    linarith [hnext v, Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      simp_rw [prob_evalFlag_inl H a _ false d cont]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      rcases q with ⟨qa, qk, qx⟩
      simp only [Sum.elim_inr]
      simp_rw [prob_evalFlag_inr H a _ qa qk qx cont]
      by_cases ha : qa = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qk), ite_eq_left ⟨ha, rfl⟩]
        have hrest : ∑ k ∈ Finset.univ.erase qk,
            (if qa = a ∧ qk = k then (1 : ℝ) else
              Pr[evalFlag H a k false (cont (H (qa, qk, qx))) (next k)]) ≤ C + (m : ℝ) :=
          (Finset.sum_congr rfl fun k hk => by
            simp only [Ne.symm (Finset.ne_of_mem_erase hk), and_false, ↓reduceIte]).trans_le <|
            (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans
              (ih (H (qa, qk, qx)))
        cast_linarith
      · have hrest : ∑ k : K,
            (if qa = a ∧ qk = k then (1 : ℝ) else
              Pr[evalFlag H a k false (cont (H (qa, qk, qx))) (next k)]) =
            ∑ k : K, Pr[evalFlag H a k false (cont (H (qa, qk, qx))) (next k)] :=
          Finset.sum_congr rfl fun k _ => by simp only [ha, false_and, ↓reduceIte]
        rw [hrest]
        have ihq := ih (H (qa, qk, qx))
        cast_linarith

/-- Expectation invariance under re-sampling an unfixed injective slice of `O.toPMF` via
`Function.extend`. -/
public theorem sum_toReal_extend_eq {D R X : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D} (he : Function.Injective e)
    (hfree : ∀ x : X, e x ∉ O.fixed) (g : (D → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * g (Function.extend e f H) := by
  classical
  have hpmf : (O.toPMF.bind fun H => (uniformOracle X R).map fun f => Function.extend e f H) =
      O.toPMF := by
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using
      O.toPMF_bind_bind_extend he hfree PMF.pure
  conv_lhs => rw [← hpmf]
  rw [Probability.PMF.sum_bind_mul]
  exact Finset.sum_congr rfl fun H _ => by rw [Probability.PMF.sum_map_mul]

/-- Expectation invariance under re-sampling an unfixed `(a, k)`-slice of `O.toPMF`. -/
public theorem sum_toReal_plantOracle_eq
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) (a : Salt) (k : K)
    (hfree : ∀ x : X, (a, k, x) ∉ O.fixed) (g : (Salt × K × X → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * g (plantOracle a k H f) := by
  simpa only [extend_eq_plantOracle] using
    sum_toReal_extend_eq O (e := fun x : X => (a, k, x)) (fun _ _ h => by simpa using h) hfree g

private theorem bfrom_slice_diff_term_le {D R X : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D} (he : Function.Injective e)
    (real₁ real₂ : (D → R) → ℝ) (eval₂ : (D → R) → (X → R) → ℝ)
    (blind₁ blind₂ hit₁ hit₂ : (D → R) → (X → R) → ℝ)
    (hreal₁ : ∀ H, 0 ≤ real₁ H ∧ real₁ H ≤ 1)
    (hreal₂ : ∀ H, 0 ≤ real₂ H ∧ real₂ H ≤ 1) {err : ℝ}
    (hrew₂ : (∀ x, e x ∉ O.fixed) →
      ∑ H, (O.toPMF H).toReal * real₂ H =
        ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * eval₂ H f)
    (hstep₁ : ∀ H f, |real₁ (Function.extend e f H) - blind₁ H f| ≤ hit₁ H f)
    (hstep₂ : ∀ H f, |eval₂ H f - blind₂ H f| ≤ hit₂ H f)
    (hblind : ∀ H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blind₁ H f) -
        ∑ f : X → R, (uniformOracle X R f).toReal * blind₂ H f| ≤ err)
    (bad : Prop) [Decidable bad] (hfree : ¬ bad → ∀ x : X, e x ∉ O.fixed) :
    |∑ H, (O.toPMF H).toReal * (real₁ H - real₂ H)| ≤
      (if bad then (1 : ℝ) else 0) +
        (∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal *
          (hit₁ H f + hit₂ H f)) + err := by
  by_cases hbad : bad
  · rw [ite_eq_left hbad]
    have h1 : |∑ H, (O.toPMF H).toReal * (real₁ H - real₂ H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_congr rfl fun H _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]).trans_le <|
        Probability.PMF.sum_mul_le O.toPMF _ 1 fun H =>
          abs_sub_le_iff.mpr ⟨by linarith [(hreal₁ H).2, (hreal₂ H).1],
            by linarith [(hreal₁ H).1, (hreal₂ H).2]⟩
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * (hit₁ H f + hit₂ H f) :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg ((abs_nonneg _).trans (hstep₁ H f)) ((abs_nonneg _).trans (hstep₂ H f))))
    linarith [(abs_nonneg _).trans (hblind fun _ => Classical.choice ‹Nonempty R›)]
  · rw [ite_eq_right hbad, zero_add]
    let avg (g : (X → R) → ℝ) : ℝ := ∑ f, (uniformOracle X R f).toReal * g f
    have hstepAvg (u b h : (X → R) → ℝ) (hs : ∀ f, |u f - b f| ≤ h f) :
        |avg u - avg b| ≤ avg h := by
      rw [show avg u - avg b = ∑ f, (uniformOracle X R f).toReal * (u f - b f) by
        simp_rw [avg, mul_sub, Finset.sum_sub_distrib]]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hs f) ENNReal.toReal_nonneg)
    have hH (H : D → R) :
        |avg (fun f => real₁ (Function.extend e f H)) - avg (eval₂ H)| ≤
          avg (fun f => hit₁ H f + hit₂ H f) + err := by
      have h1 := hstepAvg _ _ _ (hstep₁ H)
      have h2 := hstepAvg _ _ _ (hstep₂ H)
      have t1 := abs_sub_le (avg fun f => real₁ (Function.extend e f H))
        (avg (blind₁ H)) (avg (eval₂ H))
      have t2 := abs_sub_le (avg (blind₁ H)) (avg (blind₂ H)) (avg (eval₂ H))
      rw [abs_sub_comm (avg (blind₂ H))] at t2
      simp_rw [avg, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
      linarith [hblind H]
    rw [show ∑ H, (O.toPMF H).toReal * (real₁ H - real₂ H) = ∑ H, (O.toPMF H).toReal *
        (avg (fun f => real₁ (Function.extend e f H)) - avg (eval₂ H)) by
          dsimp only [avg]
          simp_rw [mul_sub, Finset.sum_sub_distrib,
            sum_toReal_extend_eq O he (hfree hbad) real₁, hrew₂ (hfree hbad)]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal *
          (avg (fun f => hit₁ H f + hit₂ H f) + err)) fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hH H) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [avg, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]

private theorem bfrom_slice_avg_core_le {Salt K X D R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) (w : PMF K) {wmax : ℝ}
    (hwmax : ∀ k : K, (w k).toReal ≤ wmax)
    (e : Salt → K → X → D) (he : ∀ a k, Function.Injective (e a k))
    (bad : Salt → Finset K)
    (hfree : ∀ a k, k ∉ bad a → ∀ x : X, e a k x ∉ O.fixed)
    (hbad_sum : ∑ a : Salt, (bad a).card ≤ P)
    (real₁ real₂ : Salt → K → (D → R) → ℝ)
    (eval₂ : Salt → K → (D → R) → (X → R) → ℝ)
    (blind₁ blind₂ hit₁ hit₂ : Salt → K → (D → R) → (X → R) → ℝ)
    (hreal₁ : ∀ a k H, 0 ≤ real₁ a k H ∧ real₁ a k H ≤ 1)
    (hreal₂ : ∀ a k H, 0 ≤ real₂ a k H ∧ real₂ a k H ≤ 1) {budget err : ℝ}
    (hrew₂ : ∀ a k, (∀ x, e a k x ∉ O.fixed) →
      ∑ H, (O.toPMF H).toReal * real₂ a k H =
        ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle X R f).toReal * eval₂ a k H f)
    (hstep₁ : ∀ a k H f, |real₁ a k (Function.extend (e a k) f H) - blind₁ a k H f| ≤ hit₁ a k H f)
    (hstep₂ : ∀ a k H f, |eval₂ a k H f - blind₂ a k H f| ≤ hit₂ a k H f)
    (hhit : ∀ a H f, ∑ k : K, (hit₁ a k H f + hit₂ a k H f) ≤ budget)
    (hblind : ∀ a k H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blind₁ a k H f) -
        ∑ f : X → R, (uniformOracle X R f).toReal * blind₂ a k H f| ≤ err) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (w k).toReal *
        ∑ H, (O.toPMF H).toReal * (real₁ a k H - real₂ a k H)| ≤
      (P : ℝ) * wmax / (Fintype.card Salt : ℝ) + budget * wmax + err := by
  classical
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  obtain ⟨k₀, _⟩ := w.support_nonempty
  have hwmax_nn : 0 ≤ wmax := ENNReal.toReal_nonneg.trans (hwmax k₀)
  have havg (a : Salt) :
      |∑ k : K, (w k).toReal * ∑ H, (O.toPMF H).toReal * (real₁ a k H - real₂ a k H)| ≤
        ((bad a).card : ℝ) * wmax + budget * wmax + err := by
    let hitE (k : K) : ℝ := ∑ H, (O.toPMF H).toReal *
      ∑ f : X → R, (uniformOracle X R f).toReal * (hit₁ a k H f + hit₂ a k H f)
    have hhit_nn (k : K) : 0 ≤ hitE k := Finset.sum_nonneg fun H _ =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun f _ =>
        mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg ((abs_nonneg _).trans (hstep₁ a k H f))
            ((abs_nonneg _).trans (hstep₂ a k H f))))
    have hhit_sum : ∑ k : K, hitE k ≤ budget := by
      dsimp only [hitE]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm).trans_le ?_
      refine Probability.PMF.sum_mul_le O.toPMF _ budget fun H => ?_
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm).trans_le
        (Probability.PMF.sum_mul_le (uniformOracle X R) _ budget fun f => hhit a H f)
    have hstep1 :
        |∑ k : K, (w k).toReal * ∑ H, (O.toPMF H).toReal * (real₁ a k H - real₂ a k H)| ≤
          ∑ k : K, (w k).toReal * ((if k ∈ bad a then (1 : ℝ) else 0) + hitE k + err) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (bfrom_slice_diff_term_le O (he a k) (real₁ a k)
          (real₂ a k) (eval₂ a k) (blind₁ a k) (blind₂ a k) (hit₁ a k) (hit₂ a k)
          (hreal₁ a k) (hreal₂ a k) (hrew₂ a k) (hstep₁ a k) (hstep₂ a k) (hblind a k)
          (k ∈ bad a) (hfree a k)) ENNReal.toReal_nonneg
    calc _ ≤ (∑ k : K, (w k).toReal * ((if k ∈ bad a then (1 : ℝ) else 0) + hitE k)) + err := by
          refine hstep1.trans_eq ?_
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal w, one_mul]
      _ ≤ (∑ k : K, wmax * ((if k ∈ bad a then (1 : ℝ) else 0) + hitE k)) + err :=
          add_le_add_left (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hwmax k)
            (add_nonneg (by split_ifs <;> norm_num) (hhit_nn k))) err
      _ = wmax * (((bad a).card : ℝ) + ∑ k : K, hitE k) + err := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((bad a).card : ℝ) * wmax + budget * wmax + err := by nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => havg a)) (by positivity)).trans ?_
  have hbad_r : ∑ a : Salt, ((bad a).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hbad_sum
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (((bad a).card : ℝ) * wmax + budget * wmax + err)
      = (∑ a : Salt, ((bad a).card : ℝ)) * wmax / (Fintype.card Salt : ℝ) +
          budget * wmax + err := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [hSalt.ne']
    _ ≤ (P : ℝ) * wmax / (Fintype.card Salt : ℝ) + budget * wmax + err := by gcongr

/-- Average `BF-ROM` bound for resampling an injection-indexed slice weighted by `w : PMF K`,
allowing a blind-simulation error `err`. -/
public theorem bfrom_weighted_resample_le {Salt K X D R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) (w : PMF K) {wmax : ℝ}
    (hwmax : ∀ k : K, (w k).toReal ≤ wmax)
    (e : Salt → K → X → D) (he : ∀ a k, Function.Injective (e a k))
    (bad : Salt → Finset K)
    (hfree : ∀ a k, k ∉ bad a → ∀ x : X, e a k x ∉ O.fixed)
    (hbad_sum : ∑ a : Salt, (bad a).card ≤ P)
    (realRun : Salt → K → (D → R) → ℝ) (blindRun : Salt → (D → R) → (X → R) → ℝ)
    (hitRun : Salt → K → (D → R) → (X → R) → ℝ) (idealRun : Salt → (D → R) → ℝ)
    (hreal : ∀ a k H, 0 ≤ realRun a k H ∧ realRun a k H ≤ 1)
    (hideal : ∀ a H, 0 ≤ idealRun a H ∧ idealRun a H ≤ 1) {budget err : ℝ}
    (hstep : ∀ a k H f, |realRun a k (Function.extend (e a k) f H) - blindRun a H f| ≤
      hitRun a k H f)
    (hblind : ∀ a H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blindRun a H f) - idealRun a H| ≤ err)
    (hhit : ∀ a H f, ∑ k : K, hitRun a k H f ≤ budget) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (w k).toReal *
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
      (P : ℝ) * wmax / (Fintype.card Salt : ℝ) + budget * wmax + err :=
  bfrom_slice_avg_core_le O w hwmax e he bad hfree hbad_sum
    realRun (fun a _ => idealRun a) (fun a _ H _ => idealRun a H)
    (fun a _ => blindRun a) (fun a _ H _ => idealRun a H) hitRun (fun _ _ _ _ => 0)
    hreal (fun a _ H => hideal a H)
    (fun _ _ _ => by simp_rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle X R),
      one_mul])
    hstep (fun _ _ _ _ => by simp) (fun a H f => by simpa using hhit a H f)
    (fun a _ H => by
      simpa only [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle X R), one_mul]
        using hblind a H)

private def badKeys {Salt K X R : Type} [DecidableEq Salt] [DecidableEq K]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) (a : Salt) : Finset K :=
  (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1

private theorem card_badKeys_sum_le {Salt K X R : Type}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P) :
    ∑ a : Salt, (badKeys O a).card ≤ P :=
  (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le

/-- Two-sided `k`-indexed average `BF-ROM` bound via slice planting, key-hit budgeting, and
blind simulation. -/
public theorem bfrom_slice_avg_diff_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realRun : Bool → Salt → K → (Salt × K × X → R) → ℝ)
    (blindRun : Bool → Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (hitRun : Bool → Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (hreal : ∀ side a k H, 0 ≤ realRun side a k H ∧ realRun side a k H ≤ 1) {budget err : ℝ}
    (hstep : ∀ side a k H f,
      |realRun side a k (plantOracle a k H f) - blindRun side a k H f| ≤ hitRun side a k H f)
    (hhit : ∀ a H f, ∑ k : K, (hitRun false a k H f + hitRun true a k H f) ≤ budget)
    (hblind : ∀ a k H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blindRun false a k H f) -
        ∑ f : X → R, (uniformOracle X R f).toReal * blindRun true a k H f| ≤ err) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realRun false a k H - realRun true a k H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        budget / (Fintype.card K : ℝ) + err := by
  have hrew : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H, (O.toPMF H).toReal * (realRun false a k H - realRun true a k H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (PMF.uniformOfFintype K k).toReal *
        ∑ H, (O.toPMF H).toReal * (realRun false a k H - realRun true a k H) := by
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [hrew]
  refine (bfrom_slice_avg_core_le O (PMF.uniformOfFintype K) (wmax := (Fintype.card K : ℝ)⁻¹)
    (fun k => (Probability.PMF.uniformOfFintype_apply_toReal k).le)
    (fun a k x => (a, k, x)) (fun _ _ _ _ hx => by simpa using hx)
    (badKeys O)
    (fun a k hk x hx => hk (Finset.mem_image.mpr ⟨(a, k, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩))
    (card_badKeys_sum_le O)
    (realRun false) (realRun true) (fun a k H f => realRun true a k (plantOracle a k H f))
    (blindRun false) (blindRun true) (hitRun false) (hitRun true) (hreal false) (hreal true)
    (fun a k hfree => sum_toReal_plantOracle_eq O a k hfree (realRun true a k))
    (fun a k H f => (extend_eq_plantOracle a k H f).symm ▸ hstep false a k H f)
    (hstep true) hhit hblind).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Average `BF-ROM` bound via slice planting, key-hit budgeting, and blind simulation. -/
public theorem bfrom_slice_avg_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × X) R P)
    (realRun : Salt → K → (Salt × K × X → R) → ℝ)
    (blindRun : Salt → (Salt × K × X → R) → (X → R) → ℝ)
    (hitRun : Salt → K → (Salt × K × X → R) → (X → R) → ℝ)
    (idealRun : Salt → (Salt × K × X → R) → ℝ)
    (hreal : ∀ a k H, 0 ≤ realRun a k H ∧ realRun a k H ≤ 1)
    (hideal : ∀ a H, 0 ≤ idealRun a H ∧ idealRun a H ≤ 1) {budget err : ℝ}
    (hstep : ∀ a k H f,
      |realRun a k (plantOracle a k H f) - blindRun a H f| ≤ hitRun a k H f)
    (hhit : ∀ a H f, ∑ k : K, hitRun a k H f ≤ budget)
    (hblind : ∀ a H,
      |(∑ f : X → R, (uniformOracle X R f).toReal * blindRun a H f) - idealRun a H| ≤ err) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        budget / (Fintype.card K : ℝ) + err := by
  have hrew : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (PMF.uniformOfFintype K k).toReal *
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H) := by
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [hrew]
  refine (bfrom_weighted_resample_le O (PMF.uniformOfFintype K) (wmax := (Fintype.card K : ℝ)⁻¹)
    (fun k => (Probability.PMF.uniformOfFintype_apply_toReal k).le)
    (fun a k x => (a, k, x)) (fun _ _ _ _ hx => by simpa using hx)
    (badKeys O)
    (fun a k hk x hx => hk (Finset.mem_image.mpr ⟨(a, k, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩))
    (card_badKeys_sum_le O)
    realRun blindRun hitRun idealRun hreal hideal
    (fun a k H f => (extend_eq_plantOracle a k H f).symm ▸ hstep a k H f) hblind hhit).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Rewrite a salted, keyed `BF-ROM` distinguishing advantage as a salt/key/oracle average. -/
public theorem bfrom_salted_adv_eq_avg {D R Salt K : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype (D → R)]
    {P : ℕ} (O : BitFixingOracle D R P)
    (real : Salt → K → ProbOracleComp (fun _ : D => R) Bool)
    (ideal : Salt → ProbOracleComp (fun _ : D => R) Bool) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let k ← ProbOracleComp.sample ($ᵗ K)
        real a k))
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        ideal a)) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(real a k).run fun x => pure (H x)] -
            Pr[(ideal a).run fun x => pure (H x)])| := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    evalAgainstOracle, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hr : ∑ H, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
          ProbOracleComp.sample ($ᵗ K) >>= fun k => real a k).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal * Pr[(real a k).run fun x => pure (H x)] := by
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
  have hi : ∑ H, (O.toPMF H).toReal *
        Pr[(ProbOracleComp.sample ($ᵗ Salt) >>= fun a => ideal a).run fun x => pure (H x)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal * Pr[(ideal a).run fun x => pure (H x)] := by
    have h1 : ∑ H, (O.toPMF H).toReal *
          Pr[(ProbOracleComp.sample ($ᵗ Salt) >>= fun a => ideal a).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ∑ H, (O.toPMF H).toReal * Pr[(ideal a).run fun x => pure (H x)] := by
      simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [h1]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne'])
  rw [hr, hi, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]

end SliceEngine

/-! ### Unsalted-Table Hitting and Expected-Image Helpers -/

section UnsaltedTable

/-- Embedding of self-maps `R -> R` into `BitString S` whenever `|R -> R| <= 2 ^ S`. -/
public noncomputable def tableEmb {R : Type} [Fintype R] [DecidableEq R]
    {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) : (R → R) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hS))

/-- For distinct domain coordinates `p != q`, a uniform random function `g : D -> R` satisfies
`g p = f (g q)` with probability `1 / |R|`. -/
public theorem prob_uniformOracle_apply_eq {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    {p q : D} (hne : p ≠ q) (f : R → R) :
    ∑ g : D → R, (uniformOracle D R g).toReal *
        (if g p = f (g q) then (1 : ℝ) else 0) =
      1 / (Fintype.card R : ℝ) := by
  have hupd : (PMF.uniformOfFintype R).bind
      (fun y => (uniformOracle D R).map fun g => Function.update g p y) =
      uniformOracle D R := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_update p (γ := R)
  have hrew := congrArg (fun ν : PMF (D → R) =>
    ∑ g, (ν g).toReal * (if g p = f (g q) then (1 : ℝ) else 0)) hupd.symm
  simp only [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul] at hrew
  rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ g : D → R, (uniformOracle D R g).toReal *
        ∑ y : R, (PMF.uniformOfFintype R y).toReal *
          (if y = f (g q) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun g _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by
          simp only [Function.update_self, Function.update_of_ne hne.symm]
          ring
    _ = 1 / (Fintype.card R : ℝ) := by
      have hin (g : D → R) :
          ∑ y : R, (PMF.uniformOfFintype R y).toReal *
            (if y = f (g q) then (1 : ℝ) else 0) = 1 / (Fintype.card R : ℝ) := by
        simp [one_div]
      simp_rw [hin]
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Probability that at least one coordinate in the image of `e : K -> D` under a uniform
random oracle equals `t`. -/
public theorem prob_uniformOracle_exists_eq {D K R : Type}
    [Fintype D] [DecidableEq D] [Fintype K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (e : K ↪ D) (t : R) :
    ∑ H : D → R, (uniformOracle D R H).toReal *
        (if ∃ k : K, H (e k) = t then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K := by
  let eFin : Fin (Fintype.card K) ↪ D :=
    ⟨fun i => e ((Fintype.equivFin K).symm i), fun _ _ h =>
      (Fintype.equivFin K).symm.injective (e.injective h)⟩
  have hset : {H : D → R | ∃ k : K, H (e k) = t} =
      (fun H i => H (eFin i)) ⁻¹' {v | ∃ i, v i ∈ ({t} : Set R)} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by
        change H (e ((Fintype.equivFin K).symm (Fintype.equivFin K k))) = t
        simpa using hk⟩,
      fun ⟨i, hi⟩ => ⟨(Fintype.equivFin K).symm i, hi⟩⟩
  have hsum : ∑ H : D → R, (uniformOracle D R H).toReal *
        (if ∃ k : K, H (e k) = t then (1 : ℝ) else 0) =
      Pr[uniformOracle D R, {H | ∃ k : K, H (e k) = t}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun H _ => by by_cases h : ∃ k : K, H (e k) = t <;> simp [h]
  have hprob := Probability.PMF.toOuterMeasure_iid_exists
    (PMF.uniformOfFintype R) ({t} : Set R) (Fintype.card K)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding eFin, PMF.toOuterMeasure_map_apply,
    ← hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at hprob
  have hle : (Fintype.card R : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := R))
  rw [hsum, one_div]
  unfold uniformOracle
  ennreal_to_real using hprob

/-- Expected size of `{H (e k) | k : K}` under a uniform random oracle `H : D -> R`. -/
public theorem expected_image_card_uniformOracle {D K R : Type}
    [Fintype D] [DecidableEq D] [Fintype K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (e : K ↪ D) :
    ∑ H : D → R, (uniformOracle D R H).toReal *
        ((Finset.univ.image fun k : K => H (e k)).card : ℝ) =
      (Fintype.card R : ℝ) * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) := by
  have hind (H : D → R) :
      ((Finset.univ.image fun k : K => H (e k)).card : ℝ) =
        ∑ t : R, if ∃ k : K, H (e k) = t then (1 : ℝ) else 0 := by simp
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prob_uniformOracle_exists_eq e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Every distinct value in `Finset.univ.image key` contributes at least one matching preimage
to the `Function.extend` lookup-table sum. -/
public theorem image_card_le_sum_extend {K α β : Type} [Fintype K] [DecidableEq α] [DecidableEq β]
    (key : K → α) (val : K → α → β) (fallback : α → β) :
    ((Finset.univ.image key).card : ℝ) ≤
      ∑ k : K,
        if val k (key k) = Function.extend key (fun k' => val k' (key k)) fallback (key k)
        then (1 : ℝ) else 0 := by
  classical
  let img := Finset.univ.image key
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := img) (g := key)
    (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)),
    ← nsmul_one img.card, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp hc
  have hex : ∃ k : K, key k = c := ⟨k0, hk0⟩
  have hmem : Classical.choose hex ∈ Finset.univ.filter (fun k : K => key k = c) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
  have hval : (if val (Classical.choose hex) (key (Classical.choose hex)) =
      Function.extend key (fun k' => val k' (key (Classical.choose hex))) fallback
        (key (Classical.choose hex)) then (1 : ℝ) else 0) = 1 := by
    simp only [Classical.choose_spec hex, Function.extend_def, dite_eq_left hex, ↓reduceIte]
  exact hval.symm.trans_le <| Finset.single_le_sum (f := fun k : K =>
    if val k (key k) = Function.extend key (fun k' => val k' (key k)) fallback (key k)
    then (1 : ℝ) else 0) (fun _ _ => by positivity) hmem

end UnsaltedTable

/-! ### Majority-Bit Helper -/

private theorem majBit_agree_avg (b0 : Bool) :
    (∑ b : Fin 3 → Bool, ∑ k : Fin 3,
      if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℕ) else 0) = if b0 then 6 else 18 := by
  cases b0 <;> decide

/-- Expected fraction of coordinates `k : Fin 3` where `xor b0 (H (e k) 0)` agrees with the
majority of the three first bits `(H (e k') 0)_{k' : Fin 3}` under a uniform random oracle. -/
public theorem prob_uniformOracle_majBit_agree {D : Type} [Fintype D] [DecidableEq D]
    {mLen : ℕ} (e : Fin 3 ↪ D) (b0 : Bool) :
    ∑ H : D → BitString (mLen + 1),
      (uniformOracle D (BitString (mLen + 1)) H).toReal *
        ((3 : ℝ)⁻¹ * ∑ k : Fin 3,
          if (xor b0 (H (e k) 0) == Cslib.majority 3 fun k' => H (e k') 0) then (1 : ℝ)
          else 0) =
      if b0 then 1 / 4 else 3 / 4 := by
  let splitBit : (Fin 3 → BitString (mLen + 1)) ≃ (Fin 3 → Bool) × (Fin 3 → BitString mLen) :=
    (Equiv.arrowCongr (Equiv.refl (Fin 3))
      (Fin.consEquiv fun _ : Fin (mLen + 1) => Bool).symm).trans (Equiv.arrowProdEquivProdArrow ..)
  have hproj : (uniformOracle D (BitString (mLen + 1))).map (fun H k => H (e k) 0) =
      PMF.uniformOfFintype (Fin 3 → Bool) := by
    rw [uniformOracle, show (fun (H : D → BitString (mLen + 1)) k => H (e k) 0) =
        (Prod.fst ∘ splitBit) ∘ (fun H k => H (e k)) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv splitBit,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  have hsum := Probability.PMF.sum_map_mul (uniformOracle D (BitString (mLen + 1)))
    (fun H k => H (e k) 0)
    (fun b => (3 : ℝ)⁻¹ * ∑ k : Fin 3, if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℝ) else 0)
  rw [hproj] at hsum
  refine hsum.symm.trans ?_
  simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
  have hm : (∑ b : Fin 3 → Bool, ∑ k : Fin 3,
      if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℝ) else 0) = if b0 then 6 else 18 := by
    cases b0 <;> exact_mod_cast majBit_agree_avg _
  rw [hm]
  cases b0 <;> norm_num

/-! ### Separation Numerical and Asymptotic Helpers -/

/-- For every `1 ≤ n`, `(1 - 1 / n) ^ n ≤ 2 / 5` (via `1 - x ≤ exp (-x)` and `5 / 2 ≤ exp 1`). -/
public theorem one_sub_inv_pow_le_two_fifths {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ 2 / 5 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_ge hn_pos.le)
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  have h2 : (1 - 1 / (n : ℝ)) ^ n ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n :=
    pow_le_pow_left₀ h0 h1 n
  have h3 : (Real.exp (-(1 / (n : ℝ)))) ^ n = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    field_simp [hn_pos.ne']
  have h4 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  exact (h2.trans_eq h3).trans ((inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith))

/-- `2 ^ n / (|BitString n| * |BitString n|) = 1 / 2 ^ n` is negligible. -/
public theorem negligible_bitString_two_pow :
    Negligible (fun n => ((2 ^ n : ℕ) : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (((2 ^ n : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0)) : ℝ) ≤
      ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n := .of_forall fun n => by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_one]
    exact le_of_eq (by field_simp)
  have hp : PolynomiallyBounded (fun _ : ℕ => 1) := .const 1
  negligible eventually hle

/-- Commute an outer `PMF.bind` past three nested `PMF.bind` calls. -/
public theorem bind_comm_triple {α β γ δ ε : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => k h a b c) =
      ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => μ.bind fun h => k h a b c := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₂) (funext fun _ => PMF.bind_comm ..)

/-- Under a uniform `BitString (mLen + 1)` distribution, bit `0` equals any fixed `b : Bool`
with probability `2⁻¹`. -/
public theorem pmf_uniform_first_bit_beq {mLen : ℕ} (b : Bool) :
    ((PMF.uniformOfFintype (BitString (mLen + 1))).bind
      fun u => PMF.pure (u 0 == b)) true = 2⁻¹ := by
  have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (mLen + 1) => Bool) 0
  have hcomp : (fun u : BitString (mLen + 1) => PMF.pure (u 0 == b)) =
      (fun x : Bool => PMF.pure (x == b)) ∘ fun u => u 0 := rfl
  rw [hcomp, ← PMF.bind_map, hm, PMF.bind_apply, tsum_bool]
  cases b <;> simp [PMF.uniformOfFintype_apply]

end Cslib.Crypto.AIROM
