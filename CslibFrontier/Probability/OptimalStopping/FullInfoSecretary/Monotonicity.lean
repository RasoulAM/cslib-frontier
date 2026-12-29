/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
import CslibFrontier.Foundations.Data.List.OfFnInsertNth
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import Mathlib.Data.Fin.Tuple.Take

/-!
# Full-information secretary problem: monotonicity via minimum-deletion coupling

Proves that the optimal full-information win probability `gmValue n 0` is antitone in `n ≥ 1`
(`gmValue_zero_succ_le`, `gmValue_zero_antitoneOn`) by conditioning on the position and value of
the minimum observation and projecting an `(n + 1)`-item stopping rule to an `n`-item rule via
affine rescaling of `[m, 1)` onto `[0, 1)`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_succ_le`:
  `gmValue (n + 1) 0 ≤ gmValue n 0` for all `n ≥ 1`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_antitoneOn`:
  `AntitoneOn (fun n => gmValue n 0) (Set.Ici 1)`.

## References

* [J. P. Gilbert and F. Mosteller, *Recognizing the maximum of a sequence*][GilbertMosteller1966]
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory
open Cslib.ForMathlib.MeasureTheory
  (integral_pow_mul_one_sub_pow ofReal_intervalIntegral_eq_lintegral)
open scoped ENNReal

/-! ### Affine rescaling of truncated uniform draws -/

private theorem volume_restrict_Ico_eq_map {m : ℝ} (hm : m < 1) :
    volume.restrict (Set.Ico m 1) =
      ENNReal.ofReal (1 - m) • Measure.map (fun t : ℝ => m + (1 - m) * t) unitUniform := by
  have hpos : 0 < 1 - m := sub_pos.mpr hm
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply haff hs, unitUniform, Measure.restrict_apply (haff hs)]
  have hpre : ((fun t : ℝ => m + (1 - m) * t) ⁻¹' s) ∩ Set.Ico 0 1 =
      ((1 - m) * ·) ⁻¹' ((m + ·) ⁻¹' (s ∩ Set.Ico m 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, le_add_iff_nonneg_right,
      mul_nonneg_iff_of_pos_left hpos, ← lt_sub_iff_add_lt', mul_lt_iff_lt_one_right hpos]
  rw [hpre, Real.volume_preimage_mul_left hpos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem iidUniform_inter_pi_Ico (n : ℕ) {m : ℝ} (hm : m ∈ Set.Ico (0 : ℝ) 1)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    iidUniform n (S ∩ Set.univ.pi fun _ : Fin n => Set.Ico m 1) =
      ENNReal.ofReal (1 - m) ^ n *
        iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' S) := by
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  have hmeas : Measurable (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) :=
    measurable_pi_iff.mpr fun j => haff.comp (measurable_pi_apply j)
  have hpi : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
      ENNReal.ofReal (1 - m) ^ n •
        Measure.map (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) (iidUniform n) :=
    Measure.pi_eq fun s hs => by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
        show (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun j : Fin n => (fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j) from by
          ext y
          simp only [Set.mem_preimage, Set.mem_univ_pi],
        iidUniform, Measure.pi_pi]
      simp_rw [volume_restrict_Ico_eq_map hm.2, smul_apply, smul_eq_mul,
        Measure.map_apply haff (hs _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  rw [← Measure.restrict_apply hS, iidUniform, Measure.restrict_pi_pi,
    show (fun _ : Fin n => unitUniform.restrict (Set.Ico m 1)) =
      fun _ => volume.restrict (Set.Ico m 1) from by
        funext _
        rw [unitUniform, Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left hm.1)],
    hpi, smul_apply, smul_eq_mul, Measure.map_apply hmeas hS, iidUniform]

private theorem ae_mem_Ioo_iidUniform (m : ℕ) :
    ∀ᵐ x ∂iidUniform m, ∀ j : Fin m, x j ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually <| by
    rw [unitUniform, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact ae_restrict_mem measurableSet_Ioo

/-! ### Minimum-injection stopping rule -/

/-- Deterministic `n`-item rule obtained by injecting a fixed value `m` at position `k : Fin (n+1)`
and rescaling all observed values via `u ↦ m + (1 - m) * u`. -/
private def injectRule {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ) : List ℝ → Bool :=
  fun h =>
    let h' := h.map fun u => m + (1 - m) * u
    if h.length ≤ k.val then
      stop h'
    else
      let d := h.length - k.val
      !(stop (m :: h'.drop d)) && stop (h'.take d ++ m :: h'.drop d)

private theorem injectRule_reverse_of_gt {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ)
    {l : List ℝ} (hk : k.val < l.length) :
    let l' := l.map fun u => m + (1 - m) * u
    injectRule stop k m l.reverse =
      (!(stop (m :: (l'.take k.val).reverse)) &&
        stop (l'.take k.val ++ m :: l'.drop k.val).reverse) := by
  simp only [injectRule, List.length_reverse, not_le.mpr hk, ↓reduceIte, List.map_reverse]
  simp only [← List.length_map (f := fun u => m + (1 - m) * u) (as := l),
    ← List.reverse_take, ← List.reverse_drop, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append]

private theorem measurableRule_injectRule {n : ℕ} {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) (m : ℝ) :
    MeasurableRule (injectRule stop k m) n := by
  intro j
  let f : ℝ → ℝ := fun t => m + (1 - m) * t
  have hf : Measurable f := by fun_prop
  have hfv : Measurable fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 1)) => f (v i) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  by_cases hjk : j.val + 1 ≤ k.val
  · convert (hmeas ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).comp hfv using 1
    funext v
    simp only [injectRule, Function.comp_apply, List.length_reverse, List.length_ofFn, hjk,
      ↓reduceIte, List.map_reverse, List.map_ofFn]
    rfl
  · push Not at hjk
    have hk_le : k.val ≤ j.val + 1 := Nat.le_of_lt hjk
    let k' : Fin (j.val + 2) := ⟨k.val, by omega⟩
    let g1 : (Fin (j.val + 1) → ℝ) → (Fin (k.val + 1) → ℝ) := fun v =>
      Fin.insertNth (Fin.last k.val) m (Fin.take k.val hk_le (f ∘ v))
    let g2 : (Fin (j.val + 1) → ℝ) → (Fin (j.val + 2) → ℝ) := fun v =>
      Fin.insertNth k' m (f ∘ v)
    have hg1 : Measurable g1 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k.val + 1) => ℝ)
        (Fin.last k.val)).symm.measurable.comp
          (measurable_const.prodMk
            (measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply (i.castLE hk_le)) :
              Measurable fun v : Fin (j.val + 1) → ℝ => Fin.take k.val hk_le (f ∘ v)))
    have hg2 : Measurable g2 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j.val + 2) => ℝ) k').symm.measurable.comp
        (measurable_const.prodMk hfv)
    convert (Measurable.of_discrete (f := fun p : Bool × Bool => !p.1 && p.2)).comp
      (((hmeas k).comp hg1).prodMk ((hmeas ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).comp hg2)) using 1
    funext v
    rw [injectRule_reverse_of_gt stop k m (List.length_ofFn.symm ▸ hjk), List.map_ofFn]
    dsimp only [Function.comp_apply, g1, g2]
    rw [← Cslib.List.ofFn_insertNth k' m (f ∘ v),
      Cslib.List.ofFn_insertNth (Fin.last k.val) m (Fin.take k.val hk_le (f ∘ v))]
    simp only [Fin.val_last, Fin.ofFn_take_eq_take_ofFn hk_le, List.take_take, min_self,
      List.drop_take, Nat.sub_self, List.take_zero, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
    rfl

private theorem wins_injectRule_of_wins {n : ℕ} (hn : 1 ≤ n) (stop : List ℝ → Bool)
    (k : Fin (n + 1)) {m : ℝ} (hm : m < 1) {y : Fin n → ℝ} (hy_pos : ∀ j : Fin n, 0 < y j)
    (hw : Wins stop (Fin.insertNth k m fun j => m + (1 - m) * y j)) :
    Wins (injectRule stop k m) y := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  set z : Fin n → ℝ := f ∘ y
  set x : Fin (n + 1) → ℝ := Fin.insertNth k m z
  obtain ⟨p, hstop_p, hmax_p⟩ := hw
  have hpos : 0 < 1 - m := sub_pos.mpr hm
  have hp_ne : p ≠ k := fun hpk => by
    have hle := hpk ▸ hmax_p (k.succAbove ⟨0, hn⟩)
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hle
    exact not_lt_of_ge hle (lt_add_of_pos_right m (mul_pos hpos (hy_pos ⟨0, hn⟩)))
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
  have hsi := (stopIndex_eq_some_iff stop (k.succAbove i).val [] (List.ofFn x)
    (List.length_ofFn.symm ▸ (k.succAbove i).isLt)).mp hstop_p
  simp only [List.append_nil] at hsi
  have hx_list : List.ofFn x = (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val :=
    Cslib.List.ofFn_insertNth k m z
  have hlen_tk : ((List.ofFn z).take k.val).length = k.val := by
    simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_of_lt_succ k.isLt)]
  have htake_x {r : ℕ} (hr : k.val ≤ r) :
      (List.ofFn x).take (r + 1) =
        (List.ofFn z).take k.val ++ m :: ((List.ofFn z).take r).drop k.val := by
    rw [hx_list, List.take_append, hlen_tk, List.take_take, min_eq_right (by omega),
      show r + 1 - k.val = (r - k.val) + 1 by omega, List.take_succ_cons, List.drop_take]
  have hval_eval (j : ℕ) (hjn : j < n) (hj_le : j ≤ i.val) :
      injectRule stop k m ((List.ofFn y).take (j + 1)).reverse =
        stop ((List.ofFn x).take ((k.succAbove ⟨j, hjn⟩).val + 1)).reverse := by
    have hmap_take : ((List.ofFn y).take (j + 1)).map f = (List.ofFn z).take (j + 1) := by
      rw [List.map_take, List.map_ofFn]
    by_cases hjk : j < k.val
    · simp only [injectRule, List.length_reverse, List.length_take, List.length_ofFn,
        min_eq_left (show j + 1 ≤ n by omega), show j + 1 ≤ k.val by omega, ↓reduceIte,
        congrArg Fin.val (Fin.succAbove_of_castSucc_lt k ⟨j, hjn⟩ hjk), Fin.val_castSucc]
      rw [List.map_reverse, hmap_take, hx_list, List.take_append_of_le_length (by omega),
        List.take_take, min_eq_left (by omega)]
    · push Not at hjk
      have hk_lt_p : k.val < (k.succAbove i).val :=
        (congrArg Fin.val (Fin.succAbove_of_le_castSucc k i
          (Fin.le_def.mpr (le_trans hjk hj_le)))).symm ▸ Nat.lt_succ_of_le (le_trans hjk hj_le)
      rw [injectRule_reverse_of_gt stop k m (by
          rw [List.length_take, List.length_ofFn, min_eq_left (show j + 1 ≤ n by omega)]
          omega),
        congrArg Fin.val (Fin.succAbove_of_le_castSucc k ⟨j, hjn⟩ hjk), hmap_take, List.take_take,
        min_eq_left (by omega), ← htake_x (by omega)]
      have hhist_k : m :: ((List.ofFn z).take k.val).reverse =
          ((List.ofFn x).take (k.val + 1)).reverse := by
        rw [htake_x le_rfl, List.drop_eq_nil_of_le hlen_tk.le, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      rw [hhist_k, hsi.1 k.val hk_lt_p]
      rfl
  refine ⟨i, ?_, fun j => (mul_le_mul_iff_right₀ hpos).mp (le_of_add_le_add_left (by
    simpa only [x, z, f, Function.comp_apply, Fin.insertNth_apply_succAbove] using
      hmax_p (k.succAbove j)))⟩
  rw [stopIndex_eq_some_iff (injectRule stop k m) i.val [] (List.ofFn y)
    (List.length_ofFn.symm ▸ i.isLt)]
  simp only [List.append_nil]
  exact ⟨fun j hj => (hval_eval j (lt_trans hj i.isLt) hj.le).trans
      (hsi.1 _ (Fin.strictMono_succAbove k hj)),
    (hval_eval i.val i.isLt le_rfl).trans hsi.2⟩

/-! ### Monotonicity of `gmValue n 0` -/

/-- **Monotonicity of optimal full-information win probability** via minimum-deletion coupling:
for every `n ≥ 1`, `gmValue (n + 1) 0 ≤ gmValue n 0`. -/
theorem gmValue_zero_succ_le {n : ℕ} (hn : 1 ≤ n) : gmValue (n + 1) 0 ≤ gmValue n 0 := by
  rw [← winProb_gmThresholdRule (n + 1)]
  set stop := gmThresholdRule (n + 1)
  have hmeas : MeasurableRule stop (n + 1) := measurableRule_gmThresholdRule (n + 1)
  set W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  have hWm : MeasurableSet W := measurableSet_wins hmeas
  -- Cover `[0, 1)^{n+1}` by the `n + 1` regions where coordinate `k` attains the minimum.
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun k =>
    (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) ∩ ⋂ j, {x | x k ≤ x j}
  refine ENNReal.toReal_le_of_le_ofReal (gmValue_nonneg n ⟨le_rfl, zero_le_one⟩) ?_
  refine ((measure_mono_ae ?_).trans
    (measure_iUnion_fintype_le _ fun k : Fin (n + 1) => W ∩ E k)).trans ?_
  · filter_upwards [ae_mem_Ioo_iidUniform (n + 1)] with x hx_oo hxW
    obtain ⟨k, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨k, hxW, fun j _ => Set.Ioo_subset_Ico_self (hx_oo j),
      Set.mem_iInter.mpr fun j => hmin j (Finset.mem_univ j)⟩
  refine (Finset.sum_le_sum fun k _ => (?_ : iidUniform (n + 1) (W ∩ E k) ≤
      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0))).trans_eq ?_
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    have hEm : MeasurableSet (E k) :=
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).inter
        (MeasurableSet.iInter fun j =>
          measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j))
    rw [iidUniform_succ_eq_prod k, Measure.prod_apply (e.symm.measurable (hWm.inter hEm))]
    refine (lintegral_mono_ae (g := fun m =>
        ENNReal.ofReal (1 - m) ^ n * ENNReal.ofReal (gmValue n 0)) ?_).trans_eq ?_
    · rw [unitUniform]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
      refine (measure_mono (t := {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} ∩
          Set.univ.pi fun _ : Fin n => Set.Ico m 1) ?_).trans ?_
      · rintro z ⟨hzW, hzIco, hzMin⟩
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply] at hzW hzIco hzMin
        exact ⟨hzW, fun j _ =>
          ⟨by simpa only [Set.mem_ofPred_eq, Fin.insertNth_apply_same,
                Fin.insertNth_apply_succAbove] using Set.mem_iInter.mp hzMin (k.succAbove j),
            by simpa only [Fin.insertNth_apply_succAbove] using (hzIco (k.succAbove j) trivial).2⟩⟩
      rw [iidUniform_inter_pi_Ico n hm {z | Wins stop (Fin.insertNth k m z)}
        ((e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hWm)]
      gcongr
      refine (measure_mono_ae ?_).trans (iidUniform_wins_le (measurableRule_injectRule hmeas k m))
      filter_upwards [ae_mem_Ioo_iidUniform n] with y hy hyw
      exact wins_injectRule_of_wins hn stop k hm.2 (fun j => (hy j).1) hyw
    rw [lintegral_mul_const _ (by fun_prop : Measurable fun m : ℝ => ENNReal.ofReal (1 - m) ^ n)]
    congr 1
    rw [unitUniform, setLIntegral_congr Ioo_ae_eq_Ico.symm,
      setLIntegral_congr_fun (g := fun m => ENNReal.ofReal ((1 - m) ^ n)) measurableSet_Ioo
        fun m hm => (ENNReal.ofReal_pow (sub_nonneg.mpr hm.2.le) n).symm,
      ← ofReal_intervalIntegral_eq_lintegral zero_le_one
        ((by fun_prop : Continuous fun m : ℝ => (1 - m) ^ n).intervalIntegrable 0 1)
        (fun y hy => pow_nonneg (sub_nonneg.mpr hy.2) n)]
    have h := integral_pow_mul_one_sub_pow 0 n
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      Nat.factorial_succ, Nat.cast_mul] at h
    rw [h, div_mul_eq_div_div_swap,
      div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero n))]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 1)),
      mul_one_div_cancel (Nat.cast_ne_zero (R := ℝ).mpr (Nat.succ_ne_zero n)),
      ENNReal.ofReal_one, one_mul]

/-- The optimal win probability `gmValue n 0` is antitone on `n ≥ 1`. -/
theorem gmValue_zero_antitoneOn : AntitoneOn (fun n : ℕ => gmValue n 0) (Set.Ici 1) :=
  antitoneOn_nat_Ici_of_succ_le fun _ hn => gmValue_zero_succ_le hn

end Cslib.Probability.OptimalStopping.FullInfoSecretary
