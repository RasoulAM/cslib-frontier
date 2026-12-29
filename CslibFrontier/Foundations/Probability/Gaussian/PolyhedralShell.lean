/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.MeasureTheory.Measure.Regular
import CslibFrontier.Foundations.Probability.Gaussian.Dilation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Disjointed
import Mathlib.Tactic.Linarith

/-!
# Gaussian boundary strips of polyhedra

Moving all unit supporting inequalities out by `ε` costs at most `7 d^(1/4) ε`
in Gaussian probability in positive dimension `d`. The number of inequalities is
arbitrary. This concerns the Gaussian side of the convex tests in
[O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014].

A compact subset of the strip has a finite subcover by strict violations.
For the resulting finite subsystem, normalize the nonzero normals.
For thresholds at most `R`, partition the strip by a maximizing constraint.
Translate each piece along its normal. The translated pieces are disjoint, and
short translations lose only a constant factor in mass. For thresholds greater
than `R`, a single dilation by `1 + ε/R` covers the enlarged polyhedron.
Balancing the two estimates gives the fourth root of the dimension.
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set
open scoped Pointwise RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (v : ι → E) (b : ι → ℝ) {ε t R : ℝ}

private def strip (ε t : ℝ) : Set E :=
  {x | ∀ i, ⟪v i, x⟫ ≤ b i + t + ε} ∩ {x | ∃ i, b i + t < ⟪v i, x⟫}

private def peak (ε : ℝ) (i : ι) : Set E :=
  strip v b ε 0 ∩ {x | ∀ j, ⟪v j, x⟫ - b j ≤ ⟪v i, x⟫ - b i}

private theorem peak_move {x : E} {i : ι} (h : x ∈ peak v b ε i)
    (hv : ∀ i, ‖v i‖ = 1) (ht : 0 ≤ t) :
    t • v i + x ∈ strip v b ε t := by
  constructor
  · intro j
    rw [inner_add_right, real_inner_smul_right]
    have hij : ⟪v j, v i⟫ ≤ 1 := by simpa [hv] using real_inner_le_norm (v j) (v i)
    linarith [h.1.1 j, mul_le_mul_of_nonneg_left hij ht]
  · obtain ⟨j, hj⟩ := h.1.2
    refine ⟨i, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    linarith [h.2 j]

private theorem peak_move_inj {x y : E} {i j : ι} (hx : x ∈ peak v b ε i)
    (hy : y ∈ peak v b ε j) (ht : 0 ≤ t) (he : t • v i + x = t • v j + y) :
    x = y := by
  have hp : 0 ≤ ⟪v i - v j, x - y⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [hx.2 j, hy.2 i]
  have hxy : x - y = -(t • (v i - v j)) := by
    rw [smul_sub, neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)
  have hq : ‖x - y‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, hxy, inner_neg_left, real_inner_smul_left, ← hxy]
    exact neg_nonpos.mpr (mul_nonneg ht hp)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_band (c : ι → ℝ) :
    MeasurableSet ({x | ∀ i, ⟪v i, x⟫ ≤ c i} ∩ {x | ∃ i, b i < ⟪v i, x⟫}) := by
  rw [Set.ofPred_forall, Set.ofPred_exists]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).measurableSet.inter
    (isOpen_iUnion fun i => isOpen_lt continuous_const (by fun_prop)).measurableSet

private theorem measurableSet_strip (ε t : ℝ) : MeasurableSet (strip v b ε t) :=
  measurableSet_band v (fun i => b i + t) (fun i => b i + t + ε)

private theorem peak_partition [Fintype ι] (ε : ℝ) :
    ∃ A : Fin (Fintype.card ι) → Set E,
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      (∀ i, A i ⊆ peak v b ε ((Fintype.equivFin ι).symm i)) ∧
      strip v b ε 0 = ⋃ i, A i := by
  let e := (Fintype.equivFin ι).symm
  let B (i) := peak v b ε (e i)
  have hm (i) : MeasurableSet (B i) := by
    apply (measurableSet_strip v b ε 0).inter
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  refine ⟨disjointed B, fun i => ?_, disjoint_disjointed B, disjointed_subset B, ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm j).compl)
  rw [iUnion_disjointed]
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ => inter_subset_left)
  obtain ⟨i, _⟩ := hx.2
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => ⟪v j, x⟫ - b j)
    ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, rfl⟩ := e.surjective j
  exact mem_iUnion.mpr ⟨k, hx, fun l => hj l (Finset.mem_univ _)⟩

variable [FiniteDimensional ℝ E]

private theorem translate_strip [Finite ι] (hv : ∀ i, ‖v i‖ = 1) (hb : ∀ i, b i ≤ R)
    (hR : 1 ≤ R) (hε : ε ≤ 1 / (2 * R)) (ht : 0 ≤ t) (ht' : t ≤ 1 / (2 * R)) :
    (stdGaussian E).real (strip v b ε 0) ≤ 3 * (stdGaussian E).real (strip v b ε t) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨A, hm, hd, hp, he⟩ := peak_partition v b ε
  let e := (Fintype.equivFin ι).symm
  let B (i) := (t • v (e i) + ·) '' A i
  have hB (i) : MeasurableSet (B i) :=
    (MeasurableEquiv.addLeft (t • v (e i))).measurableEmbedding.measurableSet_image.mpr (hm i)
  have hdB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h := peak_move_inj v b (hp j hy) (hp i hx) ht hyx
    exact Set.disjoint_left.mp (hd hij) hx (h ▸ hy)
  have hsub : ⋃ i, B i ⊆ strip v b ε t := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact peak_move v b (hp i hx) hv ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num))
  rw [he, measureReal_iUnion_fintype hd hm, measureReal_iUnion_fintype hdB hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (measureReal_stdGaussian_le_exp_mul_image_add (t • v (e i))
    (s := A i) (R := 1) ?_) (mul_le_mul_of_nonneg_right exp_one_lt_three.le measureReal_nonneg)
  intro x hx
  have hR' : 0 < 2 * R := by linarith
  have h₁ := (le_div_iff₀ hR').mp ht'
  have h₂ : 1 / (2 * R) ≤ 1 / 2 := by rw [div_le_div_iff₀ hR' (by norm_num)]; linarith
  have h₃ : ⟪v (e i), x⟫ ≤ R + 1 / 2 := by
    linarith [(hp i hx).1.1 (e i), hb (e i)]
  rw [real_inner_smul_left, norm_smul, hv, mul_one, Real.norm_of_nonneg ht]
  nlinarith [mul_le_mul_of_nonneg_left h₃ ht, mul_le_mul_of_nonneg_left (ht'.trans h₂) ht]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem strip_disjoint (hε : 0 ≤ ε) (j k : ℕ) (hjk : j < k) :
    Disjoint (strip v b ε (j * ε)) (strip v b ε (k * ε)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi⟩ := hy.2
  have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  linarith [hx.1 i, mul_le_mul_of_nonneg_right hj hε]

private theorem strip_low [Finite ι] (hv : ∀ i, ‖v i‖ = 1) (hb : ∀ i, b i ≤ R)
    (hR : 1 ≤ R) (hε : 0 < ε) :
    (stdGaussian E).real (strip v b ε 0) ≤ 6 * R * ε := by
  have hR₀ : 0 < R := by linarith
  by_cases h : ε ≤ 1 / (2 * R)
  · let N := ⌈1 / (2 * R * ε)⌉₊
    let A (j : ℕ) := strip v b ε (j * ε)
    have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint A := by
      intro j _ k _ hjk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact strip_disjoint v b hε.le j k hlt
      · exact (strip_disjoint v b hε.le k j hgt).symm
    have hN : 1 ≤ N * (2 * R * ε) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    have hsum : (N : ℝ) * (stdGaussian E).real (strip v b ε 0) ≤ 3 := by
      calc
        _ = ∑ _j ∈ Finset.range N, (stdGaussian E).real (strip v b ε 0) := by simp
        _ ≤ ∑ j ∈ Finset.range N, 3 * (stdGaussian E).real (A j) := by
          refine Finset.sum_le_sum fun j hj => translate_strip v b hv hb hR h (by positivity) ?_
          have hj' := (lt_div_iff₀ (by positivity : 0 < 2 * R * ε)).mp
            (Nat.lt_ceil.mp (show j < ⌈1 / (2 * R * ε)⌉₊ from Finset.mem_range.mp hj))
          rw [le_div_iff₀ (by positivity)]
          linarith
        _ ≤ 3 := by
          rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd (fun _ _ =>
            measurableSet_strip v b _ _)]
          exact mul_le_of_le_one_right (by norm_num) measureReal_le_one
    have hn : 0 < (N : ℝ) := by
      exact_mod_cast (Nat.ceil_pos.mpr (by positivity : 0 < 1 / (2 * R * ε)))
    apply le_of_mul_le_mul_left _ hn
    linarith
  · have h₁ := (div_lt_iff₀ (by positivity : 0 < 2 * R)).mp (not_le.mp h)
    exact measureReal_le_one.trans (by linarith)

private theorem strip_high (hb : ∀ i, R < b i) (hR : 0 < R) (hε : 0 < ε) :
    (stdGaussian E).real (strip v b ε 0) ≤ √(finrank ℝ E) * (ε / R) := by
  let P := {x | ∀ i, ⟪v i, x⟫ ≤ b i}
  let a := 1 + ε / R
  have ha : 0 < a := by unfold a; positivity
  have hm : MeasurableSet P := by
    unfold P
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).measurableSet
  have hin {x : E} (hx : ∀ i, ⟪v i, x⟫ ≤ b i + ε) : x ∈ a • P := by
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    intro i
    rw [real_inner_smul_right, inv_mul_le_iff₀ ha]
    unfold a
    have h := mul_le_mul_of_nonneg_left (hb i).le (div_pos hε hR).le
    rw [div_mul_cancel₀ _ hR.ne'] at h
    linarith [hx i]
  have hs : P ⊆ a • P := fun x hx => hin fun i => (hx i).trans (by linarith)
  have ht : strip v b ε 0 ⊆ (a • P) \ P := by
    intro x hx
    obtain ⟨i, hi⟩ := hx.2
    exact ⟨hin (by simpa using hx.1), fun h => by linarith [h i]⟩
  refine (measureReal_mono ht).trans ?_
  rw [measureReal_sdiff hs hm]
  refine (le_abs_self _).trans ((abs_measureReal_stdGaussian_smul_sub_le a P).trans_eq ?_)
  rw [show a - 1 = ε / R by unfold a; ring, abs_of_pos (div_pos hε hR)]

private theorem finite_strip [Finite ι]
    (hv : ∀ i, ‖v i‖ = 1) (hε : 0 ≤ ε) :
    (stdGaussian E).real {x | (∀ i, ⟪v i, x⟫ ≤ b i + ε) ∧ ∃ i, b i < ⟪v i, x⟫} ≤
      7 * √(√(finrank ℝ E)) * ε := by
  rcases hε.eq_or_lt with rfl | hε
  · have he : {x | (∀ i, ⟪v i, x⟫ ≤ b i + 0) ∧ ∃ i, b i < ⟪v i, x⟫} = ∅ := by
      ext x
      simp only [Set.mem_ofPred, add_zero, notMem_empty, iff_false]
      rintro ⟨hx, i, hi⟩
      exact not_lt.mpr (hx i) hi
    rw [he]
    simp
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp only [IsEmpty.forall_iff, IsEmpty.exists_iff, and_false, ofPred_false, measureReal_empty]
    positivity
  | inr h =>
    obtain ⟨i⟩ := h
    have : Nontrivial E := ⟨v i, 0, by intro he; simpa [he] using hv i⟩
    let r := √(√(finrank ℝ E))
    have hR : 1 ≤ r := by
      have hd : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
      exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hd)
    have hr : 0 < r := by linarith
    let I := {j // b j ≤ r}
    let J := {j // r < b j}
    have hlo := strip_low (fun j : I => v j) (fun j => b j) (fun j => hv j)
      (fun j => j.property) hR hε
    have hhi := strip_high (fun j : J => v j) (fun j => b j) (fun j => j.property) hr hε
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hlo hhi).trans ?_))
    · rintro x ⟨hx, j, hj⟩
      rcases le_or_gt (b j) r with hl | hh
      · exact Or.inl ⟨fun k => by simpa using hx k, ⟨⟨j, hl⟩, by simpa using hj⟩⟩
      · exact Or.inr ⟨fun k => by simpa using hx k, ⟨⟨j, hh⟩, by simpa using hj⟩⟩
    · change 6 * r * ε + √(finrank ℝ E) * (ε / r) ≤ 7 * r * ε
      have he : r ^ 2 = √(finrank ℝ E) := sq_sqrt (sqrt_nonneg _)
      rw [← he]
      exact le_of_eq (by field_simp; ring)

/-- Increasing the thresholds of any family of closed halfspaces by geometric
width `ε` costs at most `7 d^(1/4) ε` in standard Gaussian mass. No finiteness
or normalization of the family is needed. -/
theorem measureReal_stdGaussian_halfspace_strip_le (hε : 0 ≤ ε) :
    (stdGaussian E).real {x | (∀ i, ⟪v i, x⟫ ≤ b i + ‖v i‖ * ε) ∧ ∃ i, b i < ⟪v i, x⟫} ≤
      7 * √(√(finrank ℝ E)) * ε := by
  by_contra! h
  obtain ⟨K, hK, hc, hl⟩ := MeasureTheory.exists_isCompact_lt_measureReal
    (measurableSet_band v b (fun i => b i + ‖v i‖ * ε)) h
  let I := {i // 0 < ‖v i‖}
  let U (i : I) := {x | b i < ⟪v i, x⟫}
  have hcov : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨j, hj⟩ := (hK hx).2
    have hpos : 0 < ‖v j‖ := by
      by_contra! hn
      exact hj.not_ge (((hK hx).1 j).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn hε)))
    exact mem_iUnion.mpr ⟨⟨j, hpos⟩, hj⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U
    (fun i => isOpen_lt continuous_const (by fun_prop)) hcov
  let w (j : t) := ‖v j.val‖⁻¹ • v j.val
  let c (j : t) := ‖v j.val‖⁻¹ * b j.val
  have hw (j : t) : ‖w j‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ j.val.property.ne'
  refine hl.not_ge ((measureReal_mono ?_).trans (finite_strip w c hw hε))
  intro x hx
  constructor
  · intro j
    unfold w c
    rw [real_inner_smul_left, inv_mul_le_iff₀ j.val.property, mul_add,
      mul_inv_cancel_left₀ j.val.property.ne']
    exact (hK hx).1 j.val
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    refine ⟨⟨i, hi⟩, ?_⟩
    unfold w c
    rw [real_inner_smul_left]
    exact mul_lt_mul_of_pos_left hxi (inv_pos.mpr i.property)

end Cslib.ForMathlib.ProbabilityTheory
