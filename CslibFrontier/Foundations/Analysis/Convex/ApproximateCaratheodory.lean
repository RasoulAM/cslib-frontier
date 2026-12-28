/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ℓ_∞` Approximate Carathéodory Theorem and Tightness Lower Bounds

When `S ⊆ (ι → ℝ)` lies in the unit `ℓ_∞` ball (`∀ y ∈ S, ‖y‖ ≤ 1`), the `ℓ_∞` approximate
Carathéodory theorem reduces the support size needed to approximate a point in `convexHull ℝ S`
from linear to logarithmic in the ambient dimension `|ι|`: for every `x ∈ convexHull ℝ S` and
`δ > 0`, a uniform average of `k = ⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1` points from `S`
approximates `x` within `δ` in `ℓ_∞` norm (`approx_caratheodory_linf_uniform`,
`approx_caratheodory_linf`). The proof extracts a finite convex representation of `x`, draws `k`
independent samples from the induced distribution (Maurey's empirical method), and applies
Hoeffding's inequality together with a union bound over the `|ι|` coordinates.

In [Barman2015] (arXiv:1406.2296v3, Section 3, Theorem 3, p. 10), the `ℓ_∞` theorem is stated with
an `O(log n / ε²)` support bound where `n = |X|`, while its proof applies Hoeffding's inequality
componentwise and takes a union bound over the `d` coordinates, which actually yields
`O(log d / ε²)`. Here `approx_caratheodory_linf` formalizes the corrected dimension-dependent
statement for arbitrary (not necessarily finite) `S ⊆ (ι → ℝ)`.

Two complementary self-contained lower bounds witness tightness of both parameters in the `ℓ_∞`
bound:
* `signCube_approx_caratheodory_lower_bound`: on a sign-cube family of `m` vectors in
  `{-1, 1}^(2^m)`, any `δ`-approximation to the barycenter uses support size `t.card` satisfying
  `2 * (1 - t.card / m) ≤ δ`. In particular, for any `δ < 2`, `t.card ≥ (1 - δ / 2) * m = Ω(|S|)`,
  refuting a literal `O(log |S| / δ²)` bound and showing that the logarithmic factor must depend on
  the ambient dimension `d = 2^m` (`log d = m log 2`).
* `walsh_approx_caratheodory_lower_bound`: on the `n = 2^r` Walsh–Hadamard vectors in
  `{-1, 1}^n` (where `|S| = n`), any `δ`-approximation to the barycenter satisfies
  `1 / t.card - 1 / n ≤ δ²`, showing via Parseval's identity for the Hadamard transform that
  `Ω(1 / δ²)` support size is necessary.

## Main results

* `Cslib.Convex.approx_caratheodory_linf_uniform`: uniform-average `ℓ_∞` approximate
  Carathéodory theorem under the Hoeffding threshold `2 * |ι| * exp (-(k * δ²) / 2) < 1`.
* `Cslib.Convex.approx_caratheodory_linf`: explicit `⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1`
  sparsity bound for `ℓ_∞` approximate Carathéodory.
* `Cslib.Convex.signCube_approx_caratheodory_lower_bound`: ambient-dimension `Ω(log |ι|)`
  necessity, refuting an `O(log |S| / δ²)` bound.
* `Cslib.Convex.walsh_approx_caratheodory_lower_bound`: quadratic `Ω(1 / δ²)` necessity.

## References

* [S. Barman, *Approximating Nash equilibria and dense bipartite subgraphs via an approximate
  version of Carathéodory's theorem*][Barman2015], arXiv:1406.2296v3, Section 3, Theorem 3 (p. 10)
-/

public section

namespace Cslib.Convex

open Finset

private theorem uniform_average_mem_convexHull {α E : Type*} [Fintype α] [Nonempty α]
    [AddCommGroup E] [Module ℝ E] {v : α → E} {S : Set E} (hv : ∀ a, v a ∈ S) :
    (Fintype.card α : ℝ)⁻¹ • ∑ a : α, v a ∈ convexHull ℝ S := by
  have hmem : ∑ a : α, ((Fintype.card α : ℝ)⁻¹ • v a) ∈ convexHull ℝ S := by
    refine (convex_convexHull ℝ S).sum_mem (fun _ _ => by positivity) ?_
      (fun a _ => subset_convexHull ℝ S (hv a))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rwa [← Finset.smul_sum] at hmem

/-! ### `ℓ_∞` Approximate Carathéodory theorem -/

/-- Uniform-average `ℓ_∞` approximate Carathéodory theorem on `ι → ℝ`
([Barman2015], arXiv:1406.2296v3, Section 3, Theorem 3, p. 10, with the corrected dependence on
the ambient dimension `|ι|` rather than `|S|`): if every `y ∈ S` satisfies `‖y‖ ≤ 1`,
`x ∈ convexHull ℝ S`, `δ > 0`, and `k > 0` satisfies `2 * |ι| * exp (-(k * δ²) / 2) < 1`, then
some `k`-tuple in `S` has uniform average in `convexHull ℝ S` within `ℓ_∞` distance `δ` of `x`. -/
theorem approx_caratheodory_linf_uniform {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ‖y‖ ≤ 1)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ S)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k)
    (hbound : 2 * (Fintype.card ι : ℝ) * Real.exp (-(k * δ ^ 2) / 2) < 1) :
    ∃ y : Fin k → (ι → ℝ), (∀ j, y j ∈ S) ∧
      ((k : ℝ)⁻¹ • ∑ j, y j) ∈ convexHull ℝ S ∧
      ‖x - (k : ℝ)⁻¹ • ∑ j, y j‖ ≤ δ := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htS, hxt⟩ := hx
  rw [Finset.convexHull_eq] at hxt
  obtain ⟨w, hw₀, hw₁, hcm⟩ := hxt
  rw [t.centerMass_eq_of_sum_1 id hw₁] at hcm
  have hp_sum : ∑ v : t, ENNReal.ofReal (w v.val) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hw₀ v.val v.property),
      Finset.sum_coe_sort t w, hw₁, ENNReal.ofReal_one]
  let p : PMF t := PMF.ofFintype (fun v : t => ENNReal.ofReal (w v.val)) hp_sum
  have hmean (i : ι) : ∑ v : t, (p v).toReal * v.val i = x i := by
    calc ∑ v : t, (p v).toReal * v.val i
        = ∑ v : t, w v.val * v.val i := Finset.sum_congr rfl fun v _ => by
          simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₀ v.val v.property)]
      _ = ∑ v ∈ t, w v * v i := Finset.sum_coe_sort t (fun v => w v * v i)
      _ = (∑ v ∈ t, w v • v) i := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = x i := congrFun hcm i
  have hval (i : ι) (v : t) : |v.val i| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v.val i).trans (hS v.val (htS v.property))
  obtain ⟨ω, hgood⟩ := Cslib.Probability.PMF.exists_samples_close hk p
    (fun i v => v.val i) hval hδ.le hbound
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun j => (ω j).val, fun j => htS (ω j).property, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      uniform_average_mem_convexHull (v := fun j : Fin k => (ω j).val) fun j => htS (ω j).property
  · rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro i
    have hlt : |(∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i| < δ :=
      by simpa only [hmean] using hgood i
    have hcoord : (x - (k : ℝ)⁻¹ • ∑ j : Fin k, (ω j).val) i =
        -((∑ j : Fin k, (ω j).val i) / (k : ℝ) - x i) := by
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      ring
    rw [Real.norm_eq_abs, hcoord, abs_neg]
    exact hlt.le

/-- Explicit `ℓ_∞` approximate Carathéodory theorem on `ι → ℝ`
([Barman2015], arXiv:1406.2296v3, Section 3, Theorem 3, p. 10, corrected to depend on `|ι|` rather
than `|S|`): for `S` inside the unit `ℓ_∞` ball, `x ∈ convexHull ℝ S`, and `δ > 0`, there is a
finite subset `t ⊆ S` of cardinality at most `⌊2 * log (2 * max |ι| 1) / δ²⌋₊ + 1` and
`x' ∈ convexHull ℝ t` with `‖x - x'‖ ≤ δ`. -/
theorem approx_caratheodory_linf {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ‖y‖ ≤ 1)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ S)
    {δ : ℝ} (hδ : 0 < δ) :
    let k := ⌊2 * Real.log (2 * (max (Fintype.card ι) 1 : ℕ)) / δ ^ 2⌋₊ + 1
    ∃ (t : Finset (ι → ℝ)) (x' : ι → ℝ),
      (t : Set (ι → ℝ)) ⊆ S ∧ t.card ≤ k ∧
      x' ∈ convexHull ℝ (t : Set (ι → ℝ)) ∧
      ‖x - x'‖ ≤ δ := by
  classical
  intro k
  have hk_pos : 0 < k := Nat.succ_pos _
  have hbound : 2 * (Fintype.card ι : ℝ) * Real.exp (-(k * δ ^ 2) / 2) < 1 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
    · simp [h0]
    · set n := Fintype.card ι
      have hmax : (max n 1 : ℕ) = n := max_eq_left hn
      have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hk_gt : 2 * Real.log (2 * (n : ℝ)) / δ ^ 2 < (k : ℝ) := by
        simpa only [k, n, hmax, Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (2 * Real.log (2 * (n : ℝ)) / δ ^ 2)
      have hexp_lt : Real.exp (-(k * δ ^ 2) / 2) < (2 * (n : ℝ))⁻¹ := by
        have h1 : Real.log (2 * (n : ℝ)) < (k : ℝ) * δ ^ 2 / 2 := by
          have hmul := mul_lt_mul_of_pos_right hk_gt (by positivity : (0 : ℝ) < δ ^ 2 / 2)
          have hsimp : 2 * Real.log (2 * (n : ℝ)) / δ ^ 2 * (δ ^ 2 / 2) =
              Real.log (2 * (n : ℝ)) := by
            field_simp
          linarith
        calc Real.exp (-(k * δ ^ 2) / 2)
            < Real.exp (-Real.log (2 * (n : ℝ))) := Real.exp_lt_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (2 * (n : ℝ))))⁻¹ := Real.exp_neg _
          _ = (2 * (n : ℝ))⁻¹ := by rw [Real.exp_log h2n]
      calc 2 * (n : ℝ) * Real.exp (-(k * δ ^ 2) / 2)
          < 2 * (n : ℝ) * (2 * (n : ℝ))⁻¹ := mul_lt_mul_of_pos_left hexp_lt h2n
        _ = 1 := mul_inv_cancel₀ h2n.ne'
  obtain ⟨y, hyS, _, hdist⟩ := approx_caratheodory_linf_uniform hS hx hδ hk_pos hbound
  let t : Finset (ι → ℝ) := Finset.univ.image y
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  refine ⟨t, (k : ℝ)⁻¹ • ∑ j, y j, ?_, ?_, ?_, hdist⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hyS j
  · exact Finset.card_image_le.trans_eq (Fintype.card_fin k)
  · simpa only [Fintype.card_fin] using
      uniform_average_mem_convexHull (v := y) fun j =>
        Finset.mem_coe.mpr (Finset.mem_image_of_mem y (Finset.mem_univ j))

/-! ### Tightness lower bounds for `ℓ_∞` approximate Carathéodory -/

/-- Pull back a point `x' ∈ convexHull ℝ t` along an injective family `v : α → (ι → ℝ)` whose
image contains `t`, obtaining an index subset `I` of cardinality `t.card` and weights `μ`
supported on `I` summing to `1` that represent `x'` coordinatewise. -/
private theorem exists_pullback_weights {α ι : Type*} [Fintype α] [DecidableEq (ι → ℝ)]
    {v : α → (ι → ℝ)} (hv : Function.Injective v)
    {t : Finset (ι → ℝ)} {x' : ι → ℝ}
    (htS : (t : Set (ι → ℝ)) ⊆ (Finset.univ.image v : Set (ι → ℝ)))
    (hx't : x' ∈ convexHull ℝ (t : Set (ι → ℝ))) :
    ∃ (I : Finset α) (μ : α → ℝ),
      I.card = t.card ∧ I.Nonempty ∧
      (∀ a ∉ I, μ a = 0) ∧ ∑ a ∈ I, μ a = 1 ∧
      ∀ idx, x' idx = ∑ a, μ a * v a idx := by
  classical
  rw [Finset.convexHull_eq] at hx't
  obtain ⟨w, _, hw₁, hcm⟩ := hx't
  rw [t.centerMass_eq_of_sum_1 id hw₁] at hcm
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw₁
  let I : Finset α := Finset.univ.filter fun a => v a ∈ t
  have hI_image : I.image v = t := by
    ext y
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hya⟩ => hya ▸ ha, fun hy => by
      rcases Finset.mem_image.mp (htS hy) with ⟨a, _, rfl⟩
      exact ⟨a, hy, rfl⟩⟩
  have hIcard : I.card = t.card := by
    rw [← hI_image, Finset.card_image_of_injective _ hv]
  let μ : α → ℝ := fun a => if a ∈ I then w (v a) else 0
  have hμ_sum : ∑ a ∈ I, μ a = 1 := by
    have h1 : ∑ a ∈ I, μ a = ∑ a ∈ I, w (v a) :=
      Finset.sum_congr rfl fun a ha => ite_eq_left ha
    rw [h1, ← Finset.sum_image (f := w) (fun a _ b _ hab => hv hab), hI_image, hw₁]
  refine ⟨I, μ, hIcard, Finset.card_pos.mp (hIcard.symm ▸ ht_ne.card_pos),
    fun a ha => ite_eq_right ha, hμ_sum, fun idx => ?_⟩
  have h1 : x' idx = ∑ y ∈ t, w y * y idx := by
    rw [← hcm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq]
  rw [h1, ← hI_image, Finset.sum_image (fun a _ b _ hab => hv hab)]
  symm
  rw [← Finset.sum_add_sum_compl I]
  have hzero : ∑ a ∈ Iᶜ, μ a * v a idx = 0 :=
    Finset.sum_eq_zero fun a ha => by
      simp only [μ, ite_eq_right (Finset.mem_compl.mp ha), zero_mul]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a ha => by simp only [μ, ite_eq_left ha]

private noncomputable def signEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def signVec (m : ℕ) (i : Fin m) : Fin (2 ^ m) → ℝ :=
  fun idx => if signEquiv m idx i then 1 else -1

private theorem signVec_injective (m : ℕ) : Function.Injective (signVec m) := by
  intro i j hij
  by_contra hne
  let σ : Fin m → Bool := fun k => decide (k = i)
  have hval := congrFun hij ((signEquiv m).symm σ)
  simp only [signVec, Equiv.apply_symm_apply, σ, decide_true, ↓reduceIte,
    decide_eq_false (Ne.symm hne)] at hval
  norm_num at hval

private theorem norm_signVec_le_one (m : ℕ) (i : Fin m) : ‖signVec m i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro idx
  simp only [signVec, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- Sign-cube lower bound for `ℓ_∞` approximate Carathéodory: for every `m > 0`, there is an
`m`-element subset `S ⊆ {-1, 1}^(2^m)` and `x ∈ convexHull ℝ S` such that any `δ`-approximation
supported on `t ⊆ S` satisfies `2 * (1 - t.card / m) ≤ δ`. In particular, for fixed `δ < 2` the
support size must grow linearly in `m = |S| = log₂ |ι|`, showing that the logarithmic factor in
`approx_caratheodory_linf` must depend on the ambient dimension rather than on `|S|`. -/
theorem signCube_approx_caratheodory_lower_bound {m : ℕ} (hm : 0 < m) :
    ∃ (S : Finset (Fin (2 ^ m) → ℝ)) (x : Fin (2 ^ m) → ℝ),
      S.card = m ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ m) → ℝ)) ∧
      ∀ (t : Finset (Fin (2 ^ m) → ℝ)) (x' : Fin (2 ^ m) → ℝ) (δ : ℝ),
        (t : Set (Fin (2 ^ m) → ℝ)) ⊆ (S : Set (Fin (2 ^ m) → ℝ)) →
        x' ∈ convexHull ℝ (t : Set (Fin (2 ^ m) → ℝ)) →
        ‖x - x'‖ ≤ δ →
        2 * (1 - (t.card : ℝ) / (m : ℝ)) ≤ δ := by
  classical
  let S : Finset (Fin (2 ^ m) → ℝ) := Finset.univ.image (signVec m)
  let x : Fin (2 ^ m) → ℝ := (m : ℝ)⁻¹ • ∑ i : Fin m, signVec m i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨S, x, ?_, ?_, ?_, fun t x' δ htS hx't hdist => ?_⟩
  · rw [Finset.card_image_of_injective _ (signVec_injective m), Finset.card_univ, Fintype.card_fin]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact norm_signVec_le_one m i
  · simpa only [x, Fintype.card_fin] using
      uniform_average_mem_convexHull (v := signVec m) fun i =>
        Finset.mem_coe.mpr (Finset.mem_image_of_mem (signVec m) (Finset.mem_univ i))
  · obtain ⟨I, μ, hIcard, _, hμ_zero, hμ_sum, hx'_eq⟩ :=
      exists_pullback_weights (signVec_injective m) htS hx't
    let σ : Fin m → Bool := fun i => decide ((m : ℝ)⁻¹ ≤ μ i)
    let idx : Fin (2 ^ m) := (signEquiv m).symm σ
    have hdiff : (x' - x) idx = ∑ i : Fin m, |μ i - (m : ℝ)⁻¹| := by
      have hx_idx : x idx = ∑ i : Fin m, (m : ℝ)⁻¹ * signVec m i idx := by
        simp only [x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [Pi.sub_apply, hx'_eq idx, hx_idx, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_mul]
      simp only [signVec, idx, Equiv.apply_symm_apply, σ]
      by_cases h : (m : ℝ)⁻¹ ≤ μ i
      · rw [ite_eq_left (decide_eq_true h), mul_one, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [ite_eq_right (by simp [h]), mul_neg_one, abs_of_neg (sub_neg.mpr (not_le.mp h))]
    have hlower : 2 * (1 - (I.card : ℝ) / (m : ℝ)) ≤ ∑ i : Fin m, |μ i - (m : ℝ)⁻¹| := by
      rw [← Finset.sum_add_sum_compl I]
      have hI_part : 1 - (I.card : ℝ) / (m : ℝ) ≤ ∑ i ∈ I, |μ i - (m : ℝ)⁻¹| :=
        calc 1 - (I.card : ℝ) / (m : ℝ)
            = ∑ i ∈ I, (μ i - (m : ℝ)⁻¹) := by
              rw [Finset.sum_sub_distrib, hμ_sum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ ∑ i ∈ I, |μ i - (m : ℝ)⁻¹| := Finset.sum_le_sum fun i _ => le_abs_self _
      have hIc_part : 1 - (I.card : ℝ) / (m : ℝ) ≤ ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹| := by
        have heq : ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹| = (Iᶜ.card : ℝ) * (m : ℝ)⁻¹ :=
          calc ∑ i ∈ Iᶜ, |μ i - (m : ℝ)⁻¹|
              = ∑ _i ∈ Iᶜ, (m : ℝ)⁻¹ := Finset.sum_congr rfl fun i hi => by
                rw [hμ_zero i (Finset.mem_compl.mp hi), zero_sub, abs_neg,
                  abs_of_pos (inv_pos.mpr hmR)]
            _ = (Iᶜ.card : ℝ) * (m : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [heq, Finset.card_compl, Fintype.card_fin,
          Nat.cast_sub ((Finset.card_le_univ I).trans_eq (Fintype.card_fin m)),
          sub_mul, mul_inv_cancel₀ hmR.ne', div_eq_mul_inv]
      linarith
    have hnorm_ge : (x' - x) idx ≤ δ := by
      have h1 : ‖(x - x') idx‖ ≤ ‖x - x'‖ := norm_le_pi_norm (x - x') idx
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at h1
      have hnn : 0 ≤ (x' - x) idx := hdiff ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [← abs_of_nonneg hnn]
      exact h1.trans hdist
    rw [← hIcard]
    linarith

private noncomputable def walshVec (r : ℕ) (a : Fin r → Bool) : Fin (2 ^ r) → ℝ :=
  fun idx => Cslib.BitString.signVal (a ⬝ᵥ signEquiv r idx)

private theorem norm_walshVec_le_one (r : ℕ) (a : Fin r → Bool) : ‖walshVec r a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro idx
  simp only [walshVec, Real.norm_eq_abs, Cslib.BitString.abs_signVal, le_refl]

private theorem walshVec_injective (r : ℕ) : Function.Injective (walshVec r) := by
  intro a a' h
  have horth := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct a a'
  have hself := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct a a
  have hfun : ∀ b : Fin r → Bool,
      Cslib.BitString.signVal (a ⬝ᵥ b) = Cslib.BitString.signVal (a' ⬝ᵥ b) := fun b => by
    have := congrFun h ((signEquiv r).symm b)
    simpa only [walshVec, Equiv.apply_symm_apply] using this
  simp_rw [← hfun] at horth
  rw [hself] at horth
  by_contra hne
  simp only [↓reduceIte, hne] at horth
  exact (pow_pos (by norm_num : (0 : ℝ) < 2) (Fintype.card (Fin r))).ne' horth

/-- Walsh–Hadamard `Ω(1 / δ²)` lower bound for `ℓ_∞` approximate Carathéodory: for every `r : ℕ`
with `n = 2^r`, there is an `n`-element subset `S ⊆ {-1, 1}^n` and `x ∈ convexHull ℝ S` such that
any `δ`-approximation supported on `t ⊆ S` satisfies `0 < t.card` and `1 / t.card - 1 / n ≤ δ²`. -/
theorem walsh_approx_caratheodory_lower_bound (r : ℕ) :
    ∃ (S : Finset (Fin (2 ^ r) → ℝ)) (x : Fin (2 ^ r) → ℝ),
      S.card = 2 ^ r ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ r) → ℝ)) ∧
      ∀ (t : Finset (Fin (2 ^ r) → ℝ)) (x' : Fin (2 ^ r) → ℝ) (δ : ℝ),
        (t : Set (Fin (2 ^ r) → ℝ)) ⊆ (S : Set (Fin (2 ^ r) → ℝ)) →
        x' ∈ convexHull ℝ (t : Set (Fin (2 ^ r) → ℝ)) →
        ‖x - x'‖ ≤ δ →
        0 < t.card ∧ (t.card : ℝ)⁻¹ - ((2 ^ r : ℕ) : ℝ)⁻¹ ≤ δ ^ 2 := by
  classical
  let n : ℕ := 2 ^ r
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (pow_pos (by norm_num) r)
  have hcard_bool : Fintype.card (Fin r → Bool) = n := by simp [n]
  let S : Finset (Fin n → ℝ) := Finset.univ.image (walshVec r)
  let x : Fin n → ℝ := (n : ℝ)⁻¹ • ∑ a : Fin r → Bool, walshVec r a
  refine ⟨S, x, ?_, ?_, ?_, fun t x' δ htS hx't hdist => ?_⟩
  · rw [Finset.card_image_of_injective _ (walshVec_injective r), Finset.card_univ, hcard_bool]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    exact norm_walshVec_le_one r a
  · simpa only [x, hcard_bool] using
      uniform_average_mem_convexHull (v := walshVec r) fun a =>
        Finset.mem_coe.mpr (Finset.mem_image_of_mem (walshVec r) (Finset.mem_univ a))
  · obtain ⟨I, μ, hIcard, hI_ne, hμ_zero, hμ_sum_I, hx'_eq⟩ :=
      exists_pullback_weights (walshVec_injective r) htS hx't
    have hμ_sum_all : ∑ a : Fin r → Bool, μ a = 1 := by
      rw [← Finset.sum_add_sum_compl I,
        Finset.sum_eq_zero fun a ha => hμ_zero a (Finset.mem_compl.mp ha), add_zero, hμ_sum_I]
    have hμ_sq_all : ∑ a : Fin r → Bool, μ a ^ 2 = ∑ a ∈ I, μ a ^ 2 := by
      have hzero : ∑ a ∈ Iᶜ, μ a ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hμ_zero a (Finset.mem_compl.mp ha), sq, mul_zero]
      rw [← Finset.sum_add_sum_compl I, hzero, add_zero]
    let c : (Fin r → Bool) → ℝ := fun a => μ a - (n : ℝ)⁻¹
    have hdiff_coord : ∀ idx, (x' - x) idx = ∑ a : Fin r → Bool, c a * walshVec r a idx :=
      fun idx => by
        sum_ring [Pi.sub_apply, hx'_eq idx, x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, c]
    have hparseval : ∑ idx : Fin n, (x' - x) idx ^ 2 = (n : ℝ) * ∑ a : Fin r → Bool, c a ^ 2 := by
      have hsum : ∑ idx : Fin n, (x' - x) idx ^ 2 =
          ∑ b : Fin r → Bool,
            (∑ a : Fin r → Bool, c a * Cslib.BitString.signVal (a ⬝ᵥ b)) ^ 2 := by
        simp_rw [hdiff_coord, walshVec]
        exact Equiv.sum_comp (signEquiv r)
          (fun b => (∑ a : Fin r → Bool, c a * Cslib.BitString.signVal (a ⬝ᵥ b)) ^ 2)
      rw [hsum, Cslib.BitString.sum_sq_sum_mul_signVal_dotProduct]
      simp [n]
    have hcs_sum : ∑ a : Fin r → Bool, c a ^ 2 = (∑ a ∈ I, μ a ^ 2) - (n : ℝ)⁻¹ := by
      rw [show ∑ a : Fin r → Bool, c a ^ 2 = (∑ a, μ a ^ 2) - 2 * (n : ℝ)⁻¹ * (∑ a, μ a) +
          (Fintype.card (Fin r → Bool) : ℝ) * ((n : ℝ)⁻¹) ^ 2 by sum_ring [c, sub_sq],
        hμ_sum_all, hμ_sq_all, hcard_bool]
      field_simp
      ring
    have hupper : ∑ idx : Fin n, (x' - x) idx ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
      calc ∑ idx : Fin n, (x' - x) idx ^ 2
          ≤ ∑ _idx : Fin n, δ ^ 2 := Finset.sum_le_sum fun idx _ => by
            have h1 : |(x' - x) idx| ≤ δ := by
              have h2 : ‖(x - x') idx‖ ≤ ‖x - x'‖ := norm_le_pi_norm (x - x') idx
              rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at h2
              exact h2.trans hdist
            rw [← sq_abs ((x' - x) idx)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (n : ℝ) * δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcs : (t.card : ℝ)⁻¹ ≤ ∑ a ∈ I, μ a ^ 2 := by
      have hIpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI_ne.card_pos
      have hsq := sq_sum_le_card_mul_sum_sq (s := I) (f := μ)
      rw [hμ_sum_I, one_pow] at hsq
      rw [← hIcard]
      rwa [inv_le_iff_one_le_mul₀' hIpos]
    refine ⟨hIcard ▸ hI_ne.card_pos, ?_⟩
    have hmul_le : (n : ℝ) * ((t.card : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤ (n : ℝ) * δ ^ 2 := by
      have hstep : (n : ℝ) * ((t.card : ℝ)⁻¹ - (n : ℝ)⁻¹) ≤
          (n : ℝ) * ((∑ a ∈ I, μ a ^ 2) - (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hcs _) hnR.le
      rw [← hcs_sum, ← hparseval] at hstep
      exact hstep.trans hupper
    exact le_of_mul_le_mul_left hmul_le hnR

end Cslib.Convex
