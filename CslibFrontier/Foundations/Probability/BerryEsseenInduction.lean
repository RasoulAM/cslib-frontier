/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.BerryEsseenDeletion
import CslibFrontier.Foundations.Probability.Gaussian.ConvexSmoothing
import CslibFrontier.Foundations.Probability.ProductBerryEsseen
import CslibFrontier.Foundations.Probability.WhitenedBerryEsseen
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Induction for the multivariate Berry–Esseen bound

The missing estimate is a comparison of cutoff expectations for a normalized
sum, assuming comparisons for the sums with one term removed. The induction,
smoothing, and whitening are performed here. This is a conditional step towards
[O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014].

The analytic hypothesis is verified for normalized sums with independent
coordinates in some orthonormal basis. It remains open in general.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Probability

universe w

variable {ι Ω : Type*} {κ : Type w} [Fintype ι] [Fintype κ]
  [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}

/-- Given a uniform comparison with error `δ` after deleting any summand, the
full sum should satisfy an expectation bound with error `A γ + δ/4` at width
`L γ`, where `γ` is the sum of third absolute moments. The Gaussian for each
deletion has the covariance of the remaining sum. This property is used for
centered independent sums with identity covariance. -/
@[expose] def ConvexCutoffStep [DecidableEq ι] [DecidableEq κ] (P : Measure Ω)
    (X : κ → Ω → EuclideanSpace ℝ ι) (A L : ℝ) : Prop :=
  let γ := ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P
  ∀ δ : ℝ, 0 ≤ δ →
    (∀ (i : κ) (S : Matrix ι ι ℝ),
      (∀ k l, cov[fun ω => (∑ j ∈ univ.erase i, X j ω) k,
        fun ω => (∑ j ∈ univ.erase i, X j ω) l; P] = S k l) →
      ∀ U : Set (EuclideanSpace ℝ ι), Convex ℝ U → MeasurableSet U →
        |P.real {ω | ∑ j ∈ univ.erase i, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤ δ) →
    ∀ K : Set (EuclideanSpace ℝ ι), IsClosed K → Convex ℝ K →
      |(∫ ω, convexCutoff (L * γ) K (∑ j, X j ω) ∂P) -
        ∫ x, convexCutoff (L * γ) K x ∂stdGaussian _| ≤ A * γ + δ / 4

private theorem sum_integral_cube_pos [Nontrivial (EuclideanSpace ℝ ι)]
    (hL3 : ∀ j, MemLp (X j) 3 P)
    (hiso : ∀ u, ∑ j, ∫ ω, ⟪u, X j ω⟫ ^ 2 ∂P = ‖u‖ ^ 2) :
    0 < ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  by_contra! h
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  have hz (j : κ) : ∫ ω, ⟪u, X j ω⟫ ^ 2 ∂P = 0 := by
    have he : ∫ ω, ‖X j ω‖ ^ 3 ∂P = 0 := le_antisymm
      ((single_le_sum (f := fun k => ∫ ω, ‖X k ω‖ ^ 3 ∂P)
        (fun _ _ => integral_nonneg fun _ => by positivity) (mem_univ j)).trans h)
      (integral_nonneg fun _ => by positivity)
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity)
      ((hL3 j).integrable_norm_pow (p := 3) (by norm_num))).mp he
    rw [← integral_zero (μ := P) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [h0] with ω hω
    have hx : X j ω = 0 := by simpa using hω
    simp [hx]
  have ht := (hiso u).symm
  simp only [hz, sum_const_zero, sq_eq_zero_iff, norm_eq_zero] at ht
  exact hu ht

/-- The cutoff step holds with `A = 60` at every width multiplier if a normalized
sum has independent coordinates in some orthonormal basis. This includes dimension
one. The estimate here does not need the comparison hypotheses for deletions. -/
theorem convexCutoffStep_of_iIndepFun [DecidableEq ι] [DecidableEq κ] (hind : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (hv : ∀ i, ∑ j, ∫ ω, ⟪b i, X j ω⟫ ^ 2 ∂P = 1)
    (hi : iIndepFun (fun i ω => ⟪b i, ∑ j, X j ω⟫) P) (L : ℝ) :
    ConvexCutoffStep P X 60 L := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  intro δ hδ _ K _ hc
  let γ := ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P
  let Y := fun ω => ∑ j, X j ω
  have hs : AEMeasurable Y P := (memLp_finsetSum univ fun j _ => hL3 j).aemeasurable
  have hm (i j) : ∫ ω, ⟪b i, X j ω⟫ ∂P = 0 := by
    rw [integral_inner ((hL3 j).integrable (by norm_num)), hmean, inner_zero_right]
  rw [← integral_map hs (lipschitzWith_convexCutoff (L * γ) K).continuous.aestronglyMeasurable]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ δ / 4))
  refine ProbabilityTheory.abs_integral_convexCutoff_sub_le hc _ fun s hsc hconv => ?_
  let F := b.toBasis.equivFun.symm.toLinearMap
  have htest := berryEsseen_sum_inner_of_iIndepFun b.orthonormal hind hi hL3 hm hv
    (hconv.linear_preimage F)
    (hsc.measurableSet.preimage F.continuous_of_finiteDimensional.measurable)
  have he (x : EuclideanSpace ℝ ι) : F (fun i => ⟪b i, x⟫) = x := by
    apply b.toBasis.equivFun.injective
    ext i
    simp [F, b.repr_apply_apply]
  rw [map_measureReal_apply_of_aemeasurable hs hsc.measurableSet]
  simpa only [Set.preimage, Set.mem_ofPred, Set.ofPred_mem_eq, he, Y] using htest

variable [DecidableEq ι]

private def TestBound (P : Measure Ω) (ι κ : Type*) [Fintype ι] [Fintype κ] (C : ℝ) : Prop :=
  ∀ Y : κ → Ω → EuclideanSpace ℝ ι, iIndepFun Y P → (∀ j, MemLp (Y j) 3 P) →
    (∀ j, ∫ ω, Y j ω ∂P = 0) → (∀ u, ∑ j, ∫ ω, ⟪u, Y j ω⟫ ^ 2 ∂P = ‖u‖ ^ 2) →
    ∀ t : Finset ((EuclideanSpace ℝ ι →L[ℝ] ℝ) × ℝ),
      |P.real {ω | ∀ a ∈ t, a.1 (∑ j, Y j ω) ≤ a.2} -
        (stdGaussian _).real {x | ∀ a ∈ t, a.1 x ≤ a.2}| ≤ C * ∑ j, ∫ ω, ‖Y j ω‖ ^ 3 ∂P

private theorem cutoff_comparison [DecidableEq κ] {A L C : ℝ}
    (hL : 0 < L) (hc : 6 ≤ C) (ha : 2 * A + 14 * L * √(√(Fintype.card ι)) ≤ C)
    (hind : iIndepFun X P) (hL3 : ∀ j, MemLp (X j) 3 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = 0) (hiso : ∀ u, ∑ j, ∫ ω, ⟪u, X j ω⟫ ^ 2 ∂P = ‖u‖ ^ 2)
    (hstep : (∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P) ∈ Set.Ioo (0 : ℝ) (1 / 6) →
      ConvexCutoffStep P X A L)
    (ih : ∀ i : κ, TestBound P ι ↥(univ.erase i) C)
    {U : Set (EuclideanSpace ℝ ι)} (hu : Convex ℝ U) (hm : MeasurableSet U) :
    |P.real {ω | ∑ j, X j ω ∈ U} - (stdGaussian _).real U| ≤ C * ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let γ := ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P
  have hC : 0 ≤ C := by linarith
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ ι) with h | h
  · have hg : 0 ≤ γ := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    have hem : U = ∅ ∨ U = Set.univ := by
      rcases U.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact Or.inl he
      exact Or.inr (Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx)
    rcases hem with rfl | rfl <;> simpa using mul_nonneg hC hg
  have hg : 0 < γ := sum_integral_cube_pos hL3 hiso
  rcases lt_or_ge γ (1 / 6) with hs | hs
  · let Y := fun ω => ∑ j, X j ω
    have hy : AEMeasurable Y P := (memLp_finsetSum univ fun j _ => hL3 j).aemeasurable
    have hcut := hstep ⟨hg, hs⟩ (2 * C * γ) (by positivity) fun i S hcov K hk hK => by
      have hdel := berryEsseen_sum_erase_of_isotropic_halfspaces (C := C)
        i hind hL3 hmean hiso hcov (ih i) hk hK
      rwa [max_eq_right (show 3 ≤ C by linarith)] at hdel
    change |P.real (Y ⁻¹' U) - _| ≤ C * γ
    rw [← map_measureReal_apply_of_aemeasurable hy hm]
    refine (ProbabilityTheory.abs_measureReal_sub_stdGaussian_le_of_convexCutoff (mul_pos hL hg)
      (δ := A * γ + 2 * C * γ / 4) ?_ hu).trans ?_
    · intro K hK hk
      rw [integral_map hy (lipschitzWith_convexCutoff _ _).continuous.aestronglyMeasurable]
      exact hcut K hK hk
    · rw [finrank_euclideanSpace]
      linarith [mul_le_mul_of_nonneg_right ha hg.le]
  · refine le_trans (b := 1) ?_ (show 1 ≤ C * γ by nlinarith)
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
       (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

/-- **Conditional induction for convex-set comparison**. The analytic cutoff step
for normalized sums with dependent coordinates remains open. If the step holds
at width multiplier `L > 0` with coefficient `A` for all smaller or equal family
sizes with third-moment sum in `(0,1/6)`, the resulting coefficient for general
invertible covariance is `max 6 (2 A + 14 L d^(1/4))`. In particular, the
fourth-root dependence is preserved when `A` has this dependence and `L` is
absolute. This is a step towards [O'Donnell, Theorem 5.38][ODonnell2014]. -/
theorem berryEsseen_sum_of_convexCutoffStep {A L : ℝ} (hL : 0 < L)
    (hstep : ∀ (τ : Type w) [Fintype τ] [DecidableEq τ], Fintype.card τ ≤ Fintype.card κ →
      ∀ Y : τ → Ω → EuclideanSpace ℝ ι, iIndepFun Y P → (∀ j, MemLp (Y j) 3 P) →
        (∀ j, ∫ ω, Y j ω ∂P = 0) → (∀ u, ∑ j, ∫ ω, ⟪u, Y j ω⟫ ^ 2 ∂P = ‖u‖ ^ 2) →
        (∑ j, ∫ ω, ‖Y j ω‖ ^ 3 ∂P) ∈ Set.Ioo (0 : ℝ) (1 / 6) → ConvexCutoffStep P Y A L)
    (hind : iIndepFun X P) (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    {S : Matrix ι ι ℝ}
    (hcov : ∀ i k, cov[fun ω => (∑ j, X j ω) i, fun ω => (∑ j, X j ω) k; P] = S i k)
    (hS : IsUnit S) {U : Set (EuclideanSpace ℝ ι)} (hc : Convex ℝ U) (hU : MeasurableSet U) :
    |P.real {ω | ∑ j, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
      max 6 (2 * A + 14 * L * √(√(Fintype.card ι))) *
        ∑ j, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P := by
  classical
  let C := max 6 (2 * A + 14 * L * √(√(Fintype.card ι)))
  have htest (n : ℕ) : ∀ (τ : Type w) [Fintype τ],
      Fintype.card τ = n → n ≤ Fintype.card κ → TestBound P ι τ C := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro τ _ he hle Y hi hm hz hv t
      have hd (i : τ) : TestBound P ι ↥(univ.erase i) C := by
        have hlt : Fintype.card ↥(univ.erase i) < n := by
          rw [Fintype.card_coe, ← he, ← card_univ]
          exact card_erase_lt_of_mem (mem_univ _)
        exact ih _ hlt _ rfl (hlt.le.trans hle)
      refine cutoff_comparison (U := {x | ∀ a ∈ t, a.1 x ≤ a.2})
        hL (le_max_left _ _) (le_max_right _ _) hi hm hz hv
        (hstep τ (he.le.trans hle) Y hi hm hz hv) hd ?_ ?_
      · simp only [Set.ofPred_forall]
        exact convex_iInter₂ fun a _ => convex_halfSpace_le a.1.isLinear a.2
      · simp only [Set.ofPred_forall]
        exact (isClosed_biInter fun a _ =>
          isClosed_le a.1.continuous continuous_const).measurableSet
  exact berryEsseen_sum_of_isotropic_halfspaces (htest _ κ rfl le_rfl) hind hL3 hmean hcov hS hc hU

-- The sum of 512² independent signs scaled by 1/512 has identity covariance.
-- Its whitened third-moment sum is 1/512, in the small-error regime of the induction.
private example {U : Set (EuclideanSpace ℝ (Fin 1))} (hc : Convex ℝ U) (hU : MeasurableSet U) :
    ∃ n : ℕ, 512 ^ 2 = n ∧
    let μ := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let P := Measure.pi fun _ : Fin n => μ
    let g := fun b : Bool => if b then (1 : ℝ) / 512 else -(1 / 512)
    let v := fun b => (PiLp.single 2 0 (g b) : EuclideanSpace ℝ (Fin 1))
    |P.real {ω | ∑ j, v (ω j) ∈ U} - (multivariateGaussian 0 1).real U| ≤ 134 / 512 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 512 ^ 2 = n := ⟨_, rfl⟩
  refine ⟨n, hn, ?_⟩
  intro μ P g v
  let Y := fun (j : Fin n) (ω : Fin n → Bool) => v (ω j)
  have hind : iIndepFun Y P := iIndepFun_pi (X := fun _ => v) fun _ =>
    (measurable_of_countable _).aemeasurable
  have hL3 (j) : MemLp (Y j) 3 P :=
    (show MemLp v 3 μ from .of_discrete).comp_measurePreserving (measurePreserving_eval _ j)
  have hmean (j) : ∫ ω, Y j ω ∂P = 0 := by
    change ∫ ω, v (ω j) ∂P = 0
    rw [← integral_map (measurable_pi_apply j).aemeasurable
      (measurable_of_countable v).aestronglyMeasurable, (measurePreserving_eval _ j).map_eq]
    rw [integral_bernoulliMeasure]
    norm_num [v, g, PiLp.single_neg]
  have hcov (i k : Fin 1) :
      cov[fun ω => (∑ j, Y j ω) i, fun ω => (∑ j, Y j ω) k; P] =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) i k := by
    have hs (l : Fin 1) : (fun ω => (∑ j, Y j ω) l) =
        ∑ j : Fin n, fun ω : Fin n → Bool => g (ω j) := by
      funext ω
      simp only [Y, v, WithLp.ofLp_sum, Finset.sum_apply, Subsingleton.elim l 0,
        PiLp.single_apply, ite_true]
    have hv : Var[g; μ] = (1 / 512 : ℝ) ^ 2 := by
      rw [variance_eq_integral (measurable_of_countable g).aemeasurable]
      norm_num [μ, integral_bernoulliMeasure, g]
    rw [hs i, hs k, covariance_self (by fun_prop),
      variance_sum_pi (X := fun _ => g) (μ := fun _ => μ) (fun _ => .of_discrete)]
    simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [← hn, Matrix.one_apply, Subsingleton.elim i k]
  have hγ : ∑ j, ∫ ω, ‖Y j ω‖ ^ 3 ∂P = 1 / 512 := by
    have hv (b : Bool) : ‖v b‖ = 1 / 512 := by
      rw [show v b = PiLp.single 2 0 (g b) from rfl, PiLp.norm_single]
      cases b <;> norm_num [g]
    simp only [Y, hv, integral_const, probReal_univ, one_smul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [← hn]
  change |P.real {ω | ∑ j, Y j ω ∈ U} - (multivariateGaussian 0 1).real U| ≤ 134 / 512
  refine (berryEsseen_sum_of_convexCutoffStep (A := 60) (L := 1) (X := Y) (S := 1) zero_lt_one
    ?_ hind hL3 hmean hcov isUnit_one hc hU).trans ?_
  · intro τ _ _ _ Z hi hm hz hv _
    let b := EuclideanSpace.basisFun (Fin 1) ℝ
    refine convexCutoffStep_of_iIndepFun hi hm hz b (fun i => ?_) iIndepFun.of_subsingleton _
    simpa using hv (b i)
  · norm_num [hγ]

end Cslib.ForMathlib.Probability
