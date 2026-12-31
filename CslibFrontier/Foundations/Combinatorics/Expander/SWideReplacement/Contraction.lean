/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Walk
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Spectral contraction for the `s`-wide replacement product

This module proves the core spectral contraction theorem for the `s`-wide replacement cycle
operator `sWideCycleOp sys χ = L̇_{s-1} * ... * L̇_0` of
[Ta-Shma, Sections 2.5, 6, and 7, pp. 13-14, 23-28][TaShma2017]
[Ben-Aroya and Ta-Shma][BenAroyaTaShma2011]:

1. **Operator averaging (`norm_expect_sub_expect_le_l1`, `norm_expect_sub_uniform_le_l1`):**
   for any bounded family `f : Ω → F` (`‖f ω‖ ≤ C`) in a real normed space and any finite random
   variables `X : α → Ω`, `Y : β → Ω`, the norm difference `‖𝔼 f(X) - 𝔼 f(Y)‖` is at most the `L¹`
   distance between their distributions times `C`
   ([Ta-Shma, Section 2.5, Claim 14, pp. 13-14][TaShma2017]).
2. **Fiber parallel and perpendicular projections (`fiberParProj`, `fiberPerpProj`):**
   orthogonal splitting of `EuclideanSpace ℝ (V₁ × V₂)` into fiber-constant vectors (`V^‖`) and
   fiber-mean-zero vectors (`V^⊥`), mirroring `Fintype.exists_eq_add_expect_fiber_eq_zero`. Every
   perpendicular step contracts by `λ₂ = λ(H)` (`norm_cloudWalk_fiberPerpProj_le`,
   `norm_sWideStepOp_fiberPerpProj_le`).
3. **Word evolution and subinterval pseudorandomness (`sWideLabelSeq`, `sWideWordPerm`,
   `sWideWordOp`, `IsSubintervalPseudoRandom`):**
   along a fixed tuple of inner steps on a subinterval `0 ≤ i < j ≤ s`, local invertibility of `G`
   decouples the cloud walk from `V₁` and extracts a tuple of outer edge labels
   `sWideLabelSeq H φ hs i a steps : Fin (j - i) → D₁` acting on `V₁` via `sWideWordPerm`
   ([Ta-Shma, Section 6.1, Eq. (5), pp. 23-24][TaShma2017]). Note that
   [Ta-Shma, Section 6.2, Definition 25, p. 24][TaShma2017] states `ζ`-pseudorandomness only for
   prefixes `i = 0`, whereas Theorem 27 (p. 25) and Lemma 28 (p. 27) invoke arbitrary subintervals
   `0 ≤ i < j ≤ s`; `IsSubintervalPseudoRandom` captures the exact all-subintervals hypothesis.
4. **Parallel-vector approximation and telescoping decomposition (`abs_inner_sWideWord_sub_le`,
   `abs_inner_sWideBlock_sub_le`, `sWideCycleOp_eq_decomp`, `inner_sWideCycle_eq_decomp`):**
   under `ζ`-pseudorandomness, the parallel-to-parallel compression `P_‖ * B(i, j) * P_‖` is within
   `ζ` of the ordinary parity-walk power `(Π * G)^{j - i}` (Lemma 26 and Theorem 27, pp. 24-25).
   Grouping words in `L̇_{s-1} * ... * L̇_0` by the first and last parallel projections yields an
   exact decomposition (Lemma 28, pp. 26-27) and, under `|𝔼 χ| + 2 * λ₁ ≤ λ₂ ^ 2`:
   * **Sharper `s - 2` bound (`opNorm_sWideCycle_le_sharp`, `2 ≤ s`):**
     `‖sWideCycleOp sys χ‖ ≤ λ₂ ^ s + s * λ₂ ^ (s - 1) + (s * (s - 1) / 2) * (λ₂ ^ (s - 2) + ζ)`,
     using `2 * ((j - i) / 2) ≥ j - i - 1`.
   * **Literal Ta-Shma Theorem 24 / Theorem 18(5) corollary (`opNorm_sWideCycle_le`, `3 ≤ s`):**
     `‖sWideCycleOp sys χ‖ ≤ λ₂ ^ s + s * λ₂ ^ (s - 1) + s ^ 2 * (λ₂ ^ (s - 3) + ζ)`.
5. **Coordinatewise inner graphs are `0`-pseudorandom (`HasCoordwiseSteps`,
   `HasCoordwiseSteps.isSubintervalPseudoRandom_zero`):**
   whenever each step of `H` acts independently on every coordinate `r : Fin s` by a bijection of
   `D₁` (generalizing Abelian Cayley graphs on `(Fin s → D₁)`), `H` is `0`-pseudorandom for every
   `φ : D₁ → D₁` ([Ta-Shma, Section 7, Lemma 29 and Claim 30, p. 28][TaShma2017]).

## Main definitions

* `Cslib.RotationMap.liftVec`, `Cslib.RotationMap.fiberAvg`, `Cslib.RotationMap.fiberParProj`,
  `Cslib.RotationMap.fiberPerpProj`: fiber-constant embedding, fiber average, and orthogonal
  parallel/perpendicular projections on `EuclideanSpace ℝ (V₁ × V₂)`.
* `Cslib.RotationMap.sWideLabelSeq`, `Cslib.RotationMap.sWideWordPerm`,
  `Cslib.RotationMap.wordStepOp`, `Cslib.RotationMap.sWideWordOp`: extracted outer-label word,
  induced outer-vertex permutation, and signed word operator on `EuclideanSpace ℝ V₁`.
* `Cslib.RotationMap.IsSubintervalPseudoRandom`: all-subintervals `L¹` pseudorandomness predicate.
* `Cslib.RotationMap.sWidePerpBlockOp`: contiguous product of perpendicular-projected steps
  `L̇_r * fiberPerpProj`.
* `Cslib.RotationMap.HasCoordwiseSteps`: predicate for inner graphs whose steps act coordinatewise
  by bijections of `D₁`.

## Main results

* `Cslib.RotationMap.norm_expect_sub_expect_le_l1`,
  `Cslib.RotationMap.norm_expect_sub_uniform_le_l1`: operator averaging inequalities
  ([Ta-Shma, Claim 14, pp. 13-14][TaShma2017]).
* `Cslib.RotationMap.sWideWalkAt_fst_eq_sWideWordPerm`: outer-vertex endpoint identity
  ([Ta-Shma, Eq. (5), pp. 23-24][TaShma2017]).
* `Cslib.RotationMap.abs_inner_sWideWord_sub_le`,
  `Cslib.RotationMap.abs_inner_sWideBlock_sub_le`,
  `Cslib.RotationMap.norm_fiberParProj_sWideBlockOp_le`: fixed-word and block parallel-vector
  approximation bounds ([Ta-Shma, Lemma 26 and Theorem 27, pp. 24-25][TaShma2017]).
* `Cslib.RotationMap.sWideCycleOp_eq_decomp`, `Cslib.RotationMap.inner_sWideCycle_eq_decomp`:
  parallel/perpendicular telescoping decomposition ([Ta-Shma, Lemma 28, pp. 26-27][TaShma2017]).
* `Cslib.RotationMap.opNorm_sWideCycle_le_sharp`, `Cslib.RotationMap.opNorm_sWideCycle_le`:
  sharper `s - 2` and literal `s - 3` `s`-wide spectral contraction theorems
  ([Ta-Shma, Theorem 18(5) and Theorem 24, pp. 18, 23, 27][TaShma2017]).
* `Cslib.RotationMap.HasCoordwiseSteps.isSubintervalPseudoRandom_zero`: coordinatewise inner
  graphs are `0`-pseudorandom ([Ta-Shma, Lemma 29 and Claim 30, p. 28][TaShma2017]).

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 2.5 (Claim 14, pp. 13-14), Section 4 (Theorem 18(5), p. 18), Section 6 (Eq. (5),
  Definition 25, Lemma 26, Theorem 27, Lemma 28, Theorem 24, pp. 23-27), and Section 7 (Lemma 29,
  Claim 30, p. 28).
* [A. Ben-Aroya, A. Ta-Shma, *A Combinatorial Construction of Almost-Ramanujan Graphs Using the
  Zig-Zag Product*][BenAroyaTaShma2011].
* Builds on `CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Walk`
  (Samuel Schlesinger), `CslibFrontier.Foundations.Data.Finset.Expect` (Samuel Schlesinger), and
  the `RotationMap` / `Tensor` / `Zigzag` expander framework (Bolton Bailey, Samuel Schlesinger).
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

section OperatorAveraging

/-- **Weighted `L¹` averaging inequality**: for any real weights `p, q : Ω → ℝ` and any family
`f : Ω → F` in a real normed space bounded by `‖f ω‖ ≤ C`,
`‖∑ ω, p ω • f ω - ∑ ω, q ω • f ω‖ ≤ (∑ ω, |p ω - q ω|) * C`. -/
theorem norm_sum_smul_sub_sum_smul_le {Ω F : Type*} [Fintype Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p q : Ω → ℝ) (f : Ω → F) {C : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ C) :
    ‖(∑ ω, p ω • f ω) - (∑ ω, q ω • f ω)‖ ≤ (∑ ω, |p ω - q ω|) * C := by
  rw [← sum_sub_distrib, sum_mul]
  calc ‖∑ ω, (p ω • f ω - q ω • f ω)‖
      ≤ ∑ ω, ‖p ω • f ω - q ω • f ω‖ := norm_sum_le _ _
    _ = ∑ ω, |p ω - q ω| * ‖f ω‖ := sum_congr rfl fun ω _ => by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ ω, |p ω - q ω| * C := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hf ω) (abs_nonneg _)

/-- Rewriting the uniform expectation `𝔼 a, f (X a)` as a weighted sum over the pushforward
probabilities of `X`. -/
theorem expect_comp_eq_sum_expect_ite {α Ω F : Type*} [Fintype α] [Fintype Ω] [DecidableEq Ω]
    [AddCommMonoid F] [Module ℝ F] [Module ℚ≥0 F] [IsScalarTower ℚ≥0 ℝ F]
    (X : α → Ω) (f : Ω → F) :
    (𝔼 a : α, f (X a)) = ∑ ω : Ω, (𝔼 a : α, if X a = ω then (1 : ℝ) else 0) • f ω := by
  have hpt : ∀ a : α, f (X a) = ∑ ω : Ω, (if X a = ω then (1 : ℝ) else 0) • f ω := fun a => by
    simp only [ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]
  conv_lhs => rw [expect_congr rfl fun a _ => hpt a]
  rw [expect_sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [expect_univ, expect_univ, smul_assoc, sum_smul]

/-- The uniform probability mass of a single point `ω : Ω` equals `(Fintype.card Ω : ℝ)⁻¹`. -/
theorem expect_ite_eq_inv_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω : Ω) :
    (𝔼 ω' : Ω, if ω' = ω then (1 : ℝ) else 0) = (Fintype.card Ω : ℝ)⁻¹ := by
  simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq', mem_univ, ↓reduceIte, one_div]

/-- **Operator averaging inequality** [Ta-Shma, Section 2.5, Claim 14, pp. 13-14][TaShma2017]:
for finite random variables `X : α → Ω`, `Y : β → Ω` and any family `f : Ω → F` bounded by
`‖f ω‖ ≤ C`, `‖𝔼 f(X) - 𝔼 f(Y)‖` is at most the `L¹` distance between their laws times `C`. -/
theorem norm_expect_sub_expect_le_l1 {α β Ω F : Type*} [Fintype α] [Fintype β] [Fintype Ω]
    [DecidableEq Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℚ≥0 F]
    [IsScalarTower ℚ≥0 ℝ F] (X : α → Ω) (Y : β → Ω) (f : Ω → F) {C : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ C) :
    ‖(𝔼 a : α, f (X a)) - (𝔼 b : β, f (Y b))‖ ≤
      (∑ ω : Ω, |(𝔼 a : α, if X a = ω then (1 : ℝ) else 0) -
        (𝔼 b : β, if Y b = ω then (1 : ℝ) else 0)|) * C := by
  rw [expect_comp_eq_sum_expect_ite X f, expect_comp_eq_sum_expect_ite Y f]
  exact norm_sum_smul_sub_sum_smul_le _ _ f hf

/-- Specialization of `norm_expect_sub_expect_le_l1` comparing `𝔼 a, f (X a)` against the uniform
average `𝔼 ω, f ω` over `Ω`. -/
theorem norm_expect_sub_uniform_le_l1 {α Ω F : Type*} [Fintype α] [Fintype Ω] [DecidableEq Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℚ≥0 F] [IsScalarTower ℚ≥0 ℝ F]
    (X : α → Ω) (f : Ω → F) {C : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ C) :
    ‖(𝔼 a : α, f (X a)) - (𝔼 ω : Ω, f ω)‖ ≤
      (∑ ω : Ω, |(𝔼 a : α, if X a = ω then (1 : ℝ) else 0) - (Fintype.card Ω : ℝ)⁻¹|) * C := by
  refine (norm_expect_sub_expect_le_l1 X id f hf).trans_eq ?_
  congr 1
  exact sum_congr rfl fun ω _ => by simp only [id_eq, expect_ite_eq_inv_card ω]

/-- Operator norm bound from a bilinear form bound on a real inner product space: if `0 ≤ c` and
`|⟪y, A x⟫| ≤ c * ‖y‖ * ‖x‖` for all `x, y`, then `‖A‖ ≤ c`. -/
theorem opNorm_le_of_abs_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x y : E, |⟪y, A x⟫| ≤ c * ‖y‖ * ‖x‖) :
    ‖A‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rcases eq_or_lt_of_le (norm_nonneg (A x)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hc (norm_nonneg x)
  have hsq : ‖A x‖ * ‖A x‖ ≤ c * ‖A x‖ * ‖x‖ := by
    have hself := h x (A x)
    rw [real_inner_self_eq_norm_mul_norm,
      abs_of_nonneg (mul_nonneg (norm_nonneg (A x)) (norm_nonneg (A x)))] at hself
    exact hself
  exact le_of_mul_le_mul_left (hsq.trans_eq (by ring)) hpos

end OperatorAveraging

section FiberProjections

variable {V₁ V₂ D₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Lift a vector `u : EuclideanSpace ℝ V₁` to a fiber-constant vector on `V₁ × V₂` by
`(v, a) ↦ u v`. -/
noncomputable def liftVec (V₂ : Type*) [Fintype V₂] :
    EuclideanSpace ℝ V₁ →L[ℝ] EuclideanSpace ℝ (V₁ × V₂) :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 fun p : V₁ × V₂ => u.ofLp p.1
      map_add' _ _ := by
        ext p
        rfl
      map_smul' _ _ := by
        ext p
        rfl }

/-- Evaluating `liftVec V₂ u` at `(v, a)` yields `u.ofLp v`. -/
@[simp, scoped grind =]
theorem liftVec_apply_ofLp (u : EuclideanSpace ℝ V₁) (p : V₁ × V₂) :
    (liftVec V₂ u).ofLp p = u.ofLp p.1 := by
  rfl

/-- Inner product of two fiber-constant lifted vectors scales by `Fintype.card V₂`. -/
theorem inner_liftVec (w u : EuclideanSpace ℝ V₁) :
    ⟪liftVec V₂ w, liftVec V₂ u⟫ = (Fintype.card V₂ : ℝ) * ⟪w, u⟫ := by
  rcases isEmpty_or_nonempty V₂ with _ | _
  · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, Subsingleton.elim (liftVec V₂ w) 0,
      inner_zero_left]
  simp only [← card_mul_expect_mul_ofLp, liftVec_apply_ofLp, Fintype.card_prod, Nat.cast_mul,
    Fintype.expect_comp_fst (fun v : V₁ => w.ofLp v * u.ofLp v)]
  ring

/-- Squared Euclidean norm of `liftVec V₂ u` equals `Fintype.card V₂ * ‖u‖ ^ 2`. -/
theorem norm_liftVec_sq (u : EuclideanSpace ℝ V₁) :
    ‖liftVec V₂ u‖ ^ 2 = (Fintype.card V₂ : ℝ) * ‖u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_liftVec (V₂ := V₂) u u

/-- Product of norms of two lifted vectors equals `Fintype.card V₂ * ‖w‖ * ‖u‖`. -/
theorem norm_liftVec_mul_norm_liftVec (w u : EuclideanSpace ℝ V₁) :
    ‖liftVec V₂ w‖ * ‖liftVec V₂ u‖ = (Fintype.card V₂ : ℝ) * ‖w‖ * ‖u‖ := by
  have hsq : (‖liftVec V₂ w‖ * ‖liftVec V₂ u‖) ^ 2 = ((Fintype.card V₂ : ℝ) * ‖w‖ * ‖u‖) ^ 2 := by
    rw [mul_pow, norm_liftVec_sq, norm_liftVec_sq]
    ring
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- Fiber-averaging operator `EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ V₁` sending `x` to
`v ↦ 𝔼 a : V₂, x (v, a)`. -/
noncomputable def fiberAvg : EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ V₁ :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun v : V₁ => 𝔼 a : V₂, x.ofLp (v, a)
      map_add' x y := by
        ext v
        simp only [WithLp.ofLp_add, Pi.add_apply, expect_add_distrib]
      map_smul' c x := by
        ext v
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_expect] }

/-- Evaluating `fiberAvg x` at `v` computes the uniform average over `{v} × V₂`. -/
@[simp, scoped grind =]
theorem fiberAvg_apply_ofLp (x : EuclideanSpace ℝ (V₁ × V₂)) (v : V₁) :
    (fiberAvg x).ofLp v = 𝔼 a : V₂, x.ofLp (v, a) := by
  rfl

/-- Orthogonal projection `P_‖` onto the parallel subspace `V^‖` of fiber-constant vectors on
`V₁ × V₂`. -/
noncomputable def fiberParProj (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ (V₁ × V₂) :=
  (liftVec V₂).comp fiberAvg

/-- Applying `fiberParProj V₁ V₂` to `x` yields `liftVec V₂ (fiberAvg x)`. -/
theorem fiberParProj_apply_eq_liftVec (x : EuclideanSpace ℝ (V₁ × V₂)) :
    fiberParProj V₁ V₂ x = liftVec V₂ (fiberAvg x) := by
  rfl

/-- Evaluating `fiberParProj V₁ V₂ x` at `(v, a)` yields `𝔼 b : V₂, x (v, b)`. -/
@[simp, scoped grind =]
theorem fiberParProj_apply_ofLp (x : EuclideanSpace ℝ (V₁ × V₂)) (p : V₁ × V₂) :
    (fiberParProj V₁ V₂ x).ofLp p = 𝔼 b : V₂, x.ofLp (p.1, b) := by
  rfl

/-- `fiberParProj V₁ V₂` is self-adjoint on `EuclideanSpace ℝ (V₁ × V₂)`. -/
theorem inner_fiberParProj_left (x y : EuclideanSpace ℝ (V₁ × V₂)) :
    ⟪fiberParProj V₁ V₂ x, y⟫ = ⟪x, fiberParProj V₁ V₂ y⟫ := by
  simp only [← card_mul_expect_mul_ofLp, fiberParProj_apply_ofLp, Fintype.expect_prod_type]
  congr 1
  refine expect_congr rfl fun v _ => ?_
  simp only [← expect_mul, ← mul_expect]

/-- `fiberParProj V₁ V₂` is idempotent:
`fiberParProj V₁ V₂ * fiberParProj V₁ V₂ = fiberParProj V₁ V₂`. -/
@[simp]
theorem fiberParProj_mul_self :
    fiberParProj V₁ V₂ * fiberParProj V₁ V₂ = fiberParProj V₁ V₂ := by
  rcases isEmpty_or_nonempty V₂ with _ | _
  · exact Subsingleton.elim _ _
  ext x p
  simp only [mul_apply_eq_comp, fiberParProj_apply_ofLp, Fintype.expect_const]

/-- Orthogonal projection `P_⊥ = 1 - P_‖` onto the perpendicular subspace `V^⊥` of vectors with
average zero on every fiber `{v} × V₂`. -/
noncomputable def fiberPerpProj (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    EuclideanSpace ℝ (V₁ × V₂) →L[ℝ] EuclideanSpace ℝ (V₁ × V₂) :=
  1 - fiberParProj V₁ V₂

/-- Definition unfolding of `fiberPerpProj V₁ V₂`. -/
theorem fiberPerpProj_eq : fiberPerpProj V₁ V₂ = 1 - fiberParProj V₁ V₂ := by
  rfl

/-- Evaluating `fiberPerpProj V₁ V₂ x` at `p` subtracts the fiber average from `x.ofLp p`. -/
@[simp, scoped grind =]
theorem fiberPerpProj_apply_ofLp (x : EuclideanSpace ℝ (V₁ × V₂)) (p : V₁ × V₂) :
    (fiberPerpProj V₁ V₂ x).ofLp p = x.ofLp p - 𝔼 b : V₂, x.ofLp (p.1, b) := by
  rfl

/-- Resolution of the identity into parallel and perpendicular fiber projections. -/
@[simp, scoped grind =]
theorem fiberParProj_add_fiberPerpProj :
    fiberParProj V₁ V₂ + fiberPerpProj V₁ V₂ = 1 :=
  add_sub_cancel (fiberParProj V₁ V₂) 1

/-- Every vector in the image of `fiberPerpProj V₁ V₂` has average zero on every fiber
`{v} × V₂`. -/
theorem expect_fiberPerpProj_eq_zero (x : EuclideanSpace ℝ (V₁ × V₂)) (v : V₁) :
    𝔼 a : V₂, (fiberPerpProj V₁ V₂ x).ofLp (v, a) = 0 :=
  Fintype.expect_sub_expect_fiber x.ofLp v

/-- Parallel and perpendicular projections are orthogonal. -/
theorem inner_fiberParProj_fiberPerpProj (x y : EuclideanSpace ℝ (V₁ × V₂)) :
    ⟪fiberParProj V₁ V₂ x, fiberPerpProj V₁ V₂ y⟫ = 0 := by
  have hsub : fiberPerpProj V₁ V₂ y = y - fiberParProj V₁ V₂ y := rfl
  rw [hsub, inner_sub_right, ← inner_fiberParProj_left, ← mul_apply_eq_comp,
    fiberParProj_mul_self, sub_self]

/-- Pythagorean identity for the parallel/perpendicular fiber splitting. -/
theorem norm_sq_eq_fiberParProj_add_fiberPerpProj (x : EuclideanSpace ℝ (V₁ × V₂)) :
    ‖x‖ ^ 2 = ‖fiberParProj V₁ V₂ x‖ ^ 2 + ‖fiberPerpProj V₁ V₂ x‖ ^ 2 := by
  have hsum : fiberParProj V₁ V₂ x + fiberPerpProj V₁ V₂ x = x :=
    add_sub_cancel (fiberParProj V₁ V₂ x) x
  conv_lhs => rw [← hsum, norm_add_sq_real, inner_fiberParProj_fiberPerpProj, mul_zero, add_zero]

/-- `fiberParProj V₁ V₂` does not increase Euclidean norm. -/
theorem norm_fiberParProj_apply_le (x : EuclideanSpace ℝ (V₁ × V₂)) :
    ‖fiberParProj V₁ V₂ x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [norm_sq_eq_fiberParProj_add_fiberPerpProj x, sq_nonneg ‖fiberPerpProj V₁ V₂ x‖])

scoped grind_pattern norm_fiberParProj_apply_le => ‖fiberParProj V₁ V₂ x‖

/-- `fiberPerpProj V₁ V₂` does not increase Euclidean norm. -/
theorem norm_fiberPerpProj_apply_le (x : EuclideanSpace ℝ (V₁ × V₂)) :
    ‖fiberPerpProj V₁ V₂ x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [norm_sq_eq_fiberParProj_add_fiberPerpProj x, sq_nonneg ‖fiberParProj V₁ V₂ x‖])

scoped grind_pattern norm_fiberPerpProj_apply_le => ‖fiberPerpProj V₁ V₂ x‖

/-- `fiberParProj V₁ V₂` is a contraction: `‖fiberParProj V₁ V₂‖ ≤ 1`. -/
theorem norm_fiberParProj_le_one : ‖fiberParProj V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul] using norm_fiberParProj_apply_le x

scoped grind_pattern norm_fiberParProj_le_one => ‖fiberParProj V₁ V₂‖

/-- `fiberPerpProj V₁ V₂` is a contraction: `‖fiberPerpProj V₁ V₂‖ ≤ 1`. -/
theorem norm_fiberPerpProj_le_one : ‖fiberPerpProj V₁ V₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul] using norm_fiberPerpProj_apply_le x

scoped grind_pattern norm_fiberPerpProj_le_one => ‖fiberPerpProj V₁ V₂‖

/-- `cloudWalk V₁ H * fiberPerpProj V₁ V₂` contracts by `H.spectralExpansion`. -/
theorem norm_cloudWalk_fiberPerpProj_le [Fintype D₂] (H : RotationMap V₂ D₂) :
    ‖cloudWalk V₁ H * fiberPerpProj V₁ V₂‖ ≤ H.spectralExpansion :=
  ContinuousLinearMap.opNorm_le_bound _ H.spectralExpansion_nonneg fun x => by
    rw [mul_apply_eq_comp]
    exact (norm_cloudWalk_le_spectralExpansion_mul H (expect_fiberPerpProj_eq_zero x)).trans <|
      mul_le_mul_of_nonneg_left (norm_fiberPerpProj_apply_le x) H.spectralExpansion_nonneg

scoped grind_pattern norm_cloudWalk_fiberPerpProj_le => ‖cloudWalk V₁ H * fiberPerpProj V₁ V₂‖

end FiberProjections

section WordEvolutionAndPseudoRandom

variable {V₁ D₁ D₂ : Type*} {s : ℕ}

/-- The sequence of `k` outer edge labels in `D₁` extracted from starting cloud `a : Fin s → D₁`
along `k` inner steps `steps : Fin k → D₂` starting at cyclic coordinate `start`
([Ta-Shma, Section 6.1, Eq. (5), pp. 23-24][TaShma2017]). -/
@[expose]
def sWideLabelSeq (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (hs : 0 < s) (start : ℕ) :
    {k : ℕ} → (Fin s → D₁) → (Fin k → D₂) → (Fin k → D₁)
  | 0, _, _ => Fin.elim0
  | _ + 1, a, steps =>
    let j : Fin s := ⟨start % s, Nat.mod_lt start hs⟩
    let a' := H.neighbor a (steps 0)
    Fin.cons (a' j) (sWideLabelSeq H φ hs (start + 1) (coordInv φ j a') (Fin.tail steps))

/-- At length `0`, `sWideLabelSeq` returns the empty tuple. -/
@[simp, scoped grind =]
theorem sWideLabelSeq_zero (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (hs : 0 < s)
    (start : ℕ) (a : Fin s → D₁) (steps : Fin 0 → D₂) :
    sWideLabelSeq H φ hs start a steps = Fin.elim0 := by
  rfl

/-- Head label of `sWideLabelSeq` at length `k + 1`. -/
@[simp, scoped grind =]
theorem sWideLabelSeq_succ_zero (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (hs : 0 < s)
    (start : ℕ) {k : ℕ} (a : Fin s → D₁) (steps : Fin (k + 1) → D₂) :
    sWideLabelSeq H φ hs start a steps 0 =
      H.neighbor a (steps 0) ⟨start % s, Nat.mod_lt start hs⟩ := by
  rfl

/-- Tail labels of `sWideLabelSeq` at length `k + 1`. -/
@[simp, scoped grind =]
theorem sWideLabelSeq_succ_succ (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (hs : 0 < s)
    (start : ℕ) {k : ℕ} (a : Fin s → D₁) (steps : Fin (k + 1) → D₂) (r : Fin k) :
    sWideLabelSeq H φ hs start a steps r.succ =
      sWideLabelSeq H φ hs (start + 1)
        (coordInv φ ⟨start % s, Nat.mod_lt start hs⟩ (H.neighbor a (steps 0)))
        (Fin.tail steps) r := by
  rfl

/-- The outer-vertex permutation on `V₁` induced by following a word `γ : Fin k → D₁` of edge
labels in a locally invertible graph `G`
([Ta-Shma, Section 6.1, Eq. (5), pp. 23-24][TaShma2017]). -/
def sWideWordPerm {G : RotationMap V₁ D₁} {φ : D₁ → D₁} (hG : G.HasLocalInversion φ) :
    {k : ℕ} → (Fin k → D₁) → Equiv.Perm V₁
  | 0, _ => Equiv.refl V₁
  | _ + 1, γ => (hG.stepPerm (γ 0)).trans (sWideWordPerm hG (Fin.tail γ))

/-- Following the empty word fixes every outer vertex. -/
@[simp, scoped grind =]
theorem sWideWordPerm_zero {G : RotationMap V₁ D₁} {φ : D₁ → D₁} (hG : G.HasLocalInversion φ)
    (γ : Fin 0 → D₁) : sWideWordPerm hG γ = Equiv.refl V₁ := by
  rfl

/-- Following a nonempty word `γ` takes one step along `γ 0` and then follows `Fin.tail γ`. -/
@[simp, scoped grind =]
theorem sWideWordPerm_succ {G : RotationMap V₁ D₁} {φ : D₁ → D₁} (hG : G.HasLocalInversion φ)
    {k : ℕ} (γ : Fin (k + 1) → D₁) (v : V₁) :
    sWideWordPerm hG γ v = sWideWordPerm hG (Fin.tail γ) (G.neighbor v (γ 0)) := by
  simp only [sWideWordPerm, Equiv.trans_apply, HasLocalInversion.stepPerm_apply]

/-- Shifted `s`-wide walk state starting at cyclic coordinate `start` along `steps : Fin k → D₂`. -/
private def sWideWalkFrom (sys : SWideSystem V₁ D₁ D₂ s) (start : ℕ) :
    {k : ℕ} → V₁ × (Fin s → D₁) → (Fin k → D₂) → V₁ × (Fin s → D₁)
  | 0, p, _ => p
  | _ + 1, p, steps =>
    sWideWalkFrom sys (start + 1)
      (sWideTransition sys.outer sys.localInv sys.inner ⟨start % s, Nat.mod_lt start sys.width_pos⟩
        p (steps 0))
      (Fin.tail steps)

private theorem sWideWalkFrom_fst_eq (sys : SWideSystem V₁ D₁ D₂ s) (start : ℕ) {k : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin k → D₂) :
    (sWideWalkFrom sys start p steps).1 =
      sWideWordPerm sys.hasLocalInversion
        (sWideLabelSeq sys.inner sys.localInv sys.width_pos start p.2 steps) p.1 := by
  induction k generalizing start p with
  | zero => rfl
  | succ k ih =>
    simp only [sWideWalkFrom, ih, sWideTransition_fst, sWideTransition_snd, sWideWordPerm_succ,
      sWideLabelSeq_succ_zero]
    rfl

private theorem sWideWalkFrom_snoc (sys : SWideSystem V₁ D₁ D₂ s) (start : ℕ) {k : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin k → D₂) (d : D₂) :
    sWideWalkFrom sys start p (Fin.snoc steps d) =
      sWideTransition sys.outer sys.localInv sys.inner
        ⟨(start + k) % s, Nat.mod_lt _ sys.width_pos⟩
        (sWideWalkFrom sys start p steps) d := by
  induction k generalizing start p with
  | zero => simp only [sWideWalkFrom, add_zero, Fin.snoc_zero]
  | succ k ih =>
    have h0 : Fin.snoc (α := fun _ => D₂) steps d 0 = steps 0 :=
      Fin.snoc_castSucc (α := fun _ => D₂) d steps 0
    have htail : Fin.tail (Fin.snoc (α := fun _ => D₂) steps d) =
        Fin.snoc (α := fun _ => D₂) (Fin.tail steps) d := by
      funext r
      refine r.lastCases ?_ fun i => ?_
      · simp only [Fin.tail, Fin.snoc_last, Fin.succ_last]
      · simp only [Fin.tail, Fin.snoc_castSucc, Fin.succ_castSucc]
    rw [sWideWalkFrom, h0, htail, ih]
    have hidx : (⟨(start + 1 + k) % s, Nat.mod_lt _ sys.width_pos⟩ : Fin s) =
        ⟨(start + (k + 1)) % s, Nat.mod_lt _ sys.width_pos⟩ :=
      Fin.ext (by simp only [Nat.add_assoc, Nat.add_comm 1 k])
    rw [hidx, sWideWalkFrom]

/-- **Product-vector outer-vertex evolution**
[Ta-Shma, Section 6.1, Eq. (5), pp. 23-24][TaShma2017]: after `k` steps along `steps : Fin k → D₂`
from `(v, a)`, the outer vertex of `sWideWalkAt` is obtained by applying `sWideWordPerm` along the
extracted label sequence `sWideLabelSeq`. -/
theorem sWideWalkAt_fst_eq_sWideWordPerm (sys : SWideSystem V₁ D₁ D₂ s) {k : ℕ}
    (p : V₁ × (Fin s → D₁)) (steps : Fin k → D₂) :
    (sWideWalkAt sys p steps k).1 =
      sWideWordPerm sys.hasLocalInversion
        (sWideLabelSeq sys.inner sys.localInv sys.width_pos 0 p.2 steps) p.1 := by
  have heq : sWideWalkFrom sys 0 p steps = sWideWalkAt sys p steps k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨u, d, rfl⟩ : ∃ (u : Fin k → D₂) (d : D₂), steps = Fin.snoc u d :=
        ⟨Fin.init steps, steps (Fin.last k), (Fin.snoc_init_self steps).symm⟩
      rw [sWideWalkFrom_snoc, Nat.zero_add, ih, sWideWalkAt_snoc_succ]
  rw [← heq, sWideWalkFrom_fst_eq]

/-- Single-label signed step operator on `EuclideanSpace ℝ V₁` sending `u` to
`v ↦ χ (G.neighbor v g) * u (G.neighbor v g)`. -/
noncomputable def wordStepOp [Fintype V₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ) (g : D₁) :
    EuclideanSpace ℝ V₁ →L[ℝ] EuclideanSpace ℝ V₁ :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 fun v : V₁ => χ (G.neighbor v g) * u.ofLp (G.neighbor v g)
      map_add' u₁ u₂ := by
        ext v
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
      map_smul' c u := by
        ext v
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] }

/-- Evaluating `wordStepOp G χ g u` at `v`. -/
@[simp, scoped grind =]
theorem wordStepOp_apply_ofLp [Fintype V₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ) (g : D₁)
    (u : EuclideanSpace ℝ V₁) (v : V₁) :
    (wordStepOp G χ g u).ofLp v = χ (G.neighbor v g) * u.ofLp (G.neighbor v g) := by
  rfl

/-- Under `G.HasLocalInversion φ` and `|χ v| ≤ 1`, `wordStepOp G χ g` is a contraction. -/
theorem norm_wordStepOp_apply_le [Fintype V₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) (g : D₁)
    (u : EuclideanSpace ℝ V₁) :
    ‖wordStepOp G χ g u‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← WithLp.toLp_ofLp 2 (wordStepOp G χ g u), ← WithLp.toLp_ofLp 2 u,
    ← card_mul_expect_sq, ← card_mul_expect_sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : (𝔼 v : V₁, (χ (G.neighbor v g) * u.ofLp (G.neighbor v g)) ^ 2) ≤
      𝔼 v : V₁, u.ofLp (G.neighbor v g) ^ 2 := by
    refine expect_le_expect fun v _ => ?_
    rw [mul_pow, ← sq_abs (χ (G.neighbor v g))]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [abs_nonneg (χ (G.neighbor v g)), hχ (G.neighbor v g)])
  exact hle.trans_eq (hG.expect_comp_neighbor g fun v => u.ofLp v ^ 2)

/-- Averaging `wordStepOp G χ g` uniformly over `g : D₁` yields `walkOp G * diagSign χ`. -/
theorem expect_wordStepOp_apply [Fintype V₁] [Fintype D₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ)
    (u : EuclideanSpace ℝ V₁) :
    (𝔼 g : D₁, wordStepOp G χ g u) = (walkOp G * diagSign χ) u := by
  ext v
  rw [expect_univ, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply]
  simp only [Finset.sum_apply]
  rw [← expect_univ]
  simp only [wordStepOp_apply_ofLp, mul_apply_eq_comp, walkOp_apply_ofLp, walk_apply,
    diagSign_apply_ofLp]

/-- Signed outer-graph word operator `wordStepOp (γ 0) * ... * wordStepOp (γ (k - 1))` on
`EuclideanSpace ℝ V₁`. -/
noncomputable def sWideWordOp [Fintype V₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ) :
    {k : ℕ} → (Fin k → D₁) → (EuclideanSpace ℝ V₁ →L[ℝ] EuclideanSpace ℝ V₁)
  | 0, _ => 1
  | _ + 1, γ => wordStepOp G χ (γ 0) * sWideWordOp G χ (Fin.tail γ)

/-- The empty word acts as the identity operator. -/
@[simp, scoped grind =]
theorem sWideWordOp_zero [Fintype V₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ) (γ : Fin 0 → D₁) :
    sWideWordOp G χ γ = 1 := by
  rfl

/-- Unfolding `sWideWordOp` on a word of length `k + 1`. -/
theorem sWideWordOp_succ [Fintype V₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ) {k : ℕ}
    (γ : Fin (k + 1) → D₁) :
    sWideWordOp G χ γ = wordStepOp G χ (γ 0) * sWideWordOp G χ (Fin.tail γ) := by
  rfl

/-- With constant sign `χ = 1`, `sWideWordOp G 1 γ` acts by pullback along `sWideWordPerm hG γ`. -/
theorem sWideWordOp_one_apply_ofLp [Fintype V₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) {k : ℕ} (γ : Fin k → D₁) (u : EuclideanSpace ℝ V₁) (v : V₁) :
    (sWideWordOp G (fun _ => 1) γ u).ofLp v = u.ofLp (sWideWordPerm hG γ v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [sWideWordOp_succ, mul_apply_eq_comp, wordStepOp_apply_ofLp, one_mul, ih,
      sWideWordPerm_succ]

/-- Under `G.HasLocalInversion φ` and `|χ v| ≤ 1`, every word operator `sWideWordOp G χ γ` is a
contraction. -/
theorem norm_sWideWordOp_apply_le [Fintype V₁] {G : RotationMap V₁ D₁} {φ : D₁ → D₁}
    (hG : G.HasLocalInversion φ) {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {k : ℕ} (γ : Fin k → D₁)
    (u : EuclideanSpace ℝ V₁) :
    ‖sWideWordOp G χ γ u‖ ≤ ‖u‖ := by
  induction k with
  | zero => simp only [sWideWordOp_zero, one_apply_eq_self, le_refl]
  | succ k ih =>
    rw [sWideWordOp_succ, mul_apply_eq_comp]
    exact (norm_wordStepOp_apply_le hG hχ (γ 0) _).trans (ih (Fin.tail γ))

/-- Averaging `sWideWordOp G χ γ u` uniformly over all `γ : Fin k → D₁` yields
`((walkOp G * diagSign χ) ^ k) u`. -/
theorem expect_sWideWordOp_apply [Fintype V₁] [Fintype D₁] (G : RotationMap V₁ D₁) (χ : V₁ → ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ V₁) :
    (𝔼 γ : Fin k → D₁, sWideWordOp G χ γ u) = ((walkOp G * diagSign χ) ^ k) u := by
  induction k with
  | zero => simp only [sWideWordOp_zero, pow_zero, Fintype.expect_unique]
  | succ k ih =>
    rw [Fin.expect_univ_cons, pow_succ']
    have hstep : ∀ g : D₁,
        (𝔼 tail : Fin k → D₁, sWideWordOp G χ (Fin.cons g tail) u) =
          wordStepOp G χ g (((walkOp G * diagSign χ) ^ k) u) := fun g => by
      simp only [sWideWordOp_succ, Fin.cons_zero, Fin.tail_cons, mul_apply_eq_comp]
      rw [← ih, expect_univ]
      conv_rhs =>
        rw [expect_univ, ← smul_one_smul ℝ ((Fintype.card (Fin k → D₁) : ℚ≥0)⁻¹),
          map_smul, map_sum, smul_one_smul]
    simp only [hstep, expect_wordStepOp_apply, mul_apply_eq_comp]

/-- Adjoint identity between `(walkOp G * diagSign χ) ^ k` and `(diagSign χ * walkOp G) ^ k`. -/
theorem inner_walkOp_diagSign_pow_left [Fintype V₁] [Fintype D₁] (G : RotationMap V₁ D₁)
    (χ : V₁ → ℝ) (k : ℕ) (w u : EuclideanSpace ℝ V₁) :
    ⟪((walkOp G * diagSign χ) ^ k) w, u⟫ = ⟪w, ((diagSign χ * walkOp G) ^ k) u⟫ := by
  induction k generalizing w u with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, inner_walkOp_left, inner_diagSign_left, ih]

/-- **All-subintervals `ζ`-pseudorandomness** of an inner rotation map `H` on `Fin s → D₁` with
respect to `φ : D₁ → D₁`: `0 ≤ ζ` and for every subinterval `0 ≤ i < j ≤ s` and every fixed tuple
of inner steps `steps : Fin (j - i) → D₂`, the extracted label sequence
`sWideLabelSeq H φ _ i a steps` (for uniformly random `a : Fin s → D₁`) is within `L¹` distance
`ζ` of the uniform distribution on `Fin (j - i) → D₁`.

Note: [Ta-Shma, Section 6.2, Definition 25, p. 24][TaShma2017] states the definition only for
prefixes `i = 0`, whereas Theorem 27 (p. 25) and Lemma 28 (p. 27) invoke arbitrary subintervals
`0 ≤ i < j ≤ s`; `IsSubintervalPseudoRandom` formalizes the exact all-subintervals property. -/
def IsSubintervalPseudoRandom [Fintype D₁] [DecidableEq D₁]
    (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧
  ∀ (i j : ℕ) (hij : i < j) (hjs : j ≤ s) (steps : Fin (j - i) → D₂),
    (∑ γ : Fin (j - i) → D₁,
      |(𝔼 a : Fin s → D₁,
          if sWideLabelSeq H φ (Nat.lt_of_le_of_lt (Nat.zero_le i) (hij.trans_le hjs)) i a steps =
              γ
          then (1 : ℝ) else 0) -
        (Fintype.card (Fin (j - i) → D₁) : ℝ)⁻¹|) ≤ ζ

/-- Unfolding characterization of `IsSubintervalPseudoRandom`. -/
theorem isSubintervalPseudoRandom_iff [Fintype D₁] [DecidableEq D₁]
    (H : RotationMap (Fin s → D₁) D₂) (φ : D₁ → D₁) (ζ : ℝ) :
    IsSubintervalPseudoRandom H φ ζ ↔
      0 ≤ ζ ∧
      ∀ (i j : ℕ) (hij : i < j) (hjs : j ≤ s) (steps : Fin (j - i) → D₂),
        (∑ γ : Fin (j - i) → D₁,
          |(𝔼 a : Fin s → D₁,
              if sWideLabelSeq H φ (Nat.lt_of_le_of_lt (Nat.zero_le i) (hij.trans_le hjs)) i a
                  steps = γ
              then (1 : ℝ) else 0) -
            (Fintype.card (Fin (j - i) → D₁) : ℝ)⁻¹|) ≤ ζ :=
  Iff.rfl

/-- The pseudorandomness error `ζ` is nonnegative. -/
theorem IsSubintervalPseudoRandom.nonneg [Fintype D₁] [DecidableEq D₁]
    {H : RotationMap (Fin s → D₁) D₂} {φ : D₁ → D₁} {ζ : ℝ}
    (h : IsSubintervalPseudoRandom H φ ζ) : 0 ≤ ζ :=
  h.1

/-- `L¹` distance bound on any subinterval `i < j ≤ s` and any fixed inner step tuple `steps`. -/
theorem IsSubintervalPseudoRandom.l1_le [Fintype D₁] [DecidableEq D₁]
    {H : RotationMap (Fin s → D₁) D₂} {φ : D₁ → D₁} {ζ : ℝ}
    (h : IsSubintervalPseudoRandom H φ ζ) (hs : 0 < s) {i j : ℕ} (hij : i < j) (hjs : j ≤ s)
    (steps : Fin (j - i) → D₂) :
    (∑ γ : Fin (j - i) → D₁,
      |(𝔼 a : Fin s → D₁, if sWideLabelSeq H φ hs i a steps = γ then (1 : ℝ) else 0) -
        (Fintype.card (Fin (j - i) → D₁) : ℝ)⁻¹|) ≤ ζ :=
  h.2 i j hij hjs steps

/-- Monotonicity of `IsSubintervalPseudoRandom` in `ζ`. -/
theorem IsSubintervalPseudoRandom.mono [Fintype D₁] [DecidableEq D₁]
    {H : RotationMap (Fin s → D₁) D₂} {φ : D₁ → D₁} {ζ₁ ζ₂ : ℝ}
    (h : IsSubintervalPseudoRandom H φ ζ₁) (hle : ζ₁ ≤ ζ₂) :
    IsSubintervalPseudoRandom H φ ζ₂ :=
  ⟨h.1.trans hle, fun i j hij hjs steps => (h.2 i j hij hjs steps).trans hle⟩

end WordEvolutionAndPseudoRandom

section ParallelApproximation

variable {V₁ D₁ D₂ : Type*} {s : ℕ} [Fintype V₁] [Fintype D₁]

/-- **Fixed-word parallel-vector approximation**
[Ta-Shma, Section 6.2, Lemma 26, pp. 24-25][TaShma2017]: for any subinterval `0 ≤ i < j ≤ s` and
any fixed tuple `steps : Fin (j - i) → D₂`, the cloud-averaged inner product of `sWideWordOp`
differs from `⟪w, ((diagSign χ * walkOp G) ^ (j - i)) u⟫` by at most `ζ * ‖w‖ * ‖u‖`. -/
theorem abs_inner_sWideWord_sub_le (sys : SWideSystem V₁ D₁ D₂ s) [DecidableEq D₁]
    {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {ζ : ℝ}
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    {i j : ℕ} (hij : i < j) (hjs : j ≤ s) (steps : Fin (j - i) → D₂)
    (w u : EuclideanSpace ℝ V₁) :
    |(𝔼 a : Fin s → D₁,
        ⟪sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps) w, u⟫) -
      ⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫| ≤
      ζ * ‖w‖ * ‖u‖ := by
  have hexp_inner :
      (𝔼 a : Fin s → D₁,
        ⟪sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps) w, u⟫) =
      ⟪𝔼 a : Fin s → D₁,
        sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps) w, u⟫ := by
    conv_rhs =>
      rw [expect_univ, ← smul_one_smul ℝ ((Fintype.card (Fin s → D₁) : ℚ≥0)⁻¹),
        inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
    rw [expect_univ, NNRat.smul_def, NNRat.smul_def, mul_one]
  rw [hexp_inner, ← inner_walkOp_diagSign_pow_left, ← expect_sWideWordOp_apply,
    ← inner_sub_left]
  refine (abs_real_inner_le_norm _ u).trans ?_
  have havg := norm_expect_sub_uniform_le_l1
    (fun a : Fin s → D₁ => sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps)
    (fun γ : Fin (j - i) → D₁ => sWideWordOp sys.outer χ γ w)
    (fun γ => norm_sWideWordOp_apply_le sys.hasLocalInversion hχ γ w)
  have hl1 := hpr.l1_le sys.width_pos hij hjs steps
  exact mul_le_mul_of_nonneg_right
    (havg.trans (mul_le_mul_of_nonneg_right hl1 (norm_nonneg w))) (norm_nonneg u)

variable [Fintype D₂]

/-- Adjoint of `sWideBlockOp sys χ start k`: applies `L̇_{start}* * ... * L̇_{start+k-1}*`. -/
private noncomputable def sWideBlockOpAdj (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) :
    ℕ → ℕ → (EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)))
  | _, 0 => 1
  | start, k + 1 =>
    (cloudWalk V₁ sys.inner *
      sWideShiftOp sys.outer sys.localInv ⟨start % s, Nat.mod_lt start sys.width_pos⟩ *
      liftDiagSign (Fin s → D₁) χ) *
      sWideBlockOpAdj sys χ (start + 1) k

private theorem inner_sWideBlockOp_right (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    (start k : ℕ) (x y : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) :
    ⟪x, sWideBlockOp sys χ start k y⟫ = ⟪sWideBlockOpAdj sys χ start k x, y⟫ := by
  induction k generalizing start x y with
  | zero => simp only [sWideBlockOp_zero, sWideBlockOpAdj, one_apply_eq_self]
  | succ k ih =>
    have hsplit : sWideBlockOp sys χ start (k + 1) =
        sWideBlockOp sys χ (start + 1) k *
          sWideStepOp sys χ ⟨start % s, Nat.mod_lt start sys.width_pos⟩ := by
      have h := sWideBlockOp_add sys χ start 1 k
      rw [Nat.add_comm 1 k, sWideBlockOp_one] at h
      exact h
    rw [hsplit, mul_apply_eq_comp, ih (start + 1) x, sWideBlockOpAdj, mul_apply_eq_comp,
      real_inner_comm, inner_sWideStepOp_left, real_inner_comm]

private theorem sWideBlockOpAdj_liftVec_apply_ofLp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    (start k : ℕ) (w : EuclideanSpace ℝ V₁) (p : V₁ × (Fin s → D₁)) :
    (sWideBlockOpAdj sys χ start k (liftVec (Fin s → D₁) w)).ofLp p =
      𝔼 steps : Fin k → D₂,
        (sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos start p.2 steps) w).ofLp p.1 := by
  induction k generalizing start p with
  | zero =>
    simp only [sWideBlockOpAdj, one_apply_eq_self, liftVec_apply_ofLp,
      sWideWordOp_zero, Fintype.expect_unique]
  | succ k ih =>
    rw [sWideBlockOpAdj, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      cloudWalk_apply_ofLp, walk_apply]
    simp only [sWideShiftOp_apply_ofLp, liftDiagSign_apply_ofLp, sWideStep_fst, sWideStep_snd, ih,
      mul_expect]
    rw [Fin.expect_univ_cons]
    refine expect_congr rfl fun d _ => expect_congr rfl fun tail _ => ?_
    simp only [sWideWordOp_succ, mul_apply_eq_comp, wordStepOp_apply_ofLp, sWideLabelSeq_succ_zero,
      Fin.cons_zero]
    rfl

/-- Exact inner-product representation of `sWideBlockOp` between fiber-constant vectors as the
double expectation of `sWideWordOp` over inner step tuples and starting clouds. -/
theorem inner_liftVec_sWideBlockOp_eq (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    (start k : ℕ) (w u : EuclideanSpace ℝ V₁) :
    ⟪liftVec (Fin s → D₁) w, sWideBlockOp sys χ start k (liftVec (Fin s → D₁) u)⟫ =
      (Fintype.card (Fin s → D₁) : ℝ) *
        𝔼 steps : Fin k → D₂, 𝔼 a : Fin s → D₁,
          ⟪sWideWordOp sys.outer χ
            (sWideLabelSeq sys.inner sys.localInv sys.width_pos start a steps) w, u⟫ := by
  rw [inner_sWideBlockOp_right, ← card_mul_expect_mul_ofLp, Fintype.card_prod, Nat.cast_mul,
    Fintype.expect_prod_type]
  simp only [sWideBlockOpAdj_liftVec_apply_ofLp, liftVec_apply_ofLp, expect_mul]
  rw [expect_comm]
  have hswap : (𝔼 a : Fin s → D₁, 𝔼 v : V₁, 𝔼 steps : Fin k → D₂,
      (sWideWordOp sys.outer χ
        (sWideLabelSeq sys.inner sys.localInv sys.width_pos start a steps) w).ofLp v * u.ofLp v) =
      𝔼 steps : Fin k → D₂, 𝔼 a : Fin s → D₁, 𝔼 v : V₁,
        (sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos start a steps) w).ofLp v *
          u.ofLp v := by
    rw [expect_congr rfl fun a _ => expect_comm _ _ _, expect_comm]
  rw [hswap, mul_assoc, mul_left_comm (Fintype.card V₁ : ℝ)]
  congr 1
  rw [mul_expect]
  refine expect_congr rfl fun steps _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun a _ => ?_
  exact card_mul_expect_mul_ofLp
    (sWideWordOp sys.outer χ (sWideLabelSeq sys.inner sys.localInv sys.width_pos start a steps) w) u

/-- **Block parallel-vector approximation**
[Ta-Shma, Section 6.2, Theorem 27, p. 25][TaShma2017]: on any subinterval `0 ≤ i < j ≤ s` of a
system with positive inner degree `[Nonempty D₂]`, the inner product of `sWideBlockOp sys χ i (j-i)`
on parallel vectors `liftVec _ w`, `liftVec _ u` approximates
`|Fin s → D₁| * ⟪w, ((diagSign χ * walkOp G) ^ (j - i)) u⟫` within
`ζ * ‖liftVec _ w‖ * ‖liftVec _ u‖`. -/
theorem abs_inner_sWideBlock_sub_le [Nonempty D₂] (sys : SWideSystem V₁ D₁ D₂ s) [DecidableEq D₁]
    {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {ζ : ℝ}
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    {i j : ℕ} (hij : i < j) (hjs : j ≤ s) (w u : EuclideanSpace ℝ V₁) :
    |⟪liftVec (Fin s → D₁) w,
        sWideBlockOp sys χ i (j - i) (liftVec (Fin s → D₁) u)⟫ -
      (Fintype.card (Fin s → D₁) : ℝ) *
        ⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫| ≤
      ζ * ‖liftVec (Fin s → D₁) w‖ * ‖liftVec (Fin s → D₁) u‖ := by
  rw [inner_liftVec_sWideBlockOp_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    mul_assoc ζ, norm_liftVec_mul_norm_liftVec]
  have hmul : ζ * ((Fintype.card (Fin s → D₁) : ℝ) * ‖w‖ * ‖u‖) =
      (Fintype.card (Fin s → D₁) : ℝ) * (ζ * ‖w‖ * ‖u‖) := by ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hsub :
      (𝔼 steps : Fin (j - i) → D₂, 𝔼 a : Fin s → D₁,
        ⟪sWideWordOp sys.outer χ
          (sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps) w, u⟫) -
        ⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫ =
      𝔼 steps : Fin (j - i) → D₂,
        ((𝔼 a : Fin s → D₁,
          ⟪sWideWordOp sys.outer χ
            (sWideLabelSeq sys.inner sys.localInv sys.width_pos i a steps) w, u⟫) -
          ⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫) := by
    rw [expect_sub_distrib, Fintype.expect_const]
  rw [hsub]
  exact (abs_expect_le _ _).trans <|
    expect_le univ_nonempty fun steps _ => abs_inner_sWideWord_sub_le sys hχ hpr hij hjs steps w u

/-- **Parallel-to-parallel subinterval block norm bound**: for every subinterval `0 ≤ i < j ≤ s`,
`‖fiberParProj _ _ * sWideBlockOp sys χ i (j - i) * fiberParProj _ _‖` is at most
`(|𝔼 v, χ v| + 2 * λ(G)) ^ ((j - i) / 2) + ζ`. -/
theorem norm_fiberParProj_sWideBlockOp_le (sys : SWideSystem V₁ D₁ D₂ s) [DecidableEq D₁]
    {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {ζ : ℝ}
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    {i j : ℕ} (hij : i < j) (hjs : j ≤ s) :
    ‖fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
      fiberParProj V₁ (Fin s → D₁)‖ ≤
      (|𝔼 v, χ v| + 2 * sys.outer.spectralExpansion) ^ ((j - i) / 2) + ζ := by
  have hc : 0 ≤ (|𝔼 v, χ v| + 2 * sys.outer.spectralExpansion) ^ ((j - i) / 2) + ζ :=
    add_nonneg (pow_nonneg (by positivity) _) hpr.nonneg
  rcases isEmpty_or_nonempty D₂ with _ | _
  · have hzero : sWideBlockOp sys χ i (j - i) = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hij)
      rw [hk, sWideBlockOp_succ, sWideStepOp_eq]
      ext x p
      simp only [mul_apply_eq_comp, liftDiagSign_apply_ofLp, sWideShiftOp_apply_ofLp,
        cloudWalk_apply_ofLp, walk_apply, univ_eq_empty, expect_empty, mul_zero]
      rfl
    rw [hzero, mul_zero, zero_mul, norm_zero]
    exact hc
  refine opNorm_le_of_abs_inner_le hc fun x y => ?_
  have hinner :
      ⟪y, (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
        fiberParProj V₁ (Fin s → D₁)) x⟫ =
        ⟪liftVec (Fin s → D₁) (fiberAvg y),
          sWideBlockOp sys χ i (j - i) (liftVec (Fin s → D₁) (fiberAvg x))⟫ := by
    simp only [mul_apply_eq_comp]
    rw [← inner_fiberParProj_left, fiberParProj_apply_eq_liftVec, fiberParProj_apply_eq_liftVec]
  rw [hinner]
  set w := fiberAvg y
  set u := fiberAvg x
  set M := (Fintype.card (Fin s → D₁) : ℝ) *
      ⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫
  have hdiff := abs_inner_sWideBlock_sub_le sys hχ hpr hij hjs w u
  have hmain : |M| ≤ (|𝔼 v, χ v| + 2 * sys.outer.spectralExpansion) ^ ((j - i) / 2) *
      ‖liftVec (Fin s → D₁) w‖ * ‖liftVec (Fin s → D₁) u‖ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc _ ‖liftVec _ w‖,
      norm_liftVec_mul_norm_liftVec]
    have hpow := norm_diagSign_walk_pow_le sys.outer hχ (j - i)
    have hin : |⟪w, ((diagSign χ * walkOp sys.outer) ^ (j - i)) u⟫| ≤
        (|𝔼 v, χ v| + 2 * sys.outer.spectralExpansion) ^ ((j - i) / 2) * ‖w‖ * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right hpow (norm_nonneg u)))
          (norm_nonneg w)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg _)).trans_eq (by ring)
  have htri : |⟪liftVec (Fin s → D₁) w,
      sWideBlockOp sys χ i (j - i) (liftVec (Fin s → D₁) u)⟫| ≤
      ((|𝔼 v, χ v| + 2 * sys.outer.spectralExpansion) ^ ((j - i) / 2) + ζ) *
        ‖liftVec (Fin s → D₁) w‖ * ‖liftVec (Fin s → D₁) u‖ := by
    linarith [abs_sub_abs_le_abs_sub
      ⟪liftVec (Fin s → D₁) w, sWideBlockOp sys χ i (j - i) (liftVec (Fin s → D₁) u)⟫ M]
  exact htri.trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_fiberParProj_apply_le y) hc)
      (norm_fiberParProj_apply_le x) (norm_nonneg _) (mul_nonneg hc (norm_nonneg y))

end ParallelApproximation

section TelescopingAndContraction

variable {V₁ D₁ D₂ : Type*} {s : ℕ} [Fintype V₁] [Fintype D₁] [Fintype D₂]

/-- Contiguous product of perpendicular-projected `s`-wide steps
`(L̇_{(start + len - 1) mod s} * P_⊥) * ... * (L̇_{start mod s} * P_⊥)`. -/
noncomputable def sWidePerpBlockOp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start : ℕ) :
    ℕ → (EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ] EuclideanSpace ℝ (V₁ × (Fin s → D₁)))
  | 0 => 1
  | len + 1 =>
    sWideStepOp sys χ ⟨(start + len) % s, Nat.mod_lt _ sys.width_pos⟩ *
      fiberPerpProj V₁ (Fin s → D₁) * sWidePerpBlockOp sys χ start len

/-- A zero-length perpendicular block is the identity. -/
@[simp, scoped grind =]
theorem sWidePerpBlockOp_zero (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start : ℕ) :
    sWidePerpBlockOp sys χ start 0 = 1 := by
  rfl

/-- Extending a perpendicular block prepends `sWideStepOp * fiberPerpProj`. -/
theorem sWidePerpBlockOp_succ (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (start len : ℕ) :
    sWidePerpBlockOp sys χ start (len + 1) =
      sWideStepOp sys χ ⟨(start + len) % s, Nat.mod_lt _ sys.width_pos⟩ *
        fiberPerpProj V₁ (Fin s → D₁) * sWidePerpBlockOp sys χ start len := by
  rfl

/-- Each perpendicular-projected step `sWideStepOp sys χ j * fiberPerpProj` contracts by
`sys.inner.spectralExpansion`. -/
theorem norm_sWideStepOp_fiberPerpProj_le (sys : SWideSystem V₁ D₁ D₂ s) {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) (j : Fin s) :
    ‖sWideStepOp sys χ j * fiberPerpProj V₁ (Fin s → D₁)‖ ≤ sys.inner.spectralExpansion := by
  rw [sWideStepOp_eq, mul_assoc]
  have h12 : ‖liftDiagSign (Fin s → D₁) χ * sWideShiftOp sys.outer sys.localInv j‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_liftDiagSign_le_one hχ)
        (norm_sWideShiftOp_le_one sys.hasLocalInversion j)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul h12 (norm_cloudWalk_fiberPerpProj_le sys.inner)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

scoped grind_pattern norm_sWideStepOp_fiberPerpProj_le =>
  ‖sWideStepOp sys χ j * fiberPerpProj V₁ (Fin s → D₁)‖

/-- A length-`len` perpendicular block has operator norm at most
`sys.inner.spectralExpansion ^ len`. -/
theorem norm_sWidePerpBlockOp_le (sys : SWideSystem V₁ D₁ D₂ s) {χ : V₁ → ℝ}
    (hχ : ∀ v, |χ v| ≤ 1) (start len : ℕ) :
    ‖sWidePerpBlockOp sys χ start len‖ ≤ sys.inner.spectralExpansion ^ len := by
  induction len with
  | zero =>
    rw [sWidePerpBlockOp_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ len ih =>
    rw [sWidePerpBlockOp_succ, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul (norm_sWideStepOp_fiberPerpProj_le sys hχ _) ih (norm_nonneg _)
        sys.inner.spectralExpansion_nonneg

scoped grind_pattern norm_sWidePerpBlockOp_le => ‖sWidePerpBlockOp sys χ start len‖

/-- Right-to-left expansion of `sWideBlockOp sys χ 0 m` by the first parallel projection. -/
private theorem sWideBlockOp_eq_first_par (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) (m : ℕ) :
    sWideBlockOp sys χ 0 m =
      sWidePerpBlockOp sys χ 0 m +
        ∑ i ∈ range m,
          sWideBlockOp sys χ i (m - i) * fiberParProj V₁ (Fin s → D₁) *
            sWidePerpBlockOp sys χ 0 i := by
  induction m with
  | zero => simp only [sWideBlockOp_zero, sWidePerpBlockOp_zero, range_zero, sum_empty, add_zero]
  | succ m ih =>
    rw [sWideBlockOp_succ, Nat.zero_add, ih, mul_add, mul_sum, sum_range_succ]
    set Lm := sWideStepOp sys χ ⟨m % s, Nat.mod_lt m sys.width_pos⟩
    have hsplit : Lm * sWidePerpBlockOp sys χ 0 m =
        sWidePerpBlockOp sys χ 0 (m + 1) +
          sWideBlockOp sys χ m (m + 1 - m) * fiberParProj V₁ (Fin s → D₁) *
            sWidePerpBlockOp sys χ 0 m := by
      conv_lhs => rw [← mul_one Lm, ← fiberParProj_add_fiberPerpProj, add_comm, mul_add, add_mul]
      rw [sWidePerpBlockOp_succ, Nat.zero_add, Nat.add_sub_cancel_left, sWideBlockOp_one]
    have hsum : (∑ i ∈ range m,
          Lm * (sWideBlockOp sys χ i (m - i) * fiberParProj V₁ (Fin s → D₁) *
            sWidePerpBlockOp sys χ 0 i)) =
        ∑ i ∈ range m,
          sWideBlockOp sys χ i (m + 1 - i) * fiberParProj V₁ (Fin s → D₁) *
            sWidePerpBlockOp sys χ 0 i :=
      sum_congr rfl fun i hi => by
        have him : i < m := mem_range.1 hi
        rw [show m + 1 - i = (m - i) + 1 by omega, sWideBlockOp_succ,
          show i + (m - i) = m by omega, ← mul_assoc, ← mul_assoc]
    rw [hsplit, hsum, add_assoc, add_comm (sWideBlockOp sys χ m _ * _ * _)]

/-- Left-to-right expansion of `sWideBlockOp sys χ i (m - i) * fiberParProj` (`i < m`) by the
last parallel projection before `m`. -/
private theorem sWideBlockOp_mul_par_eq_last_par (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    {i m : ℕ} (hi : i < m) :
    sWideBlockOp sys χ i (m - i) * fiberParProj V₁ (Fin s → D₁) =
      sWidePerpBlockOp sys χ (i + 1) (m - (i + 1)) *
        sWideStepOp sys χ ⟨i % s, Nat.mod_lt i sys.width_pos⟩ * fiberParProj V₁ (Fin s → D₁) +
      ∑ j ∈ Ico (i + 1) m,
        sWidePerpBlockOp sys χ (j + 1) (m - (j + 1)) *
          sWideStepOp sys χ ⟨j % s, Nat.mod_lt j sys.width_pos⟩ *
          (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
            fiberParProj V₁ (Fin s → D₁)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
    · simp only [Nat.add_sub_cancel_left, sWideBlockOp_one, Nat.sub_self, sWidePerpBlockOp_zero,
        one_mul, Ico_self, sum_empty, add_zero]
    · set Lm := sWideStepOp sys χ ⟨m % s, Nat.mod_lt m sys.width_pos⟩
      have hstep : sWideBlockOp sys χ i (m + 1 - i) * fiberParProj V₁ (Fin s → D₁) =
          (Lm * fiberPerpProj V₁ (Fin s → D₁)) *
              (sWideBlockOp sys χ i (m - i) * fiberParProj V₁ (Fin s → D₁)) +
            Lm * (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (m - i) *
              fiberParProj V₁ (Fin s → D₁)) := by
        rw [show m + 1 - i = (m - i) + 1 by omega, sWideBlockOp_succ,
          show i + (m - i) = m by omega, mul_assoc]
        conv_lhs =>
          change Lm * (sWideBlockOp sys χ i (m - i) * fiberParProj V₁ (Fin s → D₁))
          rw [← mul_one Lm, ← fiberParProj_add_fiberPerpProj, add_comm, mul_add, add_mul]
        simp only [mul_assoc]
      have hperp : ∀ k, k ≤ m → (Lm * fiberPerpProj V₁ (Fin s → D₁)) *
          sWidePerpBlockOp sys χ k (m - k) = sWidePerpBlockOp sys χ k (m + 1 - k) := fun k hk => by
        rw [show m + 1 - k = (m - k) + 1 by omega, sWidePerpBlockOp_succ,
          show k + (m - k) = m by omega]
      rw [hstep, ih him, mul_add, mul_sum, ← mul_assoc, ← mul_assoc, hperp (i + 1) him,
        sum_Ico_succ_top (by omega : i + 1 ≤ m), add_assoc]
      congr 1
      simp only [Nat.sub_self, sWidePerpBlockOp_zero, one_mul, Lm]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_assoc (Lm * _), ← mul_assoc (Lm * _), hperp (j + 1) (mem_Ico.1 hj).2]

/-- **Parallel/perpendicular telescoping decomposition (operator form)**
[Ta-Shma, Section 6.3, Lemma 28, pp. 26-27][TaShma2017]: `sWideCycleOp sys χ` decomposes into the
all-perpendicular word `sWidePerpBlockOp sys χ 0 s`, the `s` single-parallel words, and the
`s * (s - 1) / 2` pairwise subinterval terms `P_‖ * sWideBlockOp sys χ i (j - i) * P_‖`
(`0 ≤ i < j < s`). -/
theorem sWideCycleOp_eq_decomp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ) :
    sWideCycleOp sys χ =
      sWidePerpBlockOp sys χ 0 s +
        (∑ i ∈ range s,
          sWidePerpBlockOp sys χ (i + 1) (s - (i + 1)) *
            sWideStepOp sys χ ⟨i % s, Nat.mod_lt i sys.width_pos⟩ *
            fiberParProj V₁ (Fin s → D₁) * sWidePerpBlockOp sys χ 0 i) +
        ∑ i ∈ range s, ∑ j ∈ Ico (i + 1) s,
          sWidePerpBlockOp sys χ (j + 1) (s - (j + 1)) *
            sWideStepOp sys χ ⟨j % s, Nat.mod_lt j sys.width_pos⟩ *
            (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
              fiberParProj V₁ (Fin s → D₁)) *
            sWidePerpBlockOp sys χ 0 i := by
  rw [sWideCycleOp_eq, sWideBlockOp_eq_first_par sys χ s, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sWideBlockOp_mul_par_eq_last_par sys χ (mem_range.1 hi), add_mul, sum_mul]

/-- **Parallel/perpendicular telescoping decomposition (inner-product form)**
[Ta-Shma, Section 6.3, Lemma 28, pp. 26-27][TaShma2017]. -/
theorem inner_sWideCycle_eq_decomp (sys : SWideSystem V₁ D₁ D₂ s) (χ : V₁ → ℝ)
    (y x : EuclideanSpace ℝ (V₁ × (Fin s → D₁))) :
    ⟪y, sWideCycleOp sys χ x⟫ =
      ⟪y, sWidePerpBlockOp sys χ 0 s x⟫ +
        (∑ i ∈ range s,
          ⟪y, (sWidePerpBlockOp sys χ (i + 1) (s - (i + 1)) *
            sWideStepOp sys χ ⟨i % s, Nat.mod_lt i sys.width_pos⟩ *
            fiberParProj V₁ (Fin s → D₁) * sWidePerpBlockOp sys χ 0 i) x⟫) +
        ∑ i ∈ range s, ∑ j ∈ Ico (i + 1) s,
          ⟪y, (sWidePerpBlockOp sys χ (j + 1) (s - (j + 1)) *
            sWideStepOp sys χ ⟨j % s, Nat.mod_lt j sys.width_pos⟩ *
            (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
              fiberParProj V₁ (Fin s → D₁)) *
            sWidePerpBlockOp sys χ 0 i) x⟫ := by
  rw [sWideCycleOp_eq_decomp]
  have hadd : ∀ A B : EuclideanSpace ℝ (V₁ × (Fin s → D₁)) →L[ℝ]
      EuclideanSpace ℝ (V₁ × (Fin s → D₁)), (A + B) x = A x + B x := fun _ _ => rfl
  simp only [hadd, FunLike.coe_sum, Finset.sum_apply, inner_add_right, inner_sum]

/-- Submultiplicativity for a product of four continuous linear endomorphisms. -/
private theorem opNorm_mul4_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C D : E →L[ℝ] E) {a b c d : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ d) :
    ‖A * B * C * D‖ ≤ a * b * c * d := by
  have hAB : ‖A * B‖ ≤ a * b :=
    (ContinuousLinearMap.opNorm_comp_le A B).trans
      (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg A).trans hA))
  have hABC : ‖A * B * C‖ ≤ a * b * c :=
    (ContinuousLinearMap.opNorm_comp_le (A * B) C).trans
      (mul_le_mul hAB hC (norm_nonneg _) ((norm_nonneg (A * B)).trans hAB))
  exact (ContinuousLinearMap.opNorm_comp_le (A * B * C) D).trans
    (mul_le_mul hABC hD (norm_nonneg _) ((norm_nonneg (A * B * C)).trans hABC))

/-- Counting pairs `0 ≤ i < j < n` in `ℝ`: `∑ i ∈ range n, ((n - (i + 1) : ℕ) : ℝ) = n*(n-1)/2`. -/
private theorem sum_range_sub_succ_eq (n : ℕ) :
    (∑ i ∈ range n, ((n - (i + 1) : ℕ) : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
  induction n with
  | zero => simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul, zero_div]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ih]
    push_cast
    ring

/-- **Main `s`-wide spectral contraction theorem (sharper `s - 2` exponent)**
[Ta-Shma, Section 6.3, Theorem 24, pp. 23, 27][TaShma2017]: for `2 ≤ s`, `|χ v| ≤ 1`, a
`ζ`-pseudorandom inner graph `sys.inner`, and outer expansion balancing
`|𝔼 v, χ v| + 2 * λ(G) ≤ λ(H) ^ 2`, the `s`-step cycle operator satisfies
`‖sWideCycleOp sys χ‖ ≤ λ(H) ^ s + s * λ(H) ^ (s - 1) + (s * (s - 1) / 2) * (λ(H) ^ (s - 2) + ζ)`.
-/
theorem opNorm_sWideCycle_le_sharp (sys : SWideSystem V₁ D₁ D₂ s) [DecidableEq D₁]
    (hs : 2 ≤ s) {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {ζ : ℝ}
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    (hbal : |𝔼 v, χ v| + 2 * sys.outer.spectralExpansion ≤ sys.inner.spectralExpansion ^ 2) :
    ‖sWideCycleOp sys χ‖ ≤
      sys.inner.spectralExpansion ^ s +
        s * sys.inner.spectralExpansion ^ (s - 1) +
        (s : ℝ) * (s - 1) / 2 * (sys.inner.spectralExpansion ^ (s - 2) + ζ) := by
  set l₂ := sys.inner.spectralExpansion
  have hl0 : 0 ≤ l₂ := sys.inner.spectralExpansion_nonneg
  have hl1 : l₂ ≤ 1 := sys.inner.spectralExpansion_le_one
  have hsingle : ∀ i ∈ range s,
      ‖sWidePerpBlockOp sys χ (i + 1) (s - (i + 1)) *
        sWideStepOp sys χ ⟨i % s, Nat.mod_lt i sys.width_pos⟩ *
        fiberParProj V₁ (Fin s → D₁) * sWidePerpBlockOp sys χ 0 i‖ ≤ l₂ ^ (s - 1) := by
    intro i hi
    have his : i < s := mem_range.1 hi
    have h4 := opNorm_mul4_le _ _ _ _
      (norm_sWidePerpBlockOp_le sys hχ (i + 1) (s - (i + 1)))
      (norm_sWideStepOp_le_one sys hχ ⟨i % s, Nat.mod_lt i sys.width_pos⟩)
      (norm_fiberParProj_le_one (V₁ := V₁) (V₂ := Fin s → D₁))
      (norm_sWidePerpBlockOp_le sys hχ 0 i)
    refine h4.trans_eq ?_
    rw [mul_one, mul_one, ← pow_add]
    congr 1
    omega
  have hpair : ∀ i ∈ range s, ∀ j ∈ Ico (i + 1) s,
      ‖sWidePerpBlockOp sys χ (j + 1) (s - (j + 1)) *
        sWideStepOp sys χ ⟨j % s, Nat.mod_lt j sys.width_pos⟩ *
        (fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
          fiberParProj V₁ (Fin s → D₁)) *
        sWidePerpBlockOp sys χ 0 i‖ ≤ l₂ ^ (s - 2) + ζ := by
    intro i _ j hj
    have hij : i < j := (mem_Ico.1 hj).1
    have hjs : j < s := (mem_Ico.1 hj).2
    have hmid : ‖fiberParProj V₁ (Fin s → D₁) * sWideBlockOp sys χ i (j - i) *
        fiberParProj V₁ (Fin s → D₁)‖ ≤ l₂ ^ (2 * ((j - i) / 2)) + ζ := by
      refine (norm_fiberParProj_sWideBlockOp_le sys hχ hpr hij hjs.le).trans ?_
      rw [pow_mul]
      gcongr
    have h4 := opNorm_mul4_le _ _ _ _
      (norm_sWidePerpBlockOp_le sys hχ (j + 1) (s - (j + 1)))
      (norm_sWideStepOp_le_one sys hχ ⟨j % s, Nat.mod_lt j sys.width_pos⟩)
      hmid (norm_sWidePerpBlockOp_le sys hχ 0 i)
    refine h4.trans ?_
    have hrew : l₂ ^ (s - (j + 1)) * 1 * (l₂ ^ (2 * ((j - i) / 2)) + ζ) * l₂ ^ i =
        l₂ ^ (s - (j + 1) + i + 2 * ((j - i) / 2)) + l₂ ^ (s - (j + 1) + i) * ζ := by
      rw [mul_one, pow_add, pow_add]
      ring
    rw [hrew]
    exact add_le_add (pow_le_pow_of_le_one hl0 hl1 (by omega))
      (mul_le_of_le_one_left hpr.nonneg (pow_le_one₀ hl0 hl1))
  rw [sWideCycleOp_eq_decomp]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · refine add_le_add (norm_sWidePerpBlockOp_le sys hχ 0 s) ?_
    exact (norm_sum_le _ _).trans <| (sum_le_sum hsingle).trans_eq <| by
      simp only [sum_const, card_range, nsmul_eq_mul]
  · calc ‖∑ i ∈ range s, ∑ j ∈ Ico (i + 1) s, _‖
        ≤ ∑ i ∈ range s, ∑ j ∈ Ico (i + 1) s, ‖_‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i ∈ range s, ∑ _j ∈ Ico (i + 1) s, (l₂ ^ (s - 2) + ζ) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
      _ = (s : ℝ) * (s - 1) / 2 * (l₂ ^ (s - 2) + ζ) := by
          simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, ← sum_mul, sum_range_sub_succ_eq]

/-- **Literal Ta-Shma `s`-wide spectral contraction theorem**
[Ta-Shma, Section 4, Theorem 18(5) and Section 6.3, Theorem 24, pp. 18, 23, 27][TaShma2017]:
for `3 ≤ s`, `|χ v| ≤ 1`, a `ζ`-pseudorandom inner graph `sys.inner`, and
`|𝔼 v, χ v| + 2 * λ(G) ≤ λ(H) ^ 2`,
`‖sWideCycleOp sys χ‖ ≤ λ(H) ^ s + s * λ(H) ^ (s - 1) + s ^ 2 * (λ(H) ^ (s - 3) + ζ)`. -/
theorem opNorm_sWideCycle_le (sys : SWideSystem V₁ D₁ D₂ s) [DecidableEq D₁]
    (hs : 3 ≤ s) {χ : V₁ → ℝ} (hχ : ∀ v, |χ v| ≤ 1) {ζ : ℝ}
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    (hbal : |𝔼 v, χ v| + 2 * sys.outer.spectralExpansion ≤ sys.inner.spectralExpansion ^ 2) :
    ‖sWideCycleOp sys χ‖ ≤
      sys.inner.spectralExpansion ^ s +
        s * sys.inner.spectralExpansion ^ (s - 1) +
        (s : ℝ) ^ 2 * (sys.inner.spectralExpansion ^ (s - 3) + ζ) := by
  refine (opNorm_sWideCycle_le_sharp sys (by omega) hχ hpr hbal).trans ?_
  have hl0 : 0 ≤ sys.inner.spectralExpansion := sys.inner.spectralExpansion_nonneg
  have hl1 : sys.inner.spectralExpansion ≤ 1 := sys.inner.spectralExpansion_le_one
  have hpow : sys.inner.spectralExpansion ^ (s - 2) ≤ sys.inner.spectralExpansion ^ (s - 3) :=
    pow_le_pow_of_le_one hl0 hl1 (by omega)
  have hcoef : (s : ℝ) * (s - 1) / 2 ≤ (s : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hpos : 0 ≤ sys.inner.spectralExpansion ^ (s - 2) + ζ :=
    add_nonneg (pow_nonneg hl0 _) hpr.nonneg
  have hterm : (s : ℝ) * (s - 1) / 2 * (sys.inner.spectralExpansion ^ (s - 2) + ζ) ≤
      (s : ℝ) ^ 2 * (sys.inner.spectralExpansion ^ (s - 3) + ζ) :=
    mul_le_mul hcoef (add_le_add hpow le_rfl) hpos (sq_nonneg _)
  linarith

end TelescopingAndContraction

section CoordwisePseudoRandom

variable {D₁ D₂ : Type*} {s : ℕ}

/-- An inner rotation map `H` on `Fin s → D₁` has *coordinatewise steps* when each edge label
`d : D₂` acts independently on every coordinate `r : Fin s` by a bijection of `D₁`
(generalizing Abelian Cayley graphs on `(Fin s → D₁)` in
[Ta-Shma, Section 7, Lemma 29, p. 28][TaShma2017]). -/
def HasCoordwiseSteps (H : RotationMap (Fin s → D₁) D₂) : Prop :=
  ∀ (d : D₂) (r : Fin s), ∃ σ : Equiv.Perm D₁, ∀ a : Fin s → D₁, H.neighbor a d r = σ (a r)

/-- Unfolding characterization of `HasCoordwiseSteps`. -/
theorem hasCoordwiseSteps_iff (H : RotationMap (Fin s → D₁) D₂) :
    H.HasCoordwiseSteps ↔
      ∀ (d : D₂) (r : Fin s), ∃ σ : Equiv.Perm D₁, ∀ a : Fin s → D₁, H.neighbor a d r = σ (a r) :=
  Iff.rfl

/-- Constructor for `HasCoordwiseSteps` from an explicit family of coordinate permutations. -/
theorem HasCoordwiseSteps.of_neighbor_eq {H : RotationMap (Fin s → D₁) D₂}
    (σ : D₂ → Fin s → Equiv.Perm D₁) (h : ∀ a d r, H.neighbor a d r = σ d r (a r)) :
    H.HasCoordwiseSteps :=
  fun d r => ⟨σ d r, fun a => h a d r⟩

/-- The self-loop graph `loops (Fin s → D₁) Unit` has coordinatewise steps. -/
theorem hasCoordwiseSteps_loops : (loops (Fin s → D₁) Unit).HasCoordwiseSteps :=
  HasCoordwiseSteps.of_neighbor_eq (fun _ _ => Equiv.refl D₁) fun _ _ _ => rfl

/-- Under `HasCoordwiseSteps H`, on any subinterval `i + k ≤ s`, each extracted label
`sWideLabelSeq H φ hs i a steps t` depends only on `a ⟨i + t, _⟩` via a bijection independent of
`a`. -/
private theorem sWideLabelSeq_eq_coordPerm_of_hasCoordwiseSteps
    {H : RotationMap (Fin s → D₁) D₂} (hH : H.HasCoordwiseSteps) (φ : D₁ → D₁) (hs : 0 < s)
    {i k : ℕ} (hik : i + k ≤ s) (steps : Fin k → D₂) :
    ∃ π : (t : Fin k) → Equiv.Perm D₁, ∀ (a : Fin s → D₁) (t : Fin k),
      sWideLabelSeq H φ hs i a steps t = π t (a ⟨i + t.val, by omega⟩) := by
  induction k generalizing i with
  | zero => exact ⟨fun t => t.elim0, fun _ t => t.elim0⟩
  | succ k ih =>
    choose σ hσ using hH (steps 0)
    obtain ⟨π', hπ'⟩ := ih (i := i + 1) (by omega) (Fin.tail steps)
    have hc₀ : (⟨i % s, Nat.mod_lt i hs⟩ : Fin s) = ⟨i, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    let π : (t : Fin (k + 1)) → Equiv.Perm D₁ :=
      Fin.cases (σ ⟨i, by omega⟩) fun r => (σ ⟨i + 1 + r.val, by omega⟩).trans (π' r)
    refine ⟨π, fun a t => ?_⟩
    refine Fin.cases ?_ (fun r => ?_) t
    · simp only [sWideLabelSeq_succ_zero, π, Fin.cases_zero, Fin.val_zero, add_zero]
      rw [hc₀, hσ]
    · simp only [sWideLabelSeq_succ_succ, π, Fin.cases_succ, Equiv.trans_apply]
      rw [hπ']
      have hne : (⟨i + 1 + r.val, by omega⟩ : Fin s) ≠ ⟨i % s, Nat.mod_lt i hs⟩ := by
        rw [hc₀]
        intro heq
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      rw [coordInv_apply_ne φ hne, hσ]
      have hfin : (⟨i + 1 + r.val, by omega⟩ : Fin s) = ⟨i + r.succ.val, by omega⟩ :=
        Fin.ext (by
          change i + 1 + r.val = i + (r.val + 1)
          omega)
      rw [hfin]

/-- **Coordinatewise inner graphs are `0`-pseudorandom**
[Ta-Shma, Section 7, Lemma 29 and Claim 30, p. 28][TaShma2017]: any inner rotation map `H` on
`Fin s → D₁` satisfying `HasCoordwiseSteps` is `0`-pseudorandom on every subinterval `0 ≤ i < j ≤ s`
for every `φ : D₁ → D₁`. -/
theorem HasCoordwiseSteps.isSubintervalPseudoRandom_zero [Fintype D₁] [DecidableEq D₁]
    {H : RotationMap (Fin s → D₁) D₂} (hH : H.HasCoordwiseSteps) (φ : D₁ → D₁) :
    IsSubintervalPseudoRandom H φ 0 := by
  refine ⟨le_rfl, fun i j hij hjs steps => ?_⟩
  rcases isEmpty_or_nonempty D₁ with _ | _
  · have : IsEmpty (Fin (j - i) → D₁) := ⟨fun f => IsEmpty.false (f ⟨0, Nat.sub_pos_of_lt hij⟩)⟩
    simp only [univ_eq_empty, sum_empty, le_refl]
  set hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le i) (hij.trans_le hjs)
  obtain ⟨π, hπ⟩ := sWideLabelSeq_eq_coordPerm_of_hasCoordwiseSteps hH φ hs (i := i) (k := j - i)
    (by omega) steps
  let p : Fin s → Prop := fun r => i ≤ r.val ∧ r.val < j
  let e : Fin (j - i) ≃ {r : Fin s // p r} :=
    { toFun t :=
        ⟨⟨i + t.val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' t.isLt) hjs⟩,
          ⟨Nat.le_add_right i t.val, Nat.add_lt_of_lt_sub' t.isLt⟩⟩
      invFun r := ⟨r.val.val - i, Nat.sub_lt_sub_right r.property.1 r.property.2⟩
      left_inv t := Fin.ext (Nat.add_sub_cancel_left i t.val)
      right_inv r := Subtype.ext (Fin.ext (Nat.add_sub_of_le r.property.1)) }
  have hseq : ∀ a : Fin s → D₁,
      sWideLabelSeq H φ hs i a steps = (Equiv.piCongrRight π) (fun t => a (e t).val) :=
    fun a => funext fun t => hπ a t
  have hunif : ∀ γ : Fin (j - i) → D₁,
      (𝔼 a : Fin s → D₁, if sWideLabelSeq H φ hs i a steps = γ then (1 : ℝ) else 0) =
        (Fintype.card (Fin (j - i) → D₁) : ℝ)⁻¹ := fun γ => by
    simp_rw [hseq]
    rw [Fintype.expect_restrict_coordinates (p := p)
        (f := fun b : {r : Fin s // p r} → D₁ =>
          if (Equiv.piCongrRight π) (fun t : Fin (j - i) => b (e t)) = γ then (1 : ℝ) else 0),
      Fintype.expect_equiv (Equiv.arrowCongr e.symm (Equiv.refl D₁))
        (fun b => if (Equiv.piCongrRight π) (fun t => b (e t)) = γ then (1 : ℝ) else 0)
        (fun u => if (Equiv.piCongrRight π) u = γ then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.expect_equiv (Equiv.piCongrRight π) _
        (fun u => if u = γ then (1 : ℝ) else 0) (fun _ => rfl),
      expect_ite_eq_inv_card γ]
  simp only [hunif, sub_self, abs_zero, sum_const_zero, le_refl]

end CoordwisePseudoRandom

section Witnesses

/-- Any rotation map whose neighbor map at every vertex `v` is a bijection `D ≃ V` has
`spectralExpansion = 0`. -/
private theorem spectralExpansion_eq_zero_of_neighbor_equiv {V D : Type*} [Fintype V] [Fintype D]
    {G : RotationMap V D} (e : V → D ≃ V) (he : ∀ v d, G.neighbor v d = e v d) :
    G.spectralExpansion = 0 := by
  refine le_antisymm (spectralExpansion_le le_rfl fun f hf => ?_) (spectralExpansion_nonneg _)
  have hwalk : G.walk f = 0 := funext fun v => by
    have hbij : (𝔼 d : D, f (G.neighbor v d)) = 𝔼 w : V, f w :=
      Fintype.expect_equiv (e v) _ _ fun d => congrArg f (he v d)
    simpa only [walk_apply, hbij, Pi.zero_apply] using hf
  simp only [hwalk, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    expect_const_zero, zero_mul, le_refl]

/-- Complete XOR rotation map on `Bool` (`λ = 0`, locally invertible via `id`). -/
private def completeBoolGraph : RotationMap Bool Bool where
  rot p := (xor p.1 p.2, p.2)
  rot_involutive p := Prod.ext (by
    rcases p with ⟨a, b⟩
    dsimp only
    cases a <;> cases b <;> rfl) rfl

/-- Complete XOR rotation map on `Fin s → Bool` (`λ = 0`, coordinatewise steps). -/
private def completeCubeGraph (s : ℕ) : RotationMap (Fin s → Bool) (Fin s → Bool) where
  rot p := (fun r => xor (p.1 r) (p.2 r), p.2)
  rot_involutive p := Prod.ext (funext fun r => by
    rcases p with ⟨a, b⟩
    dsimp only
    cases a r <;> cases b r <;> rfl) rfl

private theorem completeBoolGraph_spectralExpansion :
    completeBoolGraph.spectralExpansion = 0 :=
  spectralExpansion_eq_zero_of_neighbor_equiv
    (fun v => Function.Involutive.toPerm (xor v) fun b => by cases v <;> cases b <;> rfl)
    fun _ _ => rfl

private theorem completeCubeGraph_spectralExpansion (s : ℕ) :
    (completeCubeGraph s).spectralExpansion = 0 :=
  spectralExpansion_eq_zero_of_neighbor_equiv
    (fun a => Function.Involutive.toPerm (fun d r => xor (a r) (d r)) fun d =>
      funext fun r => by
        dsimp only
        cases a r <;> cases d r <;> rfl)
    fun _ _ => rfl

private theorem completeCubeGraph_hasCoordwiseSteps (s : ℕ) :
    (completeCubeGraph s).HasCoordwiseSteps :=
  HasCoordwiseSteps.of_neighbor_eq
    (fun d r => Function.Involutive.toPerm (fun b => xor b (d r)) fun b => by
      cases b <;> cases d r <;> rfl)
    fun _ _ _ => rfl

/-- Non-vacuity and boundary witness (`s = 2`, `s = 3`, and `loops`): the complete XOR `s`-wide
system is `0`-pseudorandom with balanced `χ`, satisfies the `s = 2` sharp bound (`≤ 1`), and
achieves strict contraction `‖sWideCycleOp sys χ‖ = 0 < 1` at `s = 3` via
`opNorm_sWideCycle_le_sharp` while exercising `opNorm_sWideCycle_le` at `s = 3`. -/
private example :
    ∃ (sys₂ : SWideSystem Bool Bool (Fin 2 → Bool) 2)
      (sys₃ : SWideSystem Bool Bool (Fin 3 → Bool) 3)
      (χ : Bool → ℝ),
      (∀ v, |χ v| ≤ 1) ∧
      IsSubintervalPseudoRandom (loops (Fin 2 → Bool) Unit) id 0 ∧
      ‖sWideCycleOp sys₂ χ‖ ≤ 1 ∧
      ‖sWideCycleOp sys₃ χ‖ = 0 ∧
      ‖sWideCycleOp sys₃ χ‖ ≤
        sys₃.inner.spectralExpansion ^ 3 +
          3 * sys₃.inner.spectralExpansion ^ (3 - 1) +
          (3 : ℝ) ^ 2 * (sys₃.inner.spectralExpansion ^ (3 - 3) + 0) := by
  let hG : completeBoolGraph.HasLocalInversion id :=
    (hasLocalInversion_iff _ _).2 ⟨fun _ => rfl, fun _ _ => rfl⟩
  let sys (s : ℕ) (hs : 0 < s) : SWideSystem Bool Bool (Fin s → Bool) s :=
    ⟨completeBoolGraph, id, hG, completeCubeGraph s, hs⟩
  let χ : Bool → ℝ := fun b => if b then 1 else -1
  have hχ : ∀ v, |χ v| ≤ 1 := fun v => by cases v <;> norm_num [χ]
  have hbal : ∀ s hs, |𝔼 v, χ v| + 2 * (sys s hs).outer.spectralExpansion ≤
      (sys s hs).inner.spectralExpansion ^ 2 := fun s hs => by
    simp only [sys, Fintype.expect_bool, completeBoolGraph_spectralExpansion,
      completeCubeGraph_spectralExpansion, χ]
    norm_num
  have hpr : ∀ s hs, IsSubintervalPseudoRandom (sys s hs).inner (sys s hs).localInv 0 :=
    fun s _ => (completeCubeGraph_hasCoordwiseSteps s).isSubintervalPseudoRandom_zero id
  have hb₂ := opNorm_sWideCycle_le_sharp (sys 2 (by omega)) le_rfl hχ (hpr 2 _) (hbal 2 _)
  have hb₃ := opNorm_sWideCycle_le_sharp (sys 3 (by omega)) (by omega) hχ (hpr 3 _) (hbal 3 _)
  simp only [sys, completeCubeGraph_spectralExpansion] at hb₂ hb₃
  norm_num at hb₂ hb₃
  refine ⟨sys 2 (by omega), sys 3 (by omega), χ, hχ,
    hasCoordwiseSteps_loops.isSubintervalPseudoRandom_zero id, hb₂, ?_,
    opNorm_sWideCycle_le (sys 3 (by omega)) le_rfl hχ (hpr 3 _) (hbal 3 _)⟩
  rw [hb₃, norm_zero]

/-- Coordinate-swap involution on `Fin 2 → Bool`, failing `HasCoordwiseSteps` and
`0`-pseudorandomness. -/
private def swapCloudGraph : RotationMap (Fin 2 → Bool) Unit :=
  ofInvolutive (fun a i => a ⟨1 - i.val, by omega⟩) fun a => funext fun i => by fin_cases i <;> rfl

/-- Boundary witness: `swapCloudGraph` is not coordinatewise and fails `IsSubintervalPseudoRandom`
at `ζ = 0` (the extracted 2-bit word is always constant `(a 1, a 1)`). -/
private example :
    ¬ swapCloudGraph.HasCoordwiseSteps ∧ ¬ IsSubintervalPseudoRandom swapCloudGraph id 0 := by
  refine ⟨fun h => ?_, fun hpr => ?_⟩
  · obtain ⟨σ, hσ⟩ := h () 0
    exact Bool.false_ne_true
      ((hσ (fun _ => false)).trans (hσ (Fin.cons false (Fin.cons true Fin.elim0))).symm)
  · have hle := hpr.l1_le (by omega) (i := 0) (j := 2) (by omega) le_rfl (fun _ => ())
    let γ₀ : Fin 2 → Bool := Fin.cons false (Fin.cons true Fin.elim0)
    have hmiss : ∀ a : Fin 2 → Bool,
        sWideLabelSeq swapCloudGraph id (by omega) 0 a (fun _ => ()) ≠ γ₀ := fun a heq =>
      Bool.false_ne_true ((congrFun heq 0).symm.trans (congrFun heq 1))
    have hsingle := single_le_sum (f := fun γ : Fin 2 → Bool =>
        |(𝔼 a : Fin 2 → Bool,
            if sWideLabelSeq swapCloudGraph id (by omega) 0 a (fun _ => ()) = γ
            then (1 : ℝ) else 0) - (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹|)
      (fun _ _ => abs_nonneg _) (mem_univ γ₀)
    have hzero : (𝔼 a : Fin 2 → Bool,
        if sWideLabelSeq swapCloudGraph id (by omega) 0 a (fun _ => ()) = γ₀
        then (1 : ℝ) else 0) = 0 := by
      simp only [hmiss, ↓reduceIte, expect_const_zero]
    rw [hzero, zero_sub, abs_neg,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) _))] at hsingle
    have hpos : (0 : ℝ) < (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹ := by norm_num
    linarith

end Witnesses

end Cslib.RotationMap
