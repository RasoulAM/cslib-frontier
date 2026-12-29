/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.ForwardExistence
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.Kakutani
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov

/-!
# Linear systems with several clipping feedbacks: solutions, bounds and rest points

The system is `x' = A x + B w + f` with one feedback `w k = g k (e k - (C x) k)` per output. Each
law `g k` is continuous and nondecreasing, and **clips** with a conductance `G k`
(`Cslib.ForMathlib.IsClippingLaw`): there is a range beyond which it draws at least `G k` times the
excess. The laws are otherwise arbitrary, and the range belongs to the law, not to the hypotheses.

A storage `V = xᵀ P x`, `P ≻ 0`, proves that nothing runs away
(`Cslib.ForMathlib.ClippedFeedback.IsStorage`):

* `P B = Cᵀ diag μ` with `μ ≥ 0`, so a feedback adds the power `μ k (C x) k w k` to `V'`;
* `V` decreases along `x' = (A - B diag γ C) x` for some `γ k ≤ G k`, that is, once a conductance
  `γ k` is put in place of each law. The system without feedback may be unstable.

Then `V' ≤ K - ε ‖x‖ ^ 2` with a constant `K` that depends on the laws
(`IsStorage.exists_rate_le`). It follows that

* every solution on `[0, ∞)` is bounded (`IsStorage.exists_norm_le`);
* a solution on `[0, ∞)` exists from every start, if the laws are locally Lipschitz
  (`IsStorage.exists_solution`);
* there is a rest point (`IsStorage.exists_rest`), by Brouwer's fixed-point theorem: the field
  points into a large enough ellipsoid (`exists_eq_zero_of_inward`).

Whether the solutions converge to the rest point is a separate question, for which no storage of
this kind need exist.

The proofs do not follow a source.
-/

public section

open Set Matrix Filter Topology
open scoped NNReal

namespace Cslib.ForMathlib

/-! ### A field that points into an ellipsoid -/

section Inward

variable {n : Type*} [Fintype n] {P : Matrix n n ℝ}

/-- The form of a positive definite matrix is coercive. -/
private theorem exists_mul_sq_norm_le (hP : P.PosDef) :
    ∃ m > 0, ∀ x : n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ P *ᵥ x :=
  exists_pos_forall_mul_sq_norm_le (by fun_prop) (fun c y => by simp [mulVec_smul]; ring)
    fun y hy => by simpa using hP.dotProduct_mulVec_pos hy

private theorem isCompact_ellipsoid (hP : P.PosDef) (R : ℝ) :
    IsCompact {x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ R} := by
  obtain ⟨m, hm, hle⟩ := exists_mul_sq_norm_le hP
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨√(R / m), fun x (hx : _ ≤ R) => ?_⟩)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hm).2 ((hle x).trans hx))

private theorem convex_ellipsoid (hP : P.PosDef) (R : ℝ) :
    Convex ℝ {x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ R} := by
  intro x (hx : _ ≤ R) y (hy : _ ≤ R) a b ha hb hab
  have h := hP.posSemidef.dotProduct_mulVec_nonneg (x - y)
  obtain rfl : b = 1 - a := by linarith
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct] at h
  simp only [mem_ofPred_eq, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) h]

/-- **A continuous field that points inwards on the boundary of an ellipsoid vanishes in it.** -/
theorem exists_eq_zero_of_inward (hP : P.PosDef) {F : (n → ℝ) → n → ℝ} (hF : Continuous F) {R : ℝ}
    (hR : 0 < R) (h : ∀ x, x ⬝ᵥ P *ᵥ x = R → x ⬝ᵥ P *ᵥ F x < 0) : ∃ x, F x = 0 := by
  have hV (y : n → ℝ) : 0 ≤ y ⬝ᵥ P *ᵥ y := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg y
  -- move by `F`, then scale back into the ellipsoid
  let s (x : n → ℝ) : ℝ := √R / max √R √((x + F x) ⬝ᵥ P *ᵥ (x + F x))
  have hR' : 0 < √R := Real.sqrt_pos.2 hR
  have hmax (a : ℝ) : 0 < max √R a := hR'.trans_le (le_max_left _ _)
  have hsV (x : n → ℝ) (c : ℝ) : (c • (x + F x)) ⬝ᵥ P *ᵥ (c • (x + F x)) =
      (c * √((x + F x) ⬝ᵥ P *ᵥ (x + F x))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hV _), mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  obtain ⟨x, -, hx⟩ := Cslib.Brouwer.exists_isFixedPt_of_isCompact_convex
    (K := {x : n → ℝ | x ⬝ᵥ P *ᵥ x ≤ R}) ⟨0, by simpa using hR.le⟩ (isCompact_ellipsoid hP R)
    (convex_ellipsoid hP R) (f := fun x => s x • (x + F x)) (fun x _ => by
      rw [mem_ofPred_eq, hsV, ← Real.sq_sqrt hR.le]
      refine pow_le_pow_left₀ (mul_nonneg (div_nonneg hR'.le (hmax _).le) (Real.sqrt_nonneg _)) ?_ 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (hmax _)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR'.le)
    (Continuous.continuousOn (by
      have : Continuous s := continuous_const.div (by fun_prop) fun x => (hmax _).ne'
      fun_prop))
  refine ⟨x, ?_⟩
  have hx : s x • (x + F x) = x := hx
  rcases le_or_gt √((x + F x) ⬝ᵥ P *ᵥ (x + F x)) √R with hle | hlt
  · rw [show s x = 1 by simp only [s, max_eq_left hle, div_self hR'.ne'], one_smul] at hx
    simpa using hx
  -- otherwise `x` is on the boundary, and `F x` is a positive multiple of `x`
  have hs : s x = √R / √((x + F x) ⬝ᵥ P *ᵥ (x + F x)) := by simp only [s, max_eq_right hlt.le]
  have hs₀ : 0 < s x := div_pos hR' (hmax _)
  have hs₁ : s x < 1 := hs ▸ (div_lt_one (hR'.trans hlt)).2 hlt
  have hxR : x ⬝ᵥ P *ᵥ x = R := by
    have := hsV x (s x)
    rwa [hx, hs, div_mul_cancel₀ _ (hR'.trans hlt).ne', Real.sq_sqrt hR.le] at this
  have h₁ := congrArg (fun y => x ⬝ᵥ P *ᵥ y) hx
  simp only [mulVec_smul, mulVec_add, dotProduct_smul, dotProduct_add, smul_eq_mul, hxR] at h₁
  nlinarith [mul_neg_of_pos_of_neg hs₀ (h x hxR), mul_pos hR (sub_pos.2 hs₁)]

end Inward

/-! ### Clipping laws -/

/-- **A clipping law with conductance `G`**: a continuous nondecreasing current `g v` that draws,
beyond the ends `lo` and `hi` of some range, at least `G` times the excess. The range is not part of
the statement: supply rails anywhere qualify. -/
structure IsClippingLaw (G : ℝ) (g : ℝ → ℝ) : Prop where
  /-- The law is nondecreasing. -/
  monotone : Monotone g
  /-- The law is continuous. -/
  continuous : Continuous g
  /-- Beyond a range the law draws at least `G` times the excess. -/
  exists_range : ∃ lo hi, (∀ v ≥ hi, G * (v - hi) ≤ g v) ∧ ∀ v ≤ lo, g v ≤ G * (v - lo)

/-- Less a conductance `γ ≤ G`, a clipping law has the sign of `v - e` up to a constant. -/
private theorem IsClippingLaw.exists_mul_le {G γ : ℝ} {g : ℝ → ℝ} (h : IsClippingLaw G g)
    (hγ : γ ≤ G) (e : ℝ) : ∃ c, 0 ≤ c ∧ ∀ v, (e - v) * (g v - γ * v) ≤ c * |e - v| := by
  obtain ⟨lo, hi, h₁, h₂⟩ := h.exists_range
  have hc := h.continuous
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (min lo e) (max hi e))
    (f := fun v => g v - γ * v) (by fun_prop)
  have hsub {a b : ℝ} (hab : a ≤ b) := mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hγ)
  refine ⟨max |c| (max |(G - γ) * max hi e - G * hi| |(G - γ) * min lo e - G * lo|),
    (abs_nonneg _).trans (le_max_left _ _), fun v => ?_⟩
  set k := max |c| _
  have hk₁ : |c| ≤ k := le_max_left _ _
  have hk₂ : |(G - γ) * max hi e - G * hi| ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk₃ : |(G - γ) * min lo e - G * lo| ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt v (max hi e) with hv | hv
  · rcases le_or_gt (min lo e) v with hv' | hv'
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (((hc v ⟨hv', hv⟩).trans (le_abs_self _)).trans hk₁)
        (abs_nonneg _)
    · have hev : 0 < e - v := sub_pos.2 (hv'.trans_le (min_le_right _ _))
      rw [abs_of_pos hev, mul_comm k]
      refine mul_le_mul_of_nonneg_left ?_ hev.le
      linarith [h₂ v (hv'.le.trans (min_le_left _ _)), hsub hv'.le, (abs_le.1 hk₃).2]
  · have hev : e - v < 0 := sub_neg.2 ((le_max_right _ _).trans_lt hv)
    rw [abs_of_neg hev, mul_neg, ← neg_mul, mul_comm]
    refine mul_le_mul_of_nonpos_right ?_ hev.le
    linarith [h₁ v ((le_max_left _ _).trans hv.le), hsub hv.le, (abs_le.1 hk₂).1]

/-! ### The system -/

namespace ClippedFeedback

variable {n m : Type*} [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
  {C : Matrix m n ℝ}

/-- The field `A x + B w + f` of the system, with the feedbacks `w k = g k (e k - (C x) k)`. -/
@[expose] def field (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (g : m → ℝ → ℝ)
    (f : n → ℝ) (e : m → ℝ) (x : n → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ (fun k => g k (e k - (C *ᵥ x) k)) + f

variable {g : m → ℝ → ℝ} {f : n → ℝ} {e : m → ℝ}

theorem continuous_field (hg : ∀ k, Continuous (g k)) : Continuous (field A B C g f e) :=
  ((continuous_const.matrix_mulVec continuous_id).add (continuous_const.matrix_mulVec
    (continuous_pi fun k => (hg k).comp (by fun_prop)))).add continuous_const

/-- The field of the system is Lipschitz when the feedback laws are. -/
theorem exists_lipschitzWith_field {L : m → ℝ≥0} (hg : ∀ k, LipschitzWith (L k) (g k)) :
    ∃ Kf, LipschitzWith Kf (field A B C g f e) := by
  let LA := A.mulVecLin.toContinuousLinearMap
  let LB := B.mulVecLin.toContinuousLinearMap
  let LC := C.mulVecLin.toContinuousLinearMap
  have hw : LipschitzWith (Finset.univ.sup L * ‖LC‖₊) fun x k => g k (e k - LC x k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun k => ?_
    refine ((hg k).dist_le_mul _ _).trans ?_
    rw [dist_sub_left, NNReal.coe_mul, mul_assoc]
    refine mul_le_mul (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ k))) ?_ dist_nonneg
      (NNReal.coe_nonneg _)
    exact (dist_le_pi_dist _ _ k).trans (LC.lipschitzWith.dist_le_mul x y)
  exact ⟨_, (LA.lipschitzWith.add (LB.lipschitzWith.comp hw)).add (LipschitzWith.const f)⟩

/-- For locally Lipschitz laws the field is Lipschitz on every ball. -/
theorem exists_lipschitzOnWith_field (hl : ∀ k, LocallyLipschitz (g k)) (R : ℝ) :
    ∃ K, LipschitzOnWith K (field A B C g f e) (Metric.closedBall 0 R) := by
  let LA := A.mulVecLin.toContinuousLinearMap
  let LB := B.mulVecLin.toContinuousLinearMap
  let LC k := (ContinuousLinearMap.proj k).comp C.mulVecLin.toContinuousLinearMap
  have h k : LocallyLipschitz fun x : n → ℝ => g k (e k - LC k x) :=
    (hl k).comp ((LipschitzWith.const (e k)).sub (LC k).lipschitzWith).locallyLipschitz
  choose K hK using fun k => (h k).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : n → ℝ) R)
  have hw : LipschitzOnWith (∑ k, K k) (fun x k => g k (e k - LC k x)) (Metric.closedBall 0 R) :=
    .of_dist_le_mul fun x hx y hy => (dist_pi_le_iff (by positivity)).2 fun k =>
      ((hK k).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)))
        dist_nonneg)
  exact ⟨_, (LA.lipschitzWith.lipschitzOnWith.add (LB.lipschitzWith.comp_lipschitzOnWith hw)).add
    (LipschitzWith.const f).lipschitzOnWith⟩

variable [DecidableEq m]

/-- **A storage for the feedbacks with conductances `G`**: a matrix `P ≻ 0` with
`P B = Cᵀ diag μ`, `μ ≥ 0`, whose form decreases along `x' = (A - B diag γ C) x` for some
`γ ≤ G`. -/
structure IsStorage (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (G : m → ℝ)
    (P : Matrix n n ℝ) (μ γ : m → ℝ) : Prop where
  /-- The storage is positive. -/
  posDef : P.PosDef
  /-- A feedback adds the power `μ k (C x) k w k` to the rate of the storage. -/
  mul_eq : P * B = Cᵀ * diagonal μ
  /-- The factors are not negative. -/
  nonneg : ∀ k, 0 ≤ μ k
  /-- The conductances that are used are at most those of the feedbacks. -/
  le : ∀ k, γ k ≤ G k
  /-- With these conductances in place of the feedbacks the storage decreases. -/
  decay : ∀ x ≠ 0, x ⬝ᵥ P *ᵥ ((A - B * diagonal γ * C) *ᵥ x) < 0

namespace IsStorage

variable {G μ γ : m → ℝ} {P : Matrix n n ℝ}

/-- The rate of the storage, with the conductances `γ` split from the laws. -/
private theorem rate_eq (h : IsStorage A B C G P μ γ) (x : n → ℝ) :
    x ⬝ᵥ P *ᵥ field A B C g f e x = x ⬝ᵥ P *ᵥ ((A - B * diagonal γ * C) *ᵥ x) +
      ∑ k, μ k * ((e k - (e k - (C *ᵥ x) k)) *
        (g k (e k - (C *ᵥ x) k) - γ k * (e k - (C *ᵥ x) k))) +
      x ⬝ᵥ P *ᵥ (f + B *ᵥ fun k => γ k * e k) := by
  have hB (w : m → ℝ) : x ⬝ᵥ P *ᵥ (B *ᵥ w) = ∑ k, μ k * ((C *ᵥ x) k * w k) := by
    rw [mulVec_mulVec, h.mul_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hγ : (B * diagonal γ * C) *ᵥ x = B *ᵥ fun k => γ k * (C *ᵥ x) k := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg _ (funext fun k => mulVec_diagonal _ _ _)
  have hs : ∑ k, μ k * ((C *ᵥ x) k * g k (e k - (C *ᵥ x) k)) =
      ∑ k, μ k * ((e k - (e k - (C *ᵥ x) k)) *
        (g k (e k - (C *ᵥ x) k) - γ k * (e k - (C *ᵥ x) k))) +
      ∑ k, μ k * ((C *ᵥ x) k * (γ k * e k)) - ∑ k, μ k * ((C *ᵥ x) k * (γ k * (C *ᵥ x) k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [field, sub_mulVec, hγ, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, hB]
  linarith

/-- **The rate of the storage** along the system: `V' ≤ 2 (K - ε ‖x‖ ^ 2)`. -/
theorem exists_rate_le (h : IsStorage A B C G P μ γ) (hg : ∀ k, IsClippingLaw (G k) (g k))
    (f : n → ℝ) (e : m → ℝ) :
    ∃ K, ∃ ε > 0, ∀ x, x ⬝ᵥ P *ᵥ field A B C g f e x ≤ K - ε * ‖x‖ ^ 2 := by
  obtain ⟨ε, hε, hdec⟩ := exists_pos_forall_mul_sq_norm_le
    (f := fun x : n → ℝ => -(x ⬝ᵥ P *ᵥ ((A - B * diagonal γ * C) *ᵥ x))) (by fun_prop)
    (fun c y => by simp [mulVec_smul]; ring) fun y hy => neg_pos.2 (h.decay y hy)
  choose c hc₀ hc using fun k => (hg k).exists_mul_le (h.le k) (e k)
  -- the other terms grow at most linearly
  let LC := C.mulVecLin.toContinuousLinearMap
  let L : (n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (dotProductBilin ℝ ℝ (P *ᵥ (f + B *ᵥ fun k => γ k * e k)))
  set S := ∑ k, μ k * c k * ‖LC‖ + ‖L‖
  refine ⟨S ^ 2 / (2 * ε), ε / 2, by positivity, fun x => ?_⟩
  have h₁ : ∑ k, μ k * ((e k - (e k - (C *ᵥ x) k)) *
      (g k (e k - (C *ᵥ x) k) - γ k * (e k - (C *ᵥ x) k))) ≤ ∑ k, μ k * c k * ‖LC‖ * ‖x‖ := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hc k _).trans (mul_le_mul_of_nonneg_left ?_ (hc₀ k)))
      (h.nonneg k)
    rw [sub_sub_cancel]
    exact (norm_le_pi_norm (LC x) k).trans (LC.le_opNorm x)
  have h₂ : x ⬝ᵥ P *ᵥ (f + B *ᵥ fun k => γ k * e k) ≤ ‖L‖ * ‖x‖ := by
    rw [dotProduct_comm]
    exact (le_abs_self _).trans (L.le_opNorm x)
  have h₃ : S * ‖x‖ ≤ S ^ 2 / (2 * ε) + ε / 2 * ‖x‖ ^ 2 := by
    have : 0 ≤ (S - ε * ‖x‖) ^ 2 / (2 * ε) := by positivity
    field_simp at this ⊢
    nlinarith
  have h₄ := hdec x
  rw [h.rate_eq]
  simp only [S, add_mul, Finset.sum_mul] at h₃
  linarith

/-- Outside some ellipsoid the storage decreases. -/
private theorem exists_rate_neg (h : IsStorage A B C G P μ γ)
    (hg : ∀ k, IsClippingLaw (G k) (g k)) (f : n → ℝ) (e : m → ℝ) :
    ∃ R > 0, ∀ x, R ≤ x ⬝ᵥ P *ᵥ x → x ⬝ᵥ P *ᵥ field A B C g f e x < 0 := by
  obtain ⟨K, ε, hε, hle⟩ := h.exists_rate_le hg f e
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : n → ℝ) √(K / ε)).exists_bound_of_continuousOn
    (f := fun x => x ⬝ᵥ P *ᵥ x) (by fun_prop)
  refine ⟨|R| + 1, by positivity, fun x hx => (hle x).trans_lt (sub_neg.2 ?_)⟩
  by_contra hc
  have h₁ : ‖x‖ ≤ √(K / ε) := Real.le_sqrt_of_sq_le ((le_div_iff₀' hε).2 (not_lt.1 hc))
  have h₂ := (le_abs_self _).trans (hR x (mem_closedBall_zero_iff.2 h₁))
  linarith [le_abs_self R]

/-- **A rest point exists.** -/
theorem exists_rest (h : IsStorage A B C G P μ γ) (hg : ∀ k, IsClippingLaw (G k) (g k))
    (f : n → ℝ) (e : m → ℝ) : ∃ x, field A B C g f e x = 0 := by
  obtain ⟨R, hR, hneg⟩ := h.exists_rate_neg hg f e
  exact exists_eq_zero_of_inward h.posDef (continuous_field fun k => (hg k).continuous) hR
    fun x hx => hneg x hx.ge

/-- **Solutions are bounded**, by a constant that depends on the start and not on the time. -/
theorem exists_norm_le (h : IsStorage A B C G P μ γ) (hg : ∀ k, IsClippingLaw (G k) (g k))
    (f : n → ℝ) (e : m → ℝ) (x₀ : n → ℝ) :
    ∃ M, ∀ s ≥ 0, ∀ x : ℝ → n → ℝ, x 0 = x₀ →
      (∀ t ∈ Icc 0 s, HasDerivWithinAt x (field A B C g f e (x t)) (Icc 0 s) t) → ‖x s‖ ≤ M := by
  obtain ⟨R, -, hneg⟩ := h.exists_rate_neg hg f e
  obtain ⟨M, hM⟩ := (isCompact_ellipsoid h.posDef
    (max R (x₀ ⬝ᵥ P *ᵥ x₀))).isBounded.exists_norm_le
  refine ⟨M, fun s hs x hx₀ hx => hM _ ?_⟩
  have hd t (ht : t ∈ Icc 0 s) := hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt
    (P := P) (hx t ht)
  refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s)
    (B := fun _ => max R (x₀ ⬝ᵥ P *ᵥ x₀)) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [hx₀]) (fun t => hasDerivAt_const t _) (fun t _ he => ?_) (right_mem_Icc.2 hs)
  have h₁ := hneg (x t) ((le_max_left _ _).trans he.ge)
  have h₂ : field A B C g f e (x t) ⬝ᵥ P *ᵥ x t = x t ⬝ᵥ P *ᵥ field A B C g f e (x t) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      show Pᵀ = P by simpa using h.posDef.isHermitian.eq]
  linarith

/-- **A solution on `[0, ∞)` exists from every start**, for locally Lipschitz laws. -/
theorem exists_solution (h : IsStorage A B C G P μ γ) (hg : ∀ k, IsClippingLaw (G k) (g k))
    (hl : ∀ k, LocallyLipschitz (g k)) (f : n → ℝ) (e : m → ℝ) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x 0 = x₀ ∧
      ∀ t ≥ 0, HasDerivWithinAt x (field A B C g f e (x t)) (Ici 0) t := by
  obtain ⟨M, hM⟩ := h.exists_norm_le hg f e x₀
  exact exists_hasDerivWithinAt_Ici_of_bounded (F := fun _ => field A B C g f e)
    (fun _ => continuousOn_const) (fun R => (exists_lipschitzOnWith_field hl R).imp
      fun _ hK _ _ => hK) fun T => ⟨M, fun s hs => hM s hs.1⟩

end IsStorage

end ClippedFeedback

end Cslib.ForMathlib
