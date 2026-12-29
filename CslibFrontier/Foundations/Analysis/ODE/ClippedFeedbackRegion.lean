/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.ClippedFeedback
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.Convex.QuadraticForm
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import CslibFrontier.Foundations.Analysis.ODE.ClippedFeedbackConvergence
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A region from which a linear system with rail clamps recovers

The system is `x' = A x + B w + f` with feedbacks `w k = g k (e k - (C x) k)`, as in
`CslibFrontier.Foundations.Analysis.ODE.ClippedFeedback`, but the laws have **stated rails**
(`Cslib.ForMathlib.IsRailLaw`): no current between `lo k` and `hi k`, and beyond them a current of
the sign of the excess, at most the excess over the resistance `r k`. At the rest point `x₀` every
clamp voltage lies between its rails, at least `d k` away from them.

Many such systems do not recover from every start. A storage
(`Cslib.ForMathlib.ClippedFeedback.IsRegionStorage`) proves recovery from the region `V ≤ 1`, where

`V x = zᵀ P z + 2 ∑ k, q k ∫ g k`,  `z = x - x₀`,

and the integral runs from the rest voltage of clamp `k` to its voltage at `x`. On that region
`w k (r k w k - (H z) k) ≤ 0`, for the matrix `H` of the storage. The reason: on the region the
change `s` of the clamp voltage satisfies `|s - (H z) k| ≤ d k`. So a voltage beyond a rail has an
excess of the sign of `(H z) k` and of at most its magnitude. `H = -C` is the usual sector condition
and puts no bound on the region; `H = 0` gives a region where no clamp acts at all.

## Main results

* `IsRegionStorage.exists_solution`: from every start in the region there is a solution on `[0, ∞)`,
  for locally Lipschitz laws.
* `IsRegionStorage.storage_le_one`: every solution from the region stays in it.
* `IsRegionStorage.tendsto`: and converges to the rest point.
* `regionStorage_le_one_of_mem_convexHull`: the convex hull of finitely many points lies in the
  region if `regionBound`, which does not depend on the laws, is at most `1` at each of them.

Nothing is said about starts outside the region: the system may recover from them or not.

The proofs do not follow a source; the condition on `H` is the generalized sector condition of the
literature on saturated feedback.
-/

public section

open Set Matrix Filter Topology

namespace Cslib.ForMathlib

/-- **A clamp to rails `lo` and `hi`**: a continuous current that vanishes between the rails and
beyond them has the sign of the excess, with `r * |g v|` at most the magnitude of the excess. For
`r > 0` this is a clamp behind a resistance of at least `r`; `r = 0` puts no limit on the current.
The law need not be monotone. -/
structure IsRailLaw (r lo hi : ℝ) (g : ℝ → ℝ) : Prop where
  /-- The law is continuous. -/
  continuous : Continuous g
  /-- No current between the rails. -/
  eq_zero : ∀ v ∈ Icc lo hi, g v = 0
  /-- Above the rail the current is not negative. -/
  nonneg : ∀ v ≥ hi, 0 ≤ g v
  /-- Above the rail the resistance drops at most the excess. -/
  mul_le : ∀ v ≥ hi, r * g v ≤ v - hi
  /-- Below the rail the current is not positive. -/
  nonpos : ∀ v ≤ lo, g v ≤ 0
  /-- Below the rail the resistance drops at most the excess. -/
  le_mul : ∀ v ≤ lo, v - lo ≤ r * g v

namespace IsRailLaw

variable {r lo hi : ℝ} {g : ℝ → ℝ}

/-- The generalized sector condition. The voltage changes by `s` from `v₀`, which is at least `d`
away from the rails, and `|s - a| ≤ d`. Then the current is zero or has the sign of `a`, and
`r * |g (v₀ + s)| ≤ |a|`. -/
theorem mul_sub_nonpos (h : IsRailLaw r lo hi g) {v₀ d s a : ℝ} (hlo : lo + d ≤ v₀)
    (hhi : v₀ + d ≤ hi) (hs : |s - a| ≤ d) : g (v₀ + s) * (r * g (v₀ + s) - a) ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  rcases le_total (v₀ + s) lo with hv | hv
  · exact mul_nonpos_of_nonpos_of_nonneg (h.nonpos _ hv) (by linarith [h.le_mul _ hv])
  rcases le_total hi (v₀ + s) with hv' | hv'
  · exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg _ hv') (by linarith [h.mul_le _ hv'])
  · simp [h.eq_zero _ ⟨hv, hv'⟩]

/-- The energy that the clamp takes up from a voltage between the rails is not negative. -/
theorem integral_nonneg (h : IsRailLaw r lo hi g) {v₀ : ℝ} (hv₀ : v₀ ∈ Icc lo hi) (s : ℝ) :
    0 ≤ ∫ σ in (0 : ℝ)..s, g (v₀ + σ) := by
  have hpos {v : ℝ} (hv : v₀ ≤ v) : 0 ≤ g v := (le_total hi v).elim (h.nonneg v)
    fun hv' => (h.eq_zero v ⟨hv₀.1.trans hv, hv'⟩).ge
  have hneg {v : ℝ} (hv : v ≤ v₀) : g v ≤ 0 := (le_total v lo).elim (h.nonpos v)
    fun hv' => (h.eq_zero v ⟨hv', hv.trans hv₀.2⟩).le
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun σ hσ => hpos (by linarith [hσ.1])
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs fun σ hσ =>
      neg_nonneg.2 (hneg (by linarith [hσ.2]))

/-- No energy as long as the voltage stays between the rails. -/
theorem integral_eq_zero (h : IsRailLaw r lo hi g) {v₀ s : ℝ} (hv₀ : v₀ ∈ Icc lo hi)
    (hs : v₀ + s ∈ Icc lo hi) : ∫ σ in (0 : ℝ)..s, g (v₀ + σ) = 0 := by
  refine intervalIntegral.integral_zero_ae (.of_forall fun σ hσ => h.eq_zero _ ?_)
  obtain ⟨h₁, h₂⟩ := uIoc_subset_uIcc hσ
  rcases le_total 0 s with h₀ | h₀
  · rw [min_eq_left h₀] at h₁
    rw [max_eq_right h₀] at h₂
    exact ⟨by linarith [hv₀.1], by linarith [hs.2]⟩
  · rw [min_eq_right h₀] at h₁
    rw [max_eq_left h₀] at h₂
    exact ⟨by linarith [hs.1], by linarith [hv₀.2]⟩

/-- The mirrored law. -/
private theorem neg (h : IsRailLaw r lo hi g) : IsRailLaw r (-hi) (-lo) fun v => -g (-v) where
  continuous := by have := h.continuous; fun_prop
  eq_zero v hv := by rw [h.eq_zero _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_zero]
  nonneg v hv := neg_nonneg.2 (h.nonpos _ (by linarith))
  mul_le v hv := by linarith [h.le_mul (-v) (by linarith)]
  nonpos v hv := neg_nonpos.2 (h.nonneg _ (by linarith))
  le_mul v hv := by linarith [h.mul_le (-v) (by linarith)]

private theorem mul_integral_le_of_nonneg (h : IsRailLaw r lo hi g) {v₀ s : ℝ}
    (hv₀ : v₀ ∈ Icc lo hi) (hs : 0 ≤ s) :
    2 * (r * ∫ σ in (0 : ℝ)..s, g (v₀ + σ)) ≤ max 0 (v₀ + s - hi) ^ 2 := by
  have hc := h.continuous
  rcases le_total (v₀ + s) hi with hle | hle
  · rw [h.integral_eq_zero hv₀ ⟨by linarith [hv₀.1], hle⟩]
    simp
  have hi₁ : IntervalIntegrable (fun σ => g (v₀ + σ)) MeasureTheory.volume 0 (hi - v₀) :=
    (hc.comp (by fun_prop)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun σ => g (v₀ + σ)) MeasureTheory.volume (hi - v₀) s :=
    (hc.comp (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    h.integral_eq_zero hv₀ (by rw [add_sub_cancel]; exact ⟨hv₀.1.trans hv₀.2, le_rfl⟩), zero_add,
    ← intervalIntegral.integral_const_mul, max_eq_right (by linarith)]
  have := intervalIntegral.integral_mono_on (a := hi - v₀) (b := s) (by linarith)
    (hi₂.const_mul r) (g := fun σ => σ - (hi - v₀))
    ((by fun_prop : Continuous fun σ : ℝ => σ - (hi - v₀)).intervalIntegrable _ _)
    fun σ hσ => (h.mul_le _ (by linarith [hσ.1])).trans (by linarith)
  rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith

/-- **The energy that a clamp takes up** is at most half the square of the excess over `r`. -/
theorem mul_integral_le (h : IsRailLaw r lo hi g) {v₀ : ℝ} (hv₀ : v₀ ∈ Icc lo hi) (s : ℝ) :
    2 * (r * ∫ σ in (0 : ℝ)..s, g (v₀ + σ)) ≤
      max 0 (max (v₀ + s - hi) (lo - (v₀ + s))) ^ 2 := by
  rcases le_total 0 s with hs | hs
  · refine (h.mul_integral_le_of_nonneg hv₀ hs).trans (pow_le_pow_left₀ (le_max_left _ _) ?_ 2)
    exact max_le_max le_rfl (le_max_left _ _)
  · have h₁ := h.neg.mul_integral_le_of_nonneg (v₀ := -v₀) (s := -s)
      ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩ (by linarith)
    have h₂ : ∫ σ in (0 : ℝ)..-s, -g (-(-v₀ + σ)) = ∫ σ in (0 : ℝ)..s, g (v₀ + σ) := by
      rw [intervalIntegral.integral_neg]
      have := intervalIntegral.integral_comp_neg (a := 0) (b := -s) fun σ => g (v₀ + σ)
      simp only [neg_neg, neg_zero] at this
      simp only [neg_add, neg_neg, ← sub_eq_add_neg] at this ⊢
      rw [this, intervalIntegral.integral_symm, neg_neg]
    rw [h₂] at h₁
    refine h₁.trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) 2)
    exact le_trans (by linarith) (le_max_right _ _)

end IsRailLaw

namespace ClippedFeedback

variable {n m : Type*} [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
  {C : Matrix m n ℝ}

/-- **A storage for a region**: `P ≻ 0`, a matrix `H` and factors `q, t ≥ 0` for the distance `z`
from the rest point; see the module documentation. -/
structure IsRegionStorage (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (P : Matrix n n ℝ) (H : Matrix m n ℝ) (r d q t : m → ℝ) (δ : ℝ) : Prop where
  /-- The matrix of the storage is positive definite. -/
  posDef : P.PosDef
  /-- The factors of the energies of the clamps are not negative. -/
  q_nonneg : ∀ k, 0 ≤ q k
  /-- The factors of the sector conditions are not negative. -/
  t_nonneg : ∀ k, 0 ≤ t k
  /-- The distances from the rails are not negative. -/
  d_nonneg : ∀ k, 0 ≤ d k
  /-- The margin of the inequality is positive. -/
  δ_pos : 0 < δ
  /-- On the region the change of the clamp voltage differs from `(H z) k` by at most `d k`. -/
  sq_le : ∀ (z : n → ℝ) (k : m), ((C *ᵥ z) k + (H *ᵥ z) k) ^ 2 ≤ d k ^ 2 * (z ⬝ᵥ P *ᵥ z)
  /-- The storage falls, as far as the sector conditions allow. -/
  rate_le : ∀ (z : n → ℝ) (w : m → ℝ), 2 * (z ⬝ᵥ P *ᵥ (A *ᵥ z + B *ᵥ w)) -
    2 * ∑ k, (q k * (w k * (C *ᵥ (A *ᵥ z + B *ᵥ w)) k) +
      t k * (w k * (r k * w k - (H *ᵥ z) k))) ≤ -δ * ‖z‖ ^ 2

/-- The storage `V` of the region, at `x`, for the rest point `x₀`. -/
@[expose] noncomputable def regionStorage (C : Matrix m n ℝ) (P : Matrix n n ℝ) (q : m → ℝ)
    (g : m → ℝ → ℝ) (e : m → ℝ) (x₀ x : n → ℝ) : ℝ :=
  (x - x₀) ⬝ᵥ P *ᵥ (x - x₀) +
    2 * ∑ k, q k * ∫ σ in (0 : ℝ)..-(C *ᵥ (x - x₀)) k, g k (e k - (C *ᵥ x₀) k + σ)

/-- An upper bound of `regionStorage` at the distance `z` from the rest point that does not depend
on the laws. Each integral is replaced by half the square of the excess over the resistance, where
`v₀ k` is the rest voltage of clamp `k`. -/
@[expose] noncomputable def regionBound (C : Matrix m n ℝ) (P : Matrix n n ℝ)
    (q r lo hi v₀ : m → ℝ) (z : n → ℝ) : ℝ :=
  z ⬝ᵥ P *ᵥ z + ∑ k, q k / r k *
    max 0 (max (v₀ k - (C *ᵥ z) k - hi k) (lo k - (v₀ k - (C *ᵥ z) k))) ^ 2

section Bound

variable {P : Matrix n n ℝ} {r q lo hi v₀ : m → ℝ}

private theorem regionStorage_le_regionBound {g : m → ℝ → ℝ} {e : m → ℝ} {x₀ : n → ℝ}
    (hr : ∀ k, 0 < r k) (hq : ∀ k, 0 ≤ q k) (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (he : ∀ k, e k - (C *ᵥ x₀) k = v₀ k) (hv₀ : ∀ k, v₀ k ∈ Icc (lo k) (hi k)) (x : n → ℝ) :
    regionStorage C P q g e x₀ x ≤ regionBound C P q r lo hi v₀ (x - x₀) := by
  rw [regionStorage, regionBound, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have h := mul_le_mul_of_nonneg_left ((hg k).mul_integral_le (hv₀ k) (-(C *ᵥ (x - x₀)) k))
    (div_nonneg (hq k) (hr k).le)
  rw [← sub_eq_add_neg] at h
  refine le_trans (le_of_eq ?_) h
  rw [he k]
  field_simp [(hr k).ne']

private theorem convexOn_regionBound (hP : P.PosSemidef) (hr : ∀ k, 0 < r k) (hq : ∀ k, 0 ≤ q k) :
    ConvexOn ℝ univ (regionBound C P q r lo hi v₀) := by
  have hlin (k : m) : ConvexOn ℝ univ fun z : n → ℝ =>
      max 0 (max (v₀ k - (C *ᵥ z) k - hi k) (lo k - (v₀ k - (C *ᵥ z) k))) := by
    let L := (LinearMap.proj k).comp C.mulVecLin
    have h₁ := (L.concaveOn (convex_univ (𝕜 := ℝ))).neg
    have h₂ := L.convexOn (convex_univ (𝕜 := ℝ))
    refine (convexOn_const 0 convex_univ).sup (ConvexOn.sup ?_ ?_)
    · refine (h₁.add_const (v₀ k - hi k)).congr fun z _ => ?_
      change -(C *ᵥ z) k + _ = _
      ring
    · refine (h₂.add_const (lo k - v₀ k)).congr fun z _ => ?_
      change (C *ᵥ z) k + _ = _
      ring
  refine (convexOn_dotProduct_mulVec hP).add ?_
  have := Finset.sum_induction (s := Finset.univ) _ (ConvexOn ℝ univ) (fun _ _ => ConvexOn.add)
    (convexOn_const 0 convex_univ) fun k _ =>
      ((hlin k).pow (fun _ _ => le_max_left _ _) 2).smul (div_nonneg (hq k) (hr k).le)
  rw [Finset.sum_fn] at this
  exact this

/-- **Finitely many bounds for a convex set of starts.** If `regionBound` is at most `1` at the
points of `S`, their convex hull lies in the region, whatever the laws are. -/
theorem regionStorage_le_one_of_mem_convexHull {g : m → ℝ → ℝ} {e : m → ℝ} {x₀ : n → ℝ}
    (hP : P.PosSemidef) (hr : ∀ k, 0 < r k) (hq : ∀ k, 0 ≤ q k)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k)) (he : ∀ k, e k - (C *ᵥ x₀) k = v₀ k)
    (hv₀ : ∀ k, v₀ k ∈ Icc (lo k) (hi k)) {S : Set (n → ℝ)}
    (hS : ∀ y ∈ S, regionBound C P q r lo hi v₀ (y - x₀) ≤ 1) {x : n → ℝ}
    (hx : x ∈ convexHull ℝ S) : regionStorage C P q g e x₀ x ≤ 1 := by
  refine (regionStorage_le_regionBound hr hq hg he hv₀ x).trans ?_
  have hconv := ((convexOn_regionBound (C := C) (lo := lo) (hi := hi) (v₀ := v₀)
    hP hr hq).convex_le 1).translate_preimage_left (-x₀)
  have := convexHull_min (fun y hy => ?_) hconv hx
  · simpa [sub_eq_add_neg] using this
  · simpa [sub_eq_add_neg] using hS y hy

end Bound

namespace IsRegionStorage

variable {P : Matrix n n ℝ} {H : Matrix m n ℝ} {r d q t lo hi : m → ℝ} {δ : ℝ}
  {g : m → ℝ → ℝ} {f : n → ℝ} {e : m → ℝ} {x₀ : n → ℝ}

/-- The rest voltages lie between the rails. -/
private theorem mem_Icc (h : IsRegionStorage A B C P H r d q t δ)
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k) (k : m) :
    e k - (C *ᵥ x₀) k ∈ Icc (lo k) (hi k) :=
  ⟨by linarith [(hd k).1, h.d_nonneg k], by linarith [(hd k).2, h.d_nonneg k]⟩

/-- The quadratic part is at most the storage. -/
private theorem quadratic_le (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k) (x : n → ℝ) :
    (x - x₀) ⬝ᵥ P *ᵥ (x - x₀) ≤ regionStorage C P q g e x₀ x := by
  have : 0 ≤ ∑ k, q k * ∫ σ in (0 : ℝ)..-(C *ᵥ (x - x₀)) k, g k (e k - (C *ᵥ x₀) k + σ) :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (h.q_nonneg k) ((hg k).integral_nonneg (h.mem_Icc hd k) _)
  rw [regionStorage]
  linarith

/-- The region is bounded. -/
private theorem exists_norm_sub_le (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k) :
    ∃ M, ∀ x, regionStorage C P q g e x₀ x ≤ 1 → ‖x - x₀‖ ≤ M := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_mul_sq_norm_le (f := fun z : n → ℝ => z ⬝ᵥ P *ᵥ z)
    (by fun_prop) (fun c y => by simp [mulVec_smul]; ring)
    fun y hy => by simpa using h.posDef.dotProduct_mulVec_pos hy
  refine ⟨√(1 / ε), fun x hx => Real.le_sqrt_of_sq_le ((le_div_iff₀' hε).2 ?_)⟩
  exact (hle _).trans ((h.quadratic_le hg hd x).trans hx)

/-- **The storage falls** along a solution, wherever its quadratic part is at most `1`. -/
private theorem exists_hasDerivWithinAt (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k)
    (hx₀ : field A B C g f e x₀ = 0) {x : ℝ → n → ℝ} {s : Set ℝ} {τ : ℝ}
    (hx : HasDerivWithinAt x (field A B C g f e (x τ)) s τ) :
    ∃ V', HasDerivWithinAt (fun τ => regionStorage C P q g e x₀ (x τ)) V' s τ ∧
      ((x τ - x₀) ⬝ᵥ P *ᵥ (x τ - x₀) ≤ 1 → V' ≤ -δ * ‖x τ - x₀‖ ^ 2) := by
  set v₀ := fun k => e k - (C *ᵥ x₀) k
  set z := x τ - x₀
  set w := fun k => g k (v₀ k + -(C *ᵥ z) k)
  have hw₀ : (fun k => g k (e k - (C *ᵥ x₀) k)) = 0 :=
    funext fun k => (hg k).eq_zero _ (h.mem_Icc hd k)
  have hfield : field A B C g f e (x τ) = A *ᵥ z + B *ᵥ w := by
    have hv : (fun k => g k (e k - (C *ᵥ x τ) k)) = w := funext fun k => by
      simp only [w, v₀, z, mulVec_sub, Pi.sub_apply]
      ring_nf
    rw [field, hw₀, mulVec_zero, add_zero] at hx₀
    rw [field, hv, mulVec_sub, eq_neg_of_add_eq_zero_right hx₀]
    abel
  rw [hfield] at hx
  have hz : HasDerivWithinAt (fun τ => x τ - x₀) (A *ᵥ z + B *ᵥ w) s τ := hx.sub_const x₀
  have hC k : HasDerivWithinAt (fun τ => -(C *ᵥ (x τ - x₀)) k) (-(C *ᵥ (A *ᵥ z + B *ᵥ w)) k) s τ :=
    (hasDerivWithinAt_pi.1
      ((C.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt τ hz)) k).neg
  refine ⟨_, (Matrix.hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt hz).add
    ((HasDerivWithinAt.fun_sum fun k _ => (hasDerivWithinAt_integral
      (f := fun σ => g k (v₀ k + σ)) ((hg k).continuous.comp (by fun_prop)) (hC k)).const_mul
        (q k)).const_mul 2), fun hle => ?_⟩
  have hsym : (A *ᵥ z + B *ᵥ w) ⬝ᵥ P *ᵥ z = z ⬝ᵥ P *ᵥ (A *ᵥ z + B *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      show Pᵀ = P by simpa using h.posDef.isHermitian.eq]
  have hsector k : t k * (w k * (r k * w k - (H *ᵥ z) k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.t_nonneg k) ((hg k).mul_sub_nonpos (hd k).1 (hd k).2 (by
      rw [show -(C *ᵥ z) k - (H *ᵥ z) k = -((C *ᵥ z) k + (H *ᵥ z) k) by ring, abs_neg]
      exact abs_le_of_sq_le_sq ((h.sq_le z k).trans
        (mul_le_of_le_one_right (sq_nonneg _) hle)) (h.d_nonneg k)))
  have hrate := h.rate_le z w
  rw [Finset.sum_add_distrib] at hrate
  have hsum : ∑ k, q k * (w k * -(C *ᵥ (A *ᵥ z + B *ᵥ w)) k) =
      -∑ k, q k * (w k * (C *ᵥ (A *ᵥ z + B *ᵥ w)) k) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hsym, hsum]
  linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hsector k]

/-- **The region is not left.** -/
theorem storage_le_one (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k)
    (hx₀ : field A B C g f e x₀ = 0) {x : ℝ → n → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hx : ∀ τ ∈ Icc 0 s, HasDerivWithinAt x (field A B C g f e (x τ)) (Icc 0 s) τ)
    (hstart : regionStorage C P q g e x₀ (x 0) ≤ 1) : regionStorage C P q g e x₀ (x s) ≤ 1 := by
  choose! V' hV hV' using fun τ (hτ : τ ∈ Icc 0 s) =>
    h.exists_hasDerivWithinAt hg hd hx₀ (hx τ hτ)
  refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := s) (B := fun _ => 1)
    (fun τ hτ => (hV τ hτ).continuousWithinAt)
    (fun τ hτ => (hV τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ))
    hstart (fun τ => hasDerivAt_const τ _) (fun τ hτ he => ?_) (right_mem_Icc.2 hs)
  refine (hV' τ (Ico_subset_Icc_self hτ) ((h.quadratic_le hg hd _).trans he.le)).trans_lt ?_
  have hne : x τ - x₀ ≠ 0 := fun h₀ => by simp [regionStorage, h₀] at he
  have := mul_pos h.δ_pos (pow_pos (norm_pos_iff.2 hne) 2)
  linarith

/-- **A solution on `[0, ∞)` exists from every start in the region**, for locally Lipschitz laws. -/
theorem exists_solution (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k)) (hl : ∀ k, LocallyLipschitz (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k)
    (hx₀ : field A B C g f e x₀ = 0) {a : n → ℝ} (ha : regionStorage C P q g e x₀ a ≤ 1) :
    ∃ x : ℝ → n → ℝ, x 0 = a ∧
      ∀ τ ≥ 0, HasDerivWithinAt x (field A B C g f e (x τ)) (Ici 0) τ := by
  obtain ⟨M, hM⟩ := h.exists_norm_sub_le hg hd
  refine exists_hasDerivWithinAt_Ici_of_bounded (F := fun _ => field A B C g f e)
    (fun _ => continuousOn_const) (fun R => (exists_lipschitzOnWith_field hl R).imp
      fun _ hK _ _ => hK) fun T => ⟨M + ‖x₀‖, fun s hs x hxa hx => ?_⟩
  have := hM _ (h.storage_le_one hg hd hx₀ hs.1 hx (by rwa [hxa]))
  exact (norm_le_norm_sub_add _ x₀).trans (by gcongr)

/-- **Every solution from the region converges to the rest point.** -/
theorem tendsto (h : IsRegionStorage A B C P H r d q t δ)
    (hg : ∀ k, IsRailLaw (r k) (lo k) (hi k) (g k))
    (hd : ∀ k, lo k + d k ≤ e k - (C *ᵥ x₀) k ∧ e k - (C *ᵥ x₀) k + d k ≤ hi k)
    (hx₀ : field A B C g f e x₀ = 0) {x : ℝ → n → ℝ}
    (hx : ∀ τ ≥ 0, HasDerivWithinAt x (field A B C g f e (x τ)) (Ici 0) τ)
    (hstart : regionStorage C P q g e x₀ (x 0) ≤ 1) : Tendsto x atTop (𝓝 x₀) := by
  have hle τ (hτ : τ ≥ 0) : regionStorage C P q g e x₀ (x τ) ≤ 1 :=
    h.storage_le_one hg hd hx₀ hτ (fun s hs => (hx s hs.1).mono Icc_subset_Ici_self) hstart
  obtain ⟨M, hM⟩ := h.exists_norm_sub_le hg hd
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ M).exists_bound_of_continuousOn
    (continuous_field (A := A) (B := B) (C := C) (f := f) (e := e)
      fun k => (hg k).continuous).continuousOn
  choose! V' hV hV' using fun τ (hτ : τ ≥ 0) => h.exists_hasDerivWithinAt hg hd hx₀ (hx τ hτ)
  suffices hz : Tendsto (fun τ => x τ - x₀) atTop (𝓝 0) by simpa using hz.add_const x₀
  refine tendsto_zero_of_dissipation h.δ_pos (c := 0) (fun τ hτ => ?_) hV
    (fun τ hτ => hV' τ hτ ((h.quadratic_le hg hd _).trans (hle τ hτ)))
    (fun τ hτ => (hx τ hτ).sub_const x₀) fun τ hτ => hK _ (mem_closedBall_iff_norm.2
      (hM _ (hle τ hτ)))
  exact (by simpa using h.posDef.posSemidef.dotProduct_mulVec_nonneg (x τ - x₀) :
    0 ≤ (x τ - x₀) ⬝ᵥ P *ᵥ (x τ - x₀)).trans (h.quadratic_le hg hd _)

end IsRegionStorage

end ClippedFeedback

end Cslib.ForMathlib
