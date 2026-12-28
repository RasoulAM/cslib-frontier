/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Perceptron
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The perceptron cycling theorem

Novikoff's bound limits the number of mistakes of the perceptron on examples that some vector
separates with a positive margin. Without separation the perceptron can err forever. The
**perceptron cycling theorem** [MinskyPapert1969] [BlockLevin1970] says that its weight vector
still stays bounded when the examples come from a finite set, in any order.

The result is a statement about walks. Let `V` be a finite set of vectors of a real inner product
space and let `K` be a real number. A walk is admissible if each step adds some `v ∈ V` with
`⟪v, w⟫ ≤ K`, where `w` is the current point. The norm of an admissible walk exceeds its first value
by at most a constant that depends only on `V` and `K`. The perceptron is the case `K = 0`, with the
vectors `s(y) • x` and `0` as steps. The bound also holds if steps are shortened by factors in
`[0, 1]`, as in relaxation methods for linear inequalities [AmaldiHauser2005].

The proof is by induction on `V`. Let `R` be the norm at some time, and suppose that it does not
drop below `R` afterwards. By the pigeonhole principle there is a gap in the sizes of the numbers
`|⟪v, w⟫| / R`. The `v` below the gap form a proper subset `U` of `V`, and the walk is nearly
orthogonal to them. A step outside `U` would bring the norm below `R`, so only steps in `U` occur,
and the induction hypothesis bounds the walk.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdmissibleWalk`: walks with steps in a finite
  set whose inner product with the current point is at most `K`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.AdmissiblePartialWalk`: the same with steps
  shortened by factors in `[0, 1]`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.exists_norm_le_of_admissibleWalk`: admissible
  walks are bounded.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.exists_norm_le_of_admissiblePartialWalk`: the
  same for shortened steps.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.exists_norm_perceptronWeight_le`: the
  perceptron cycling theorem.

## References

* [E. Amaldi, R. Hauser, *Boundedness theorems for the relaxation method*][AmaldiHauser2005]
* [H. D. Block, S. A. Levin, *On the boundedness of an iterative procedure for solving a system of
  linear inequalities*][BlockLevin1970]
* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open Submodule RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first `N` steps of `w` add vectors of `V` whose inner product with the current point is
at most `K`. -/
@[expose] def AdmissibleWalk (V : Finset E) (K : ℝ) (w : ℕ → E) (N : ℕ) : Prop :=
  ∀ t < N, ∃ v ∈ V, w (t + 1) = w t + v ∧ ⟪v, w t⟫ ≤ K

/-- `M` bounds the growth of the norm for all admissible walks inside the span of `V`. -/
private def SpanBound (V : Finset E) (K M : ℝ) : Prop :=
  ∀ (w : ℕ → E) (N : ℕ), AdmissibleWalk V K w N → w 0 ∈ span ℝ (V : Set E) → ‖w N‖ ≤ ‖w 0‖ + M

/-- The span of a finite set is complete, so projections on it exist in every space. -/
private lemma hasOrthogonalProjection_span (U : Finset E) :
    (span ℝ (U : Set E)).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (span ℝ (U : Set E)) := FiniteDimensional.span_finset ℝ U
  have : CompleteSpace (span ℝ (U : Set E)) := FiniteDimensional.completeSpace ℝ _
  infer_instance

attribute [local instance] hasOrthogonalProjection_span

/-- Projecting on the span of `U` keeps the inner products with the elements of `U`. -/
private lemma inner_proj {U : Finset E} {v : E} (hv : v ∈ U) (x : E) :
    ⟪v, (span ℝ (U : Set E)).starProjection x⟫ = ⟪v, x⟫ := by
  have h := (span ℝ (U : Set E)).sub_starProjection_mem_orthogonal x
  have h2 := (Submodule.mem_orthogonal _ _).1 h v (subset_span (by exact_mod_cast hv))
  rw [inner_sub_right] at h2
  linarith

/-- The projection of a walk with steps in `U` is a walk with steps in `U`. -/
private lemma AdmissibleWalk.proj {U : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ}
    (h : AdmissibleWalk U K w N) :
    AdmissibleWalk U K (fun t => (span ℝ (U : Set E)).starProjection (w t)) N := by
  intro t ht
  obtain ⟨v, hv, h1, h2⟩ := h t ht
  refine ⟨v, hv, ?_, by rw [inner_proj hv]; exact h2⟩
  have hv' : (span ℝ (U : Set E)).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.2 (subset_span (by exact_mod_cast hv))
  simp only [h1, map_add, hv']

/-- The part orthogonal to the steps does not change. -/
private lemma AdmissibleWalk.sub_proj {U : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ}
    (h : AdmissibleWalk U K w N) :
    ∀ t ≤ N, w t - (span ℝ (U : Set E)).starProjection (w t)
      = w 0 - (span ℝ (U : Set E)).starProjection (w 0) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    obtain ⟨v, hv, h1, -⟩ := h t (by omega)
    have hv' : (span ℝ (U : Set E)).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.2 (subset_span (by exact_mod_cast hv))
    rw [← ih (by omega), h1, map_add, hv']
    abel

/-- Vectors in the span of a finite set are controlled by their inner products with the set. -/
private lemma exists_gamma (U : Finset E) : ∃ γ : ℝ, 1 ≤ γ ∧ ∀ (x : E) (c : ℝ), 0 ≤ c →
    (∀ u ∈ U, |⟪u, x⟫| ≤ c) → ‖(span ℝ (U : Set E)).starProjection x‖ ≤ γ * c := by
  classical
  have : FiniteDimensional ℝ (span ℝ (U : Set E)) := FiniteDimensional.span_finset ℝ U
  let S := span ℝ (U : Set E)
  let T : S →ₗ[ℝ] (U → ℝ) :=
    LinearMap.pi fun u => ((innerSL ℝ (u : E)).toLinearMap).comp S.subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h0 : ∀ u ∈ U, ⟪u, (m : E)⟫ = 0 := fun u hu => by
      simpa [T] using congrFun hm ⟨u, hu⟩
    have h1 : (m : E) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact h0 y (by exact_mod_cast hy)
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_left, hy, mul_zero]
    have h2 : ⟪(m : E), (m : E)⟫ = 0 := (Submodule.mem_orthogonal _ _).1 h1 _ m.property
    exact Subtype.ext (inner_self_eq_zero.1 h2)
  obtain ⟨κ, -, hκ⟩ := T.exists_antilipschitzWith hT
  refine ⟨max 1 κ, le_max_left _ _, fun x c hc h => ?_⟩
  let p : S := ⟨S.starProjection x, S.starProjection_apply_mem x⟩
  have h1 : ‖p‖ ≤ κ * ‖T p‖ := by
    have := hκ.le_mul_dist p 0
    simpa [dist_zero_right] using this
  have h2 : ‖T p‖ ≤ c := by
    refine (pi_norm_le_iff_of_nonneg hc).2 fun u => ?_
    have : T p u = ⟪(u : E), x⟫ := by
      change ⟪(u : E), S.starProjection x⟫ = _
      exact inner_proj u.property x
    rw [this, Real.norm_eq_abs]
    exact h u u.property
  calc ‖S.starProjection x‖ = ‖p‖ := rfl
    _ ≤ κ * ‖T p‖ := h1
    _ ≤ max 1 κ * c := mul_le_mul (le_max_right _ _) h2 (norm_nonneg _) (by positivity)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Among `card V + 1` disjoint scales one contains no number `f v`. -/
private lemma exists_gap (V : Finset E) (f : E → ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ j ≤ V.card, ∀ v ∈ V, f v ≤ δ ^ (j + 2) ∨ δ ^ (j + 1) < f v := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ j : Fin (V.card + 1), ∃ v ∈ V, δ ^ (j.val + 2) < f v ∧ f v ≤ δ ^ (j.val + 1) :=
    fun j => hcon j.val (by omega)
  choose g hg h2 h3 using hc
  have key : ∀ i j : Fin (V.card + 1), i.val < j.val → g i ≠ g j := by
    intro i j hij he
    have h4 : δ ^ (j.val + 1) ≤ δ ^ (i.val + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
    have h5 := h2 i
    have h6 := h3 j
    rw [he] at h5
    linarith
  have hinj : Function.Injective g := by
    intro i j he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd he (key i j h)
    · exact Fin.ext h
    · exact absurd he.symm (key j i h)
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := V) g (fun j _ => hg j)
    hinj.injOn
  simp at this

/-- A walk with steps in `U` that starts at `x`, nearly orthogonal to `U`. -/
private lemma norm_le_of_starProjection_le {U : Finset E} {K M γ c : ℝ} (hM : 0 ≤ M)
    (hB : SpanBound U K M) {w : ℕ → E} {N : ℕ} (h : AdmissibleWalk U K w N)
    (hγ : ‖(span ℝ (U : Set E)).starProjection (w 0)‖ ≤ γ * c) :
    ‖w N‖ ≤ ‖w 0‖ + M ∧ ‖w N‖ ^ 2 ≤ ‖w 0‖ ^ 2 + 2 * (γ * c) * M + M ^ 2 ∧
      ‖w N - w 0‖ ≤ 2 * (γ * c) + M := by
  set S := span ℝ (U : Set E) with hS
  have h1 : ‖S.starProjection (w N)‖ ≤ ‖S.starProjection (w 0)‖ + M :=
    hB _ N h.proj (S.starProjection_apply_mem _)
  have h2 := h.sub_proj N le_rfl
  have e1 := S.norm_sq_eq_add_norm_sq_starProjection (w N)
  have e2 := S.norm_sq_eq_add_norm_sq_starProjection (w 0)
  have o : ∀ x : E, Sᗮ.starProjection x = x - S.starProjection x := fun x => by
    rw [Submodule.starProjection_orthogonal]; simp
  rw [o, h2] at e1
  rw [o] at e2
  have h3 : ‖S.starProjection (w 0)‖ ≤ ‖w 0‖ := S.norm_starProjection_apply_le _
  have p1 := norm_nonneg (S.starProjection (w N))
  have p0 := norm_nonneg (S.starProjection (w 0))
  have h4 : ‖w N‖ ^ 2 ≤ ‖w 0‖ ^ 2 + 2 * ‖S.starProjection (w 0)‖ * M + M ^ 2 := by nlinarith
  refine ⟨?_, by nlinarith, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  · have : w N - w 0 = S.starProjection (w N) - S.starProjection (w 0) := by
      calc w N - w 0 = (w N - S.starProjection (w N)) + S.starProjection (w N) - w 0 := by abel
        _ = (w 0 - S.starProjection (w 0)) + S.starProjection (w N) - w 0 := by rw [h2]
        _ = _ := by abel
    rw [this]
    calc _ ≤ ‖S.starProjection (w N)‖ + ‖S.starProjection (w 0)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

/-- Finitely many nonnegative numbers have a common upper bound that is at least `1`. -/
private lemma exists_one_le_forall_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ C, 1 ≤ C ∧ ∀ i ∈ s, f i ≤ C := by
  refine ⟨1 + ∑ i ∈ s, f i, ?_, fun i hi => ?_⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ s) => hf i]
  · linarith [Finset.single_le_sum (fun j _ => hf j) hi]

/-- Bounds may be enlarged. -/
private lemma SpanBound.mono {V : Finset E} {K M M' : ℝ} (h : SpanBound V K M) (hM : M ≤ M') :
    SpanBound V K M' :=
  fun w N hw h0 => (h w N hw h0).trans (by linarith)

/-- A walk that starts in the span of its steps stays there. -/
private lemma AdmissibleWalk.mem_span {V : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ}
    (h : AdmissibleWalk V K w N)
    (h0 : w 0 ∈ span ℝ (V : Set E)) : ∀ t ≤ N, w t ∈ span ℝ (V : Set E) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    obtain ⟨v, hv, h1, -⟩ := h t (by omega)
    rw [h1]
    exact add_mem (ih (by omega)) (subset_span (by exact_mod_cast hv))

/-- A step that leaves the slab: the norm drops below its old value. -/
private lemma norm_add_lt_of_slab {x y v : E} {K M a R e : ℝ} (hR : ‖x‖ = R) (hM : 0 ≤ M)
    (ha : ‖v‖ ≤ a) (hy : ‖y‖ ^ 2 ≤ R ^ 2 + e * R / 2 + M ^ 2) (hd : a * ‖y - x‖ ≤ e * R / 4 + a * M)
    (hv : e * R < |⟪v, x⟫|) (hK : ⟪v, y⟫ ≤ K)
    (hbig : (M + a) ^ 2 + 2 * (K + a * M) < e * R) (hK0 : 0 ≤ K) : ‖y + v‖ < R := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hR0 : 0 ≤ R := hR ▸ norm_nonneg x
  have haM : 0 ≤ a * M := mul_nonneg ha0 hM
  have h1 : |⟪v, y - x⟫| ≤ e * R / 4 + a * M :=
    ((abs_real_inner_le_norm v (y - x)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))).trans hd
  rw [inner_sub_right] at h1
  have h2 := abs_le.1 h1
  have h3 : ⟪v, x⟫ < -(e * R) := by
    rcases lt_abs.1 hv with h | h
    · nlinarith [h2.1, sq_nonneg (M + a)]
    · linarith
  have h4 : ‖y + v‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪v, y⟫ + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
  have h5 : ‖v‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h6 : ‖y + v‖ ^ 2 < R ^ 2 := by nlinarith [h2.2]
  exact lt_of_pow_lt_pow_left₀ 2 hR0 h6

/-- As long as the norm does not drop below its first value `‖w 0‖`, and this value is large, the
norm grows by at most `M`, where `M` bounds the walks with steps in proper subsets of `V`. -/
private lemma norm_le_of_forall_norm_le {V : Finset E} {K M γ a δ : ℝ} (hK : 0 ≤ K) (hM1 : 1 ≤ M)
    (hM : ∀ U ⊂ V, SpanBound U K M) (hγ : ∀ U ⊆ V, ∀ (x : E) (c : ℝ), 0 ≤ c →
      (∀ u ∈ U, |⟪u, x⟫| ≤ c) → ‖(span ℝ (U : Set E)).starProjection x‖ ≤ γ * c)
    (ha1 : 1 ≤ a) (ha : ∀ v ∈ V, ‖v‖ ≤ a) (hδ0 : 0 < δ) (hδ1 : δ < 1) (d1 : γ * δ ≤ 1 / 8)
    (d2 : a * γ * δ ≤ 1 / 8) (d3 : γ * M * δ ≤ 1 / 8) {w : ℕ → E} {N : ℕ}
    (hw : AdmissibleWalk V K w N) (h0 : w 0 ∈ span ℝ (V : Set E)) (hR0 : 0 < ‖w 0‖)
    (hR : (M + a) ^ 2 + 2 * (K + a * M) < δ ^ (V.card + 1) * ‖w 0‖)
    (hno : ∀ t, 0 < t → t ≤ N → ‖w 0‖ ≤ ‖w t‖) : ‖w N‖ ≤ ‖w 0‖ + M := by
  classical
  obtain ⟨j, hj, hgap⟩ := exists_gap V (fun v => |⟪v, w 0⟫| / ‖w 0‖) hδ0 hδ1
  -- all steps lie in the set `U` of the vectors below the gap
  let U := V.filter fun v => |⟪v, w 0⟫| ≤ δ ^ (j + 2) * ‖w 0‖
  have hUV : U ⊆ V := Finset.filter_subset _ _
  have hee : δ ^ (j + 2) = δ * δ ^ (j + 1) := pow_succ' δ (j + 1)
  have he1 : δ ^ (j + 1) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
  have heR : 0 < δ ^ (j + 1) * ‖w 0‖ := by positivity
  have hbig : (M + a) ^ 2 + 2 * (K + a * M) < δ ^ (j + 1) * ‖w 0‖ :=
    hR.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)) hR0.le)
  have hP : ‖(span ℝ (U : Set E)).starProjection (w 0)‖ ≤ γ * (δ ^ (j + 2) * ‖w 0‖) :=
    hγ U hUV (w 0) _ (by positivity) fun u hu => (Finset.mem_filter.1 hu).2
  have hU : U ⊂ V := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hUV, fun hE => ?_⟩
    rw [hE, Submodule.starProjection_eq_self_iff.2 h0, hee] at hP
    nlinarith [mul_le_mul_of_nonneg_right d1 heR.le, mul_le_mul_of_nonneg_right he1 hR0.le]
  have hwU : ∀ n ≤ N, AdmissibleWalk U K w n := by
    intro n
    induction n with
    | zero =>
      intro _ t ht
      omega
    | succ n ihn =>
      intro hn t ht
      have hw' := ihn (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
      · exact hw' t h
      obtain ⟨v, hv, h1, h2⟩ := hw t (by omega)
      refine ⟨v, ?_, h1, h2⟩
      by_contra hvU
      have hout : δ ^ (j + 1) * ‖w 0‖ < |⟪v, w 0⟫| := by
        rcases hgap v hv with h | h
        · exact absurd (Finset.mem_filter.2 ⟨hv, (div_le_iff₀ hR0).1 h⟩) hvU
        · exact (lt_div_iff₀ hR0).1 h
      obtain ⟨-, n2, n3⟩ := norm_le_of_starProjection_le (by linarith) (hM U hU) hw' hP
      rw [hee] at n2 n3
      have h3 := norm_add_lt_of_slab rfl (by linarith) (ha v hv) (e := δ ^ (j + 1)) (y := w t)
        (by nlinarith [mul_le_mul_of_nonneg_right d3 heR.le])
        (by nlinarith [mul_le_mul_of_nonneg_left n3 (by linarith : (0 : ℝ) ≤ a),
          mul_le_mul_of_nonneg_right d2 heR.le])
        hout h2 hbig hK
      have h4 := hno (t + 1) (by omega) hn
      rw [h1] at h4
      linarith
  exact (norm_le_of_starProjection_le (by linarith) (hM U hU) (hwU N le_rfl) hP).1

/-- The induction step over the set `V` of admissible steps. Look at the last time `s` at which the
norm is at most `‖w 0‖ + R0 + a`. Either `s` is the end of the walk, or the norm at time `s` is
large and does not drop below its value afterwards, so `norm_le_of_forall_norm_le` applies. -/
private lemma exists_spanBound_step (V : Finset E) {K : ℝ} (hK : 0 ≤ K)
    (ih : ∀ U ⊂ V, ∃ M, 0 ≤ M ∧ SpanBound U K M) : ∃ M, 0 ≤ M ∧ SpanBound V K M := by
  classical
  -- common constants for all proper subsets
  have ih' : ∀ U : Finset E, ∃ M, 0 ≤ M ∧ (U ⊂ V → SpanBound U K M) := fun U => by
    by_cases h : U ⊂ V
    · obtain ⟨M, h0, h1⟩ := ih U h
      exact ⟨M, h0, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose m hm0 hm using ih'
  choose g hg1 hg using fun U : Finset E => exists_gamma U
  obtain ⟨M, hM1, hM⟩ := exists_one_le_forall_le V.powerset m hm0
  obtain ⟨γ, hγ1, hγ⟩ :=
    exists_one_le_forall_le V.powerset g fun U => zero_le_one.trans (hg1 U)
  obtain ⟨a, ha1, ha⟩ := exists_one_le_forall_le V (fun v => ‖v‖) norm_nonneg
  have haM : 1 ≤ a * M := one_le_mul_of_one_le_of_one_le ha1 hM1
  have hD : 1 ≤ a * γ * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hγ1) hM1
  -- the ratio `δ` of the scales and the radius `R0` from which on the gap argument works
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (a * γ * M) = 1 / 8 :=
    ⟨1 / (8 * (a * γ * M)), by positivity, by field_simp⟩
  have hδ1 : δ < 1 := by nlinarith
  have d : ∀ x y, 0 ≤ x → 1 ≤ y → x * y = a * γ * M → x * δ ≤ 1 / 8 := fun x y hx hy h => by
    rw [← h] at hδ
    nlinarith [mul_nonneg (mul_nonneg hx hδ0.le) (sub_nonneg.2 hy)]
  have hc0 : 0 < δ ^ (V.card + 1) := pow_pos hδ0 _
  obtain ⟨R0, hR01, hcR⟩ :
      ∃ R0 : ℝ, 1 ≤ R0 ∧ (M + a) ^ 2 + 2 * (K + a * M) < δ ^ (V.card + 1) * R0 := by
    have hT0 : 0 ≤ (M + a) ^ 2 + 2 * (K + a * M) := by positivity
    refine ⟨1 + ((M + a) ^ 2 + 2 * (K + a * M)) / δ ^ (V.card + 1), ?_, ?_⟩
    · linarith [div_nonneg hT0 hc0.le]
    · rw [mul_one_add, mul_div_cancel₀ _ hc0.ne']
      linarith
  refine ⟨R0 + a + M, by linarith, fun w N hw h0 => ?_⟩
  have hw0 := norm_nonneg (w 0)
  let s := Nat.findGreatest (fun t => ‖w t‖ ≤ ‖w 0‖ + R0 + a) N
  have hsN : s ≤ N := Nat.findGreatest_le _
  have hsB : ‖w s‖ ≤ ‖w 0‖ + R0 + a :=
    Nat.findGreatest_spec (P := fun t => ‖w t‖ ≤ ‖w 0‖ + R0 + a) (Nat.zero_le N) (by linarith)
  have hs : ∀ t, s < t → t ≤ N → ‖w 0‖ + R0 + a < ‖w t‖ := fun t h1 h2 =>
    not_le.1 (Nat.findGreatest_is_greatest h1 h2)
  rcases hsN.eq_or_lt with h | h
  · rw [← h]
    linarith
  have hsR : R0 ≤ ‖w s‖ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, h1, -⟩ := hw s h
    have h2 := hs (s + 1) (by omega) (by omega)
    rw [h1] at h2
    linarith [norm_add_le (w s) v, ha v hv]
  have h3 := norm_le_of_forall_norm_le hK hM1
    (fun U hU => (hm U hU).mono (hM U (Finset.mem_powerset.2 hU.subset)))
    (fun U hU x c hc h => (hg U x c hc h).trans
      (mul_le_mul_of_nonneg_right (hγ U (Finset.mem_powerset.2 hU)) hc))
    ha1 ha hδ0 hδ1 (d γ (a * M) (by linarith) haM (by ring))
    (d (a * γ) M (by positivity) hM1 rfl) (d (γ * M) a (by positivity) ha1 (by ring))
    (w := fun i => w (s + i)) (N := N - s)
    (fun t ht => by simpa [add_assoc] using hw (s + t) (by omega))
    (by simpa using hw.mem_span h0 s hsN) (by linarith : 0 < ‖w s‖)
    (hcR.trans_le (mul_le_mul_of_nonneg_left hsR hc0.le))
    (fun t h1 h2 => by
      have := hs (s + t) (by omega) (by omega)
      simp only [add_zero]
      linarith)
  simp only [add_zero, Nat.add_sub_cancel' hsN] at h3
  linarith

/-- **Bounded walks, full steps.** The norm of a walk that adds `v ∈ V` only when
`⟪v, w⟫ ≤ K` exceeds its first value by at most a constant that depends only on `V` and `K`. -/
theorem exists_norm_le_of_admissibleWalk (V : Finset E) (K : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ (w : ℕ → E) (N : ℕ), AdmissibleWalk V K w N → ‖w N‖ ≤ ‖w 0‖ + M := by
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ SpanBound V (max K 0) M := by
    induction V using Finset.strongInduction with
    | H V ih => exact exists_spanBound_step V (le_max_right K 0) ih
  refine ⟨M, hM0, fun w N hw => ?_⟩
  replace hw : AdmissibleWalk V (max K 0) w N := fun t ht => by
    obtain ⟨v, hv, h1, h2⟩ := hw t ht
    exact ⟨v, hv, h1, h2.trans (le_max_left K 0)⟩
  exact (norm_le_of_starProjection_le (c := ‖(span ℝ (V : Set E)).starProjection (w 0)‖) (γ := 1)
    hM0 hM hw (by simp)).1

/-- As `AdmissibleWalk`, but each step may be shortened by a factor in `[0, 1]`. -/
@[expose] def AdmissiblePartialWalk (V : Finset E) (K : ℝ) (w : ℕ → E) (N : ℕ) : Prop :=
  ∀ t < N, ∃ v ∈ V, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ w (t + 1) = w t + l • v ∧ ⟪v, w t⟫ ≤ K

/-- **Bounded walks, partial steps.** The bound of `exists_norm_le_of_admissibleWalk` also holds,
with another constant, if each step may be shortened. -/
theorem exists_norm_le_of_admissiblePartialWalk (V : Finset E) (K : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ (w : ℕ → E) (N : ℕ), AdmissiblePartialWalk V K w N → ‖w N‖ ≤ ‖w 0‖ + M := by
  classical
  set S : ℝ := ∑ v ∈ V, ‖v‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun v _ => norm_nonneg v
  have hrem : ∀ r : E → ℝ, (∀ v, 0 ≤ r v ∧ r v < 1) → ‖∑ v ∈ V, r v • v‖ ≤ S := fun r hr => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr y).2.le
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_admissibleWalk V (K + S * S)
  refine ⟨M + S, by linarith, fun w N hw => ?_⟩
  -- a full walk `u` of length `n` and remainders `r v` in `[0, 1)`
  have key : ∀ t ≤ N, ∃ (u : ℕ → E) (n : ℕ) (r : E → ℝ), AdmissibleWalk V (K + S * S) u n ∧
      u 0 = w 0 ∧ (∀ v, 0 ≤ r v ∧ r v < 1) ∧ w t = u n + ∑ v ∈ V, r v • v := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => w 0, 0, fun _ => 0, fun t ht => by omega, rfl,
        fun _ => ⟨le_rfl, one_pos⟩, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨u, n, r, hu, hu0, hr, he⟩ := ih (by omega)
      obtain ⟨v, hv, l, hl0, hl1, h1, h2⟩ := hw t (by omega)
      have hsum : ∀ x : ℝ, ∑ y ∈ V, (Function.update r v x) y • y
          = ∑ y ∈ V, r y • y + (x - r v) • v := by
        intro x
        rw [← Finset.add_sum_erase V _ hv, ← Finset.add_sum_erase V (fun y => r y • y) hv]
        have : ∑ y ∈ V.erase v, (Function.update r v x) y • y = ∑ y ∈ V.erase v, r y • y :=
          Finset.sum_congr rfl fun y hy => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [this, Function.update_self, sub_smul]
        abel
      by_cases hlt : r v + l < 1
      · refine ⟨u, n, Function.update r v (r v + l), hu, hu0, fun y => ?_, ?_⟩
        · by_cases hy : y = v
          · subst hy
            rw [Function.update_self]
            exact ⟨by linarith [(hr y).1], hlt⟩
          · rw [Function.update_of_ne hy]
            exact hr y
        · rw [h1, he, hsum, add_sub_cancel_left, add_assoc]
      · refine ⟨fun i => if i ≤ n then u i else u n + v, n + 1,
          Function.update r v (r v + l - 1), ?_, by simpa using hu0, fun y => ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · obtain ⟨y, hy, h3, h4⟩ := hu i h
            refine ⟨y, hy, ?_, ?_⟩
            · simp only [ite_eq_left (show i + 1 ≤ n by omega), ite_eq_left h.le, h3]
            · simpa only [ite_eq_left h.le] using h4
          · subst h
            refine ⟨v, hv, by simp, ?_⟩
            simp only [le_refl, ite_true]
            have h6 : ‖v‖ ≤ S := Finset.single_le_sum (fun y _ => norm_nonneg y) hv
            have h7 : u i = w t - ∑ y ∈ V, r y • y := by rw [he]; abel
            rw [h7, inner_sub_right]
            have h8 := (abs_real_inner_le_norm v (∑ y ∈ V, r y • y)).trans
              (mul_le_mul h6 (hrem r hr) (norm_nonneg _) hS0)
            linarith [(abs_le.1 h8).1]
        · by_cases hy : y = v
          · subst hy
            rw [Function.update_self]
            exact ⟨by linarith, by linarith [(hr y).2]⟩
          · rw [Function.update_of_ne hy]
            exact hr y
        · rw [h1, he, hsum]
          simp only [show ¬ (n + 1 ≤ n) by omega, ite_false]
          rw [show r v + l - 1 - r v = l - 1 by ring, sub_smul, one_smul]
          abel
  obtain ⟨u, n, r, hu, hu0, hr, he⟩ := key N le_rfl
  have h1 := hM u n hu
  rw [he]
  rw [hu0] at h1
  linarith [norm_add_le (u n) (∑ y ∈ V, r y • y), hrem r hr]

/-- The condition on the inner products is needed: a walk that repeats one nonzero step leaves
every ball. -/
private example (v : E) (hv : v ≠ 0) (M : ℝ) :
    ∃ (w : ℕ → E) (N : ℕ), (∀ t < N, w (t + 1) = w t + v) ∧ ‖w 0‖ + M < ‖w N‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖v‖)
  refine ⟨fun t => (t : ℝ) • v, n, fun t _ => by simp [add_smul], ?_⟩
  have := (div_lt_iff₀ (norm_pos_iff.2 hv)).1 hn
  simpa [norm_smul] using this

/-- Admissible walks of every length exist, also ones that move in every step: on the real line,
take the steps `1` and `-1` in turn. -/
private example (N : ℕ) :
    AdmissibleWalk ({1, -1} : Finset ℝ) 0 (fun t => if Even t then 0 else 1) N := by
  intro t _
  by_cases h : Even t
  · exact ⟨1, by simp, by simp [h, Nat.even_add_one], by simp [h]⟩
  · exact ⟨-1, by simp, by simp [h, Nat.even_add_one], by simp [h]⟩

/-- **The perceptron cycling theorem** [MinskyPapert1969] [BlockLevin1970]: if all examples come
from a finite set `P`, the weight vector of the perceptron stays in a ball that depends only on
`P`, for every sequence of examples and without any assumption of separability. -/
theorem exists_norm_perceptronWeight_le (P : Finset (E × Bool)) :
    ∃ M, ∀ S : List (E × Bool), (∀ p ∈ S, p ∈ P) → ‖perceptronWeight S‖ ≤ M := by
  classical
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_admissibleWalk
    (insert 0 (P.image fun p => signedLabel p.2 • p.1)) 0
  refine ⟨M, fun S hS => ?_⟩
  have hwalk : AdmissibleWalk (insert 0 (P.image fun p => signedLabel p.2 • p.1)) 0
      (fun t => perceptronWeight (S.take t)) S.length := by
    intro t ht
    have hstep : perceptronWeight (S.take (t + 1)) =
        perceptronStep (perceptronWeight (S.take t)) S[t] := by
      rw [List.take_succ_eq_append_getElem ht, perceptronWeight_append_singleton]
    by_cases hc : decide (0 < ⟪perceptronWeight (S.take t), S[t].1⟫) = S[t].2
    · refine ⟨0, Finset.mem_insert_self _ _, ?_, by rw [inner_zero_left]⟩
      beta_reduce
      rw [hstep, perceptronStep, ite_eq_left hc, add_zero]
    · refine ⟨signedLabel S[t].2 • S[t].1, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hS _ (List.getElem_mem ht))), ?_, ?_⟩
      · beta_reduce
        rw [hstep, perceptronStep, ite_eq_right hc]
      rw [real_inner_smul_left, real_inner_comm]
      cases hy : S[t].2 <;> rw [hy] at hc <;> simp only [decide_eq_false_iff_not,
        decide_eq_true_eq, not_not, signedLabel_false, signedLabel_true] at hc ⊢ <;> linarith
  simpa using hM _ _ hwalk

end Cslib.MachineLearning.OnlineLearning.MistakeBound
