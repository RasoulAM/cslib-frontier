/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope

/-!
# Mellin integrals with asymptotic expansions at zero

For a density extended by zero outside `(0, a]`, the one-sided integral is Mathlib's
`mellin` at `z + 1`.

## Main definitions

* `HasSimpleExpansion` specifies principal parts and the values at removable singularities.

## Main results

* `exists_cpow_expansion` continues a one-sided integral and gives its exact
  domain of convergence. Subtracting successive terms moves the Mellin strip to the left.
* `exists_abs_cpow_expansion` allows independent expansions on the two sides.
  The residues add, but convergence requires both integrals to converge.
* `exists_abs_cpow_expansion_of_hasFPowerSeriesAt` specializes to an analytic density at zero.
  Reflection cancels the odd coefficients even when the interval is asymmetric.

## References

These are independent formulations for Lebesgue integrals on finite intervals.
* [FlajoletGourdonDumas1995], Theorem 3(i), p. 16. The Mellin parameter here is z + 1.
  We assume approximations to all orders in nonnegative integer powers, without logarithms,
  and determine the exact convergence region as well as the principal parts.
* [GelfandShilov1959], vol. 1, Chapter I, §3, item 2, pp. 68 to 71, on the two half-lines,
  and item 3, pp. 72 to 73, on even and odd combinations. We subtract powers from
  integrable densities with separate expansions on the two sides of zero.
  The statements concern scalar integrals and do not assert distributional identities.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology
noncomputable section
namespace Cslib.ForMathlib.MellinExpansion

/-- Analytic off the scaled negative integers, with prescribed principal parts
on punctured neighborhoods and analytic values at every removable candidate. -/
structure HasSimpleExpansion (F : ℂ → ℂ) (n : ℕ) (c : ℕ → ℂ) : Prop where
  /-- The scale of the complex variable is positive. -/
  pos : 0 < n
  /-- Away from the candidate points the function is analytic. -/
  away : ∀ z : ℂ, (∀ k : ℕ, (n : ℂ) * z ≠ -((k : ℂ) + 1)) → AnalyticAt ℂ F z
  /-- The principal part prescribes no value at the candidate itself. -/
  part : ∀ k : ℕ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (-((k : ℂ) + 1) / n) ∧
    F =ᶠ[𝓝[≠] (-((k : ℂ) + 1) / n)]
      fun z => G z + c k / (z - (-((k : ℂ) + 1) / n))
  /-- A vanishing residue gives analyticity including the point. -/
  regular : ∀ k : ℕ, c k = 0 → AnalyticAt ℂ F (-((k : ℂ) + 1) / n)

variable {a : ℝ} {f : ℝ → ℂ} {c : ℕ → ℂ} {z : ℂ} {N : ℕ}
  {F : ℂ → ℂ} {n : ℕ}

/-- The specified local expansions give a meromorphic function on the plane. -/
theorem HasSimpleExpansion.meromorphic (E : HasSimpleExpansion F n c) : Meromorphic F := by
  intro y
  by_cases hy : ∀ k : ℕ, (n : ℂ) * y ≠ -((k : ℂ) + 1)
  · exact (E.away y hy).meromorphicAt
  push Not at hy
  obtain ⟨k, hk⟩ := hy
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast E.pos.ne'
  have he : y = -((k : ℂ) + 1) / n := (eq_div_iff hn).mpr (by rw [mul_comm, hk])
  subst y
  obtain ⟨G, hg, hG⟩ := E.part k
  apply MeromorphicAt.congr _ hG.symm
  exact hg.meromorphicAt.add (analyticAt_const.meromorphicAt.fun_div
    (analyticAt_id.sub analyticAt_const).meromorphicAt)

/-- A candidate is a simple pole exactly when its residue is nonzero. -/
theorem HasSimpleExpansion.pole_iff (E : HasSimpleExpansion F n c) (k : ℕ) :
    meromorphicOrderAt F (-((k : ℂ) + 1) / n) = (-1 : WithTop ℤ) ↔ c k ≠ 0 := by
  let p := -((k : ℂ) + 1) / n
  constructor
  · intro h h0
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1)
      (h ▸ (E.regular k h0).meromorphicOrderAt_nonneg)
  intro hc
  obtain ⟨G, hg, hG⟩ := E.part k
  have hs : AnalyticAt ℂ (fun z => z - p) p := analyticAt_id.sub analyticAt_const
  let L := fun z => c k / (z - p)
  have hl : MeromorphicAt L p := analyticAt_const.meromorphicAt.fun_div hs.meromorphicAt
  have ho : meromorphicOrderAt L p = (-1 : WithTop ℤ) := by
    change meromorphicOrderAt ((fun _ : ℂ => c k) / (fun z => z - p)) p = _
    rw [meromorphicOrderAt_div analyticAt_const.meromorphicAt hs.meromorphicAt,
      analyticAt_const.meromorphicOrderAt_eq, analyticAt_const.analyticOrderAt_eq_zero.mpr hc,
      meromorphicOrderAt_id_sub_const]
    simp
  have hlt : meromorphicOrderAt L p < meromorphicOrderAt G p := by
    rw [ho]
    exact lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hg.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr hG]
  exact (meromorphicOrderAt_add_of_ne hg.meromorphicAt hl hlt.ne').trans
    ((min_eq_right hlt.le).trans ho)

/-- A candidate is regular exactly when the corresponding coefficient vanishes. -/
theorem HasSimpleExpansion.analyticAt_iff (E : HasSimpleExpansion F n c) (k : ℕ) :
    AnalyticAt ℂ F (-((k : ℂ) + 1) / n) ↔ c k = 0 := by
  refine ⟨?_, E.regular k⟩
  intro h
  by_contra hc
  have h0 := h.meromorphicOrderAt_nonneg
  rw [(E.pole_iff k).mpr hc] at h0
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1) h0

private def remn (f : ℝ → ℂ) (c : ℕ → ℂ) (N : ℕ) (t : ℝ) :=
  f t - ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k

private structure Data (a : ℝ) (f : ℝ → ℂ) (c : ℕ → ℂ) : Prop where
  ha : 0 < a
  hi : IntegrableOn f (Ioc 0 a)
  ho : ∀ N, remn f c N =O[𝓝[>] 0] (fun x : ℝ => x ^ N)

private def side (a : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  ∫ t in Ioc 0 a, (t : ℂ) ^ z * f t

private theorem side_strip (ha : 0 < a) (hi : IntegrableOn f (Ioc 0 a))
    (ho : f =O[𝓝[>] 0] (fun x : ℝ => x ^ N)) (hz : -1 < (z + N).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * f t) (Ioc 0 a) ∧ AnalyticAt ℂ (side a f) z := by
  let g := (Ioc 0 a).indicator f
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hi).locallyIntegrable.locallyIntegrableOn _
  have top (A : ℝ) : g =O[atTop] (fun t => t ^ (-A)) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop a] with t ht
    simp [g, ht.not_ge]
  have bot : g =O[𝓝[>] 0] (fun t => t ^ (-(-(N : ℝ)))) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp ho
    apply IsBigO.of_bound C
    filter_upwards [hC, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
      with t ht (ht0 : 0 < t) (hta : t < a)
    simpa only [g, indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht0, hta.le⟩),
      neg_neg, Real.rpow_natCast] using ht
  have hb : -(N : ℝ) < (z+1).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re] at hz ⊢
    linarith
  have eq (y : ℂ) : (fun t : ℝ => (t : ℂ) ^ (y + 1 - 1) • g t) =
      (Ioc 0 a).indicator (fun t : ℝ => (t : ℂ) ^ y * f t) := by
    funext t
    by_cases ht : t ∈ Ioc 0 a <;> simp [g, ht]
  have sub : Ioc 0 a ⊆ Ioi 0 := fun _ ht => ht.1
  constructor
  · have h := mellinConvergent_of_isBigO_rpow hloc (top _) (lt_add_one _) bot hb
    unfold MellinConvergent at h
    rw [eq, integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      inter_eq_left.mpr sub] at h
    exact h
  have hm : AnalyticAt ℂ (mellin g) (z + 1) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds hb)]
      with y hy
    exact mellin_differentiableAt_of_isBigO_rpow hloc (top _) (lt_add_one _) bot hy
  have he : side a f = fun y => mellin g (y + 1) := by
    funext y
    unfold mellin side
    rw [eq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr sub]
  rw [he]
  exact hm.comp (f := fun y => y + 1) (analyticAt_id.add analyticAt_const)

private theorem Data.strip (H : Data a f c) (hz : -1 < (z + N).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * remn f c N t) (Ioc 0 a) ∧
      AnalyticAt ℂ (side a (remn f c N)) z := by
  refine side_strip H.ha ?_ (H.ho N) hz
  have hc : Continuous (fun t : ℝ => ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k) := by fun_prop
  exact H.hi.sub (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private def point (k : ℕ) : ℂ := -((k : ℂ) + 1)

private def num (a : ℝ) (c : ℕ → ℂ) (k : ℕ) (z : ℂ) :=
  c k * (a : ℂ) ^ (z - point k)

private def term (a : ℝ) (c : ℕ → ℂ) (k : ℕ) (z : ℂ) :=
  dslope (num a c k) (point k) z + c k / (z - point k)

private def stage (a : ℝ) (f : ℝ → ℂ) (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :=
  (∑ k ∈ Finset.range N, term a c k z) + side a (remn f c N) z

private theorem term_eq (hz : z ≠ point N) :
    term a c N z = num a c N z / (z - point N) := by
  have hn : num a c N (point N) = c N := by simp [num]
  unfold term
  rw [dslope_of_ne _ hz, slope_def_field, hn, ← add_div, sub_add_cancel]

private theorem Data.step (H : Data a f c) (hz : -1 < (z + N).re) :
    stage a f c (N+1) z = stage a f c N z := by
  have hz' : -1 < (z + ↑(N+1 : ℕ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
      Complex.one_re] at hz ⊢
    linarith
  have hne : z + N + 1 ≠ 0 := by
    intro hn
    have := congrArg Complex.re hn
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have he : z - point N = z + N + 1 := by unfold point; ring
  have hp : z ≠ point N := sub_ne_zero.mp (he.symm ▸ hne)
  have hi : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z + N)) (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le H.ha.le).1
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le H.ha.le).2
        ((intervalIntegral.integrableOn_Ioo_cpow_iff H.ha).2 hz))
  have hv := integral_cpow (a := 0) (b := a) (Or.inl hz)
  rw [intervalIntegral.integral_of_le H.ha.le, Complex.ofReal_zero, Complex.zero_cpow hne,
    sub_zero] at hv
  unfold stage side
  rw [Finset.sum_range_succ, add_assoc, term_eq hp, num, he, mul_div_assoc, ← hv,
    ← integral_const_mul, ← integral_add (hi.integrable.const_mul _) (H.strip hz').1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp only [remn, Finset.sum_range_succ, Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr hx.1.ne'), Complex.cpow_natCast]
  ring

private theorem exists_stage (z : ℂ) : ∃ N : ℕ, -1 < (z + N).re := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-z.re)
  exact ⟨N, by simp; linarith⟩

private def extend (a : ℝ) (f : ℝ → ℂ) (c : ℕ → ℂ) (y : ℂ) :=
  stage a f c (Classical.choose (exists_stage y)) y

private theorem Data.stable (H : Data a f c) (hz : -1 < (z + N).re) {M : ℕ} (hm : N ≤ M) :
    stage a f c M z = stage a f c N z := by
  induction M, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [H.step, ih]
    simp only [Complex.add_re, Complex.natCast_re] at hz ⊢
    linarith [show (N : ℝ) ≤ k by exact_mod_cast hk]

private theorem Data.agree (H : Data a f c) (hz : -1 < (z + N).re) :
    extend a f c z = stage a f c N z := by
  unfold extend
  rcases le_total N (Classical.choose (exists_stage z)) with h | h
  · exact H.stable hz h
  exact (H.stable (Classical.choose_spec (exists_stage z)) h).symm

private theorem Data.near (H : Data a f c) (hz : -1 < (z + N).re) :
    extend a f c =ᶠ[𝓝 z] stage a f c N := by
  have hc : Continuous (fun z : ℂ => (z + N).re) := by fun_prop
  exact ((isOpen_lt (continuous_const (y := (-1 : ℝ))) hc).eventually_mem hz).mono
    fun _ hy => H.agree hy

private theorem num_ok (ha : 0 < a) (c : ℕ → ℂ) (k : ℕ) (y : ℂ) :
    AnalyticAt ℂ (num a c k) y := by
  have d : Differentiable ℂ (fun z : ℂ => z - point k) := by fun_prop
  exact analyticAt_const.mul ((d.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).analyticAt y)

private theorem reg (ha : 0 < a) (c : ℕ → ℂ) {k : ℕ} (hz : z ≠ point k) :
    AnalyticAt ℂ (term a c k) z :=
  ((num_ok ha c k z).dslope _).add (analyticAt_const.fun_div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr hz))

private theorem Data.at_point (H : Data a f c) (k : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (point k) ∧ extend a f c =ᶠ[𝓝 (point k)]
      fun z => G z + c k / (z - point k) := by
  have hz : -1 < (point k + ↑(k+1 : ℕ)).re := by simp [point]
  have hl := (Finset.range k).analyticAt_fun_sum (f := term a c) (c := point k) (by
    intro j hj
    apply reg H.ha
    simp [point, (Finset.mem_range.mp hj).ne'])
  refine ⟨_, (hl.add ((num_ok H.ha c k (point k)).dslope (point k))).add
    (H.strip hz).2, (H.near hz).trans ?_⟩
  filter_upwards with y
  unfold stage
  rw [Finset.sum_range_succ]
  simp only [Pi.add_apply, term]
  ring

private theorem Data.expansion (H : Data a f c) : HasSimpleExpansion (extend a f c) 1 c := by
  refine ⟨Nat.one_pos, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, hk⟩ := exists_stage y
    have h : ∀ j, y ≠ point j := by simpa [point] using hy
    exact (((Finset.range k).analyticAt_fun_sum (f := term a c)
      (fun j _ => reg H.ha c (h j))).add (H.strip hk).2).congr (H.near hk).symm
  · intro k
    obtain ⟨G, hG, hg⟩ := H.at_point k
    simp only [Nat.cast_one, div_one]
    exact ⟨G, hG, hg.filter_mono nhdsWithin_le_nhds⟩
  intro k hk
  obtain ⟨G, hG, hg⟩ := H.at_point k
  have he : extend a f c =ᶠ[𝓝 (point k)] G := by simpa [hk] using hg
  simpa only [Nat.cast_one, div_one, point] using hG.congr he.symm

/-- Substitution of n z in a continuation divides every residue by n. -/
theorem HasSimpleExpansion.scale (E : HasSimpleExpansion F 1 c) (hn : 0 < n) :
    HasSimpleExpansion (fun z => F (n * z)) n (fun k => c k / n) := by
  have hn' : (n : ℂ) ≠ 0 := by positivity
  have hd (z : ℂ) : AnalyticAt ℂ (fun t : ℂ => (n : ℂ) * t) z :=
    analyticAt_const.mul analyticAt_id
  have he (k : ℕ) : (n : ℂ) * (point k / n) = point k := mul_div_cancel₀ _ hn'
  refine ⟨hn, fun z hz => (E.away _ (by simpa using hz)).comp (hd z), ?_, ?_⟩
  · intro k
    obtain ⟨G, hG, hF⟩ := E.part k
    simp only [Nat.cast_one, div_one] at hG hF
    have hm := ((hasDerivAt_id' (point k / n)).const_mul (n : ℂ)).tendsto_nhdsNE
      (by simpa using hn')
    simp only [he] at hm
    have hG' : AnalyticAt ℂ G ((n : ℂ) * (point k / n)) := by rw [he]; exact hG
    refine ⟨_, hG'.comp (hd _), ?_⟩
    filter_upwards [hm.eventually hF] with y hy
    change F ((n : ℂ) * y) = G ((n : ℂ) * y) + (c k / n) / (y - point k / n)
    change F ((n : ℂ) * y) = G ((n : ℂ) * y) + c k / ((n : ℂ) * y - point k) at hy
    rw [hy, div_div, mul_sub, he]
  · intro k hk
    have h : AnalyticAt ℂ F ((n : ℂ) * (point k / n)) := by
      rw [he]
      simpa [point] using E.regular k ((div_eq_zero_iff.mp hk).resolve_right hn')
    exact h.comp (hd _)

variable {b : ℝ} {d : ℕ → ℂ}

private theorem zero_sum {k : ℕ} (h : ∀ j < k, c j = 0) (t : ℝ) :
    (∑ j ∈ Finset.range k, c j * (t : ℂ) ^ j) = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [h j (Finset.mem_range.mp hj), zero_mul]

private theorem Data.inside (H : Data a f c) (hz : ∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * f t) (Ioc 0 a) ∧
      extend a f c z = side a f z := by
  classical
  let N := Nat.find (exists_stage z)
  have hN : -1 < (z + N).re := Nat.find_spec (exists_stage z)
  have hzero : ∀ j < N, c j = 0 := by
    intro j hj
    by_contra hc
    apply Nat.find_min (exists_stage z) hj
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [hz j hc]
  have hr : remn f c N = f := by
    funext t
    rw [remn, zero_sum hzero, sub_zero]
  have hs : (∑ j ∈ Finset.range N, term a c j z) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := hzero j (Finset.mem_range.mp hj)
    rcases eq_or_ne z (point j) with rfl | he
    · have he : num a c j = fun _ => 0 := by funext y; simp [num, h]
      simp [term, he, h]
    · simp [term_eq he, num, h]
  rw [H.agree hN, stage, hs, zero_add, hr]
  exact ⟨by simpa only [hr] using (H.strip hN).1, rfl⟩

-- Raise the exponent just to the critical line for degree k.
private theorem raise_to_line {k : ℕ}
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * f t) (Ioc 0 a))
    (hz : z.re ≤ -((k : ℝ) + 1)) :
    ∃ w : ℂ, (w + k).re = -1 ∧
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * f t) (Ioc 0 a) := by
  rcases hz.eq_or_lt with he | hl
  · exact ⟨z, by simp only [Complex.add_re, Complex.natCast_re]; linarith, hi⟩
  let δ : ℂ := ↑(-((k : ℝ) + 1) - z.re)
  have hd : 0 < δ.re := by simpa [δ] using sub_pos.mpr hl
  refine ⟨z + δ, ?_, ?_⟩
  · simp only [δ, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
    ring
  apply (hi.mul_continuousOn_of_subset (Complex.continuous_ofReal_cpow_const hd).continuousOn
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
  intro t ht
  simp only [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]
  ring

private theorem Data.necessary (H : Data a f c)
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * f t) (Ioc 0 a)) :
    ∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_contra! hz
    have hzero : ∀ j < k, c j = 0 := by
      intro j hj
      by_contra hj'
      have hjk : (j : ℝ) < k := by exact_mod_cast hj
      linarith [ih j hj hj']
    obtain ⟨w, hw, hiw⟩ := raise_to_line hi hz
    have hw' : -1 < (w + ↑(k+1 : ℕ)).re := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.add_re, Complex.one_re, hw]
      norm_num
    have hp : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w + k)) (Ioc 0 a) := by
      have hu : IntegrableOn (fun t : ℝ => (c k)⁻¹ *
          ((t : ℂ) ^ w * f t - (t : ℂ) ^ w * remn f c (k+1) t)) (Ioc 0 a) :=
        (hiw.sub (H.strip hw').1).integrable.const_mul (c k)⁻¹
      apply hu.congr_fun _ measurableSet_Ioc
      intro t ht
      simp only [remn, Finset.sum_range_succ, zero_sum hzero, zero_add,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), Complex.cpow_natCast]
      field_simp
      ring
    exact (lt_irrefl (-1 : ℝ)) (hw ▸
      (intervalIntegral.integrableOn_Ioo_cpow_iff H.ha).mp (hp.mono_set Ioo_subset_Ioc_self))

/-- Continue the one-sided integral throughout its convergence region and beyond,
including removable candidates there. The Mellin parameter is z + 1. -/
theorem exists_cpow_expansion (ha : 0 < a) (hi : IntegrableOn f (Ioc 0 a))
    (hc : ∀ N : ℕ, (fun t : ℝ => f t - ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N)) :
    ∃ F : ℂ → ℂ, HasSimpleExpansion F 1 c ∧
      (∀ z : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * f t) (Ioc 0 a) ↔
        ∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re) ∧
      ∀ z : ℂ, (∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re) →
        F z = ∫ t in Ioc 0 a, (t : ℂ) ^ z * f t := by
  have H : Data a f c := ⟨ha, hi, hc⟩
  refine ⟨_, H.expansion, fun _ => ⟨H.necessary, fun h => (H.inside h).1⟩, ?_⟩
  intro z hz
  exact (H.inside hz).2

private theorem reflect_iff {u : ℝ → ℂ} (hb : 0 < b) :
    IntegrableOn u (Ioc (-b) 0) ↔ IntegrableOn (fun t => u (-t)) (Ioc 0 b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hb.le),
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  constructor <;> intro h <;> simpa using (h.comp_sub_left 0).symm

-- The two constructed representatives have full-neighborhood formulas, so the
-- sum has the correct value even when two nonzero residues cancel.
private theorem Data.pair (H : Data a f c) {g : ℝ → ℂ} (J : Data b g d) :
    HasSimpleExpansion (extend a f c + extend b g d) 1 (c + d) := by
  have hpart (k : ℕ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (point k) ∧
      (extend a f c + extend b g d) =ᶠ[𝓝 (point k)]
        fun z => G z + (c + d) k / (z - point k) := by
    obtain ⟨G,hG,hg⟩ := H.at_point k
    obtain ⟨L,hL,hl⟩ := J.at_point k
    refine ⟨_, hG.add hL, ?_⟩
    filter_upwards [hg,hl] with z hz hy
    simp only [Pi.add_apply,hz,hy]
    ring
  refine ⟨Nat.one_pos, fun y hy => (H.expansion.away y hy).add
    (J.expansion.away y hy), ?_, ?_⟩
  · intro k
    obtain ⟨G,hG,hg⟩ := hpart k
    simp only [Nat.cast_one, div_one]
    exact ⟨G,hG,hg.filter_mono nhdsWithin_le_nhds⟩
  intro k hk
  obtain ⟨G,hG,hg⟩ := hpart k
  have he : extend a f c + extend b g d =ᶠ[𝓝 (point k)] G := by
    simpa only [hk, zero_div, add_zero] using hg
  simpa [point] using hG.congr he.symm

/-- Independent right and reflected left jets add for residues. Lebesgue
convergence requires both regions even when a residue cancels. -/
theorem exists_abs_cpow_expansion (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn f (Ioo (-a) b))
    (hc : ∀ N : ℕ, (fun t : ℝ => f t - ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N))
    (hd : ∀ N : ℕ, (fun t : ℝ => f (-t) - ∑ k ∈ Finset.range N, d k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N)) :
    ∃ F : ℂ → ℂ, HasSimpleExpansion F 1 (c + d) ∧
      (∀ z : ℂ, IntegrableOn (fun t : ℝ => (↑|t| : ℂ) ^ z * f t) (Ioo (-a) b) ↔
        (∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re) ∧
        (∀ k : ℕ, d k ≠ 0 → -((k : ℝ) + 1) < z.re)) ∧
      ∀ z : ℂ, (∀ k : ℕ, c k ≠ 0 → -((k : ℝ) + 1) < z.re) ∧
        (∀ k : ℕ, d k ≠ 0 → -((k : ℝ) + 1) < z.re) →
        F z = ∫ t in Ioo (-a) b, (↑|t| : ℂ) ^ z * f t := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have hneg := neg_nonpos.mpr ha.le
  have hab := hneg.trans hb.le
  rw [← Ioc_union_Ioc_eq_Ioc hneg hb.le, integrableOn_union, reflect_iff ha] at hi
  let g := fun t => f (-t)
  have H : Data b f c := ⟨hb, hi.2, hc⟩
  have J : Data a g d := ⟨ha, hi.1, hd⟩
  let u := fun (z : ℂ) (t : ℝ) => (↑|t| : ℂ) ^ z * f t
  have ep (z : ℂ) : EqOn (fun t : ℝ => (t : ℂ) ^ z * f t) (u z) (Ioc 0 b) :=
    fun t ht => by simp [u, abs_of_pos ht.1]
  have en (z : ℂ) : EqOn (fun t : ℝ => (t : ℂ) ^ z * g t) (fun t => u z (-t)) (Ioc 0 a) :=
    fun t ht => by simp [u, g, abs_of_pos ht.1]
  refine ⟨_, H.pair J, ?_, ?_⟩
  · intro z
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    change IntegrableOn (u z) _ ↔ _
    rw [← Ioc_union_Ioc_eq_Ioc hneg hb.le, integrableOn_union, reflect_iff ha,
      ← integrableOn_congr_fun (ep z) measurableSet_Ioc,
      ← integrableOn_congr_fun (en z) measurableSet_Ioc]
    exact ⟨fun h => ⟨H.necessary h.2, J.necessary h.1⟩,
      fun h => ⟨(J.inside h.2).1, (H.inside h.1).1⟩⟩
  intro z hz
  obtain ⟨hip, hep⟩ := H.inside hz.1
  obtain ⟨hin, hen⟩ := J.inside hz.2
  have ip := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    (hip.congr_fun (ep z) measurableSet_Ioc)
  have ineg := (intervalIntegrable_iff_integrableOn_Ioc_of_le hneg).mpr
    ((reflect_iff ha).mpr (hin.congr_fun (en z) measurableSet_Ioc))
  rw [restrict_Ioo_eq_restrict_Ioc]
  change extend b f c z + extend a g d z = ∫ t in Ioc (-a) b, u z t
  rw [hep, hen, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals ineg ip, add_comm,
    show (∫ t in -a..0, u z t) = ∫ t in (0:ℝ)..a, u z (-t) by
      simp [intervalIntegral.integral_comp_neg],
    intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hb.le]
  exact congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioc (en z))
    (setIntegral_congr_fun measurableSet_Ioc (ep z))


/-- Integrability on the interval and an asymptotic series at its interior point
suffice. The two sides cancel exactly the odd terms. -/
private theorem common_expansion (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn f (Ioo (-a) b))
    (ho : ∀ N : ℕ, (fun t : ℝ => f t - ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k)
      =O[𝓝[≠] 0] (fun t : ℝ => t ^ N)) :
    ∃ F : ℂ → ℂ, HasSimpleExpansion F 1 (fun k => (1 + (-1 : ℂ) ^ k) * c k) ∧
      ∀ z : ℂ, -1 < z.re → F z = ∫ t in Ioo (-a) b, (↑|t| : ℂ) ^ z * f t := by
  have hc : ∀ N : ℕ, (fun t : ℝ => f t - ∑ k ∈ Finset.range N, c k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N) :=
    fun N => (ho N).mono (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
  let g := fun x => f (-x)
  let d := fun k : ℕ => (-1 : ℂ) ^ k * c k
  have hd : ∀ N : ℕ, (fun t : ℝ => g t - ∑ k ∈ Finset.range N, d k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ => t ^ N) := by
    intro N
    obtain ⟨C,hC⟩ := isBigO_iff.mp (ho N)
    have hm : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_ne_zero.mpr (ne_of_gt hx)
    apply IsBigO.of_bound C
    filter_upwards [hm.eventually hC] with t ht
    have e : remn g d N t = remn f c N (-t) := by
      unfold remn g d
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_neg, neg_eq_neg_one_mul (t : ℂ), mul_pow]
      ring
    change ‖remn g d N t‖ ≤ C * ‖t ^ N‖
    rw [e]
    simpa [remn, norm_pow] using ht
  obtain ⟨F, hF, _, he⟩ := exists_abs_cpow_expansion ha hb hi hc hd
  have hcd : c + d = fun k => (1 + (-1 : ℂ) ^ k) * c k := by
    ext k
    simp [d, add_mul]
  rw [hcd] at hF
  refine ⟨F, hF, fun z hz => ?_⟩
  exact he z ⟨fun k _ => by linarith [Nat.cast_nonneg (α := ℝ) k],
    fun k _ => by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

/-- An analytic germ with integrable tails supplies the asymptotic coefficients. -/
theorem exists_abs_cpow_expansion_of_hasFPowerSeriesAt {a b : ℝ} {h : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : IntegrableOn h (Ioo (-a) b)) (hp : HasFPowerSeriesAt h p 0) :
    ∃ F : ℂ → ℂ, HasSimpleExpansion F 1
      (fun k => (1 + (-1 : ℂ) ^ k) * (p.coeff k : ℂ)) ∧
      ∀ z : ℂ, -1 < z.re → F z = ∫ t in Ioo (-a) b, (↑|t| : ℂ) ^ z * (h t : ℂ) := by
  refine common_expansion (f := fun t => (h t : ℂ))
    (c := fun k => (p.coeff k : ℂ)) ha hb hi.ofReal ?_
  intro N
  obtain ⟨C,hC⟩ := isBigO_iff.mp (hp.isBigO_sub_partialSum_pow N)
  apply IsBigO.of_bound C
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC] with t ht
  have e : (∑ k ∈ Finset.range N, (p.coeff k : ℂ) * (t : ℂ) ^ k) =
      (p.partialSum N t : ℂ) := by
    simp [FormalMultilinearSeries.partialSum,
      mul_comm]
  rw [e, ← Complex.ofReal_sub, Complex.norm_real]
  simpa [norm_pow] using ht

end Cslib.ForMathlib.MellinExpansion
