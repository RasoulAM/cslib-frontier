/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Dynamics/BirkhoffSum/`)

public import CslibFrontier.Init
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The mean ergodic theorem in `L¹`

For a measure-preserving map `T` of a finite measure space and an integrable `f`, the Birkhoff
averages `(1/N) ∑_{n<N} f ∘ Tⁿ` converge in `L¹` to a `T`-invariant integrable function
[Einsiedler and Ward, Corollary 2.22, p. 35][EinsiedlerWard2011]. The source states this for
probability spaces.

The proof follows the source: for simple (hence bounded) `f` the averages converge in `L²` by
von Neumann's mean ergodic theorem (Theorem 2.21, Mathlib's
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`), hence in `L¹`; simple
functions are dense in `L¹` and averaging does not increase the `L¹` norm, so the averages of any
integrable `f` form a Cauchy sequence in `L¹`. The limit is invariant because
`‖Aₙ f ∘ T - Aₙ f‖₁ ≤ 2 ‖f‖₁ / n`.

## Main results

* `Cslib.ForMathlib.MeasureTheory.MeasurePreserving.eLpNorm_birkhoffAverage_le`: averaging does
  not increase `L^p` norms, `1 ≤ p`.
* `Cslib.ForMathlib.MeasureTheory.MeasurePreserving.exists_tendsto_birkhoffAverage_L1`: the mean
  ergodic theorem in `L¹`.

## References

* [M. Einsiedler, T. Ward, *Ergodic Theory with a view towards Number Theory*][EinsiedlerWard2011],
  GTM 259, §2.5, pp. 32–36.
-/

public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace Cslib.ForMathlib.MeasureTheory.MeasurePreserving

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

/-- The Birkhoff average as a scaled sum of compositions. -/
private theorem birkhoffAverage_eq_smul_sum {R E : Type*} [DivisionSemiring R] [AddCommMonoid E]
    [Module R E] (g : X → E) (n : ℕ) :
    birkhoffAverage R T g n = (n : R)⁻¹ • ∑ k ∈ range n, g ∘ T^[k] := by
  funext x
  simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]

/-- **Averaging does not increase `L^p` norms** along a measure-preserving map, `1 ≤ p`. -/
theorem eLpNorm_birkhoffAverage_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hT : MeasurePreserving T μ μ) (g : X → E) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (n : ℕ) : eLpNorm (birkhoffAverage 𝕜 T g n) p μ ≤ eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hg]
  rw [birkhoffAverage_eq_smul_sum, eLpNorm_const_smul]
  calc ‖(n : 𝕜)⁻¹‖ₑ * eLpNorm (∑ k ∈ range n, g ∘ T^[k]) p μ
      ≤ ‖(n : 𝕜)⁻¹‖ₑ * ∑ k ∈ range n, eLpNorm (g ∘ T^[k]) p μ := by
        gcongr
        exact eLpNorm_sum_le hp
    _ = ‖(n : 𝕜)⁻¹‖ₑ * (n * eLpNorm g p μ) := by
        rw [Finset.sum_congr rfl fun k _ => eLpNorm_comp_measurePreserving hg (hT.iterate k)]
        simp
    _ ≤ eLpNorm g p μ := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast hn
          have hnorm : ‖(n : 𝕜)‖ₑ = n := by
            simp [eNorm_eq_nnNorm]
          rw [← mul_assoc, eNorm_inv hn', hnorm,
            ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), one_mul]

/-- Birkhoff sums of an `L^p` function along a measure-preserving map are in `L^p`. -/
theorem memLp_birkhoffSum {E : Type*} [NormedAddCommGroup E] (hT : MeasurePreserving T μ μ)
    {g : X → E} {p : ℝ≥0∞} (hg : MemLp g p μ) (n : ℕ) : MemLp (birkhoffSum T g n) p μ := by
  have h : birkhoffSum T g n = ∑ k ∈ range n, g ∘ T^[k] := by
    funext x
    simp [birkhoffSum, Finset.sum_apply]
  rw [h]
  exact memLp_finsetSum' _ fun k _ => hg.comp_measurePreserving (hT.iterate k)

/-- Birkhoff averages of an `L^p` function along a measure-preserving map are in `L^p`. -/
theorem memLp_birkhoffAverage {R E : Type*} [NormedAddCommGroup E] [NormedDivisionRing R]
    [Module R E] [IsBoundedSMul R E] (hT : MeasurePreserving T μ μ) {g : X → E} {p : ℝ≥0∞}
    (hg : MemLp g p μ) (n : ℕ) : MemLp (birkhoffAverage R T g n) p μ :=
  (memLp_birkhoffSum hT hg n).const_smul (n : R)⁻¹

/-- On `L^p`, the Birkhoff averages of the Koopman operator are the classes of the Birkhoff
averages of functions. -/
private theorem birkhoffAverage_compMeasurePreserving_toLp (hT : MeasurePreserving T μ μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : X → ℝ} (hg : MemLp g p μ) (n : ℕ) :
    birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ) id n
      (hg.toLp g) = (memLp_birkhoffAverage (R := ℝ) hT hg n).toLp _ := by
  have hsum : birkhoffSum (Lp.compMeasurePreservingₗᵢ ℝ T hT : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ) id n
      (hg.toLp g) = (memLp_birkhoffSum hT hg n).toLp _ := by
    induction n with
    | zero => simp [birkhoffSum_zero_apply]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, id]
      have : (⇑(Lp.compMeasurePreservingₗᵢ ℝ T hT : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ))^[n] (hg.toLp g) =
          (hg.comp_measurePreserving (hT.iterate n)).toLp (g ∘ T^[n]) :=
        congrFun (Lp.compMeasurePreserving_iterate hT n) _
      rw [this, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_eq (birkhoffSum_succ T g n).symm)
  rw [birkhoffAverage, hsum, ← MemLp.toLp_const_smul]
  rfl

/-- For `g ∈ L²`, the Birkhoff averages form a Cauchy sequence in `L²` (von Neumann's mean
ergodic theorem, [EinsiedlerWard2011] Theorem 2.21). -/
private theorem cauchySeq_toLp_birkhoffAverage_two (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : MemLp g 2 μ) :
    CauchySeq fun n => (memLp_birkhoffAverage (R := ℝ) hT hg n).toLp (birkhoffAverage ℝ T g n) := by
  let U := (Lp.compMeasurePreservingₗᵢ ℝ T hT : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ).toContinuousLinearMap
  have h := U.tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) (hg.toLp g)
  refine (h.congr fun n => ?_).cauchySeq
  exact birkhoffAverage_compMeasurePreserving_toLp hT hg n

/-- **The mean ergodic theorem in `L¹`** ([EinsiedlerWard2011], Corollary 2.22, p. 35): the
Birkhoff averages of an integrable function converge in `L¹` to a `T`-invariant integrable
function. The source states this for probability spaces; a finite measure suffices. -/
theorem exists_tendsto_birkhoffAverage_L1 [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ f' : X → ℝ, Integrable f' μ ∧ f' ∘ T =ᵐ[μ] f' ∧
      Tendsto (fun n => eLpNorm (birkhoffAverage ℝ T f n - f') 1 μ) atTop (𝓝 0) := by
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.2 hf
  -- the averages of `f` are Cauchy in `L¹`
  have hcauchy : CauchySeq fun n => (memLp_birkhoffAverage (R := ℝ) hT hf1 n).toLp
      (birkhoffAverage ℝ T f n) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨s, hs, -⟩ := hf1.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ENNReal.div_pos hε.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).ne'
    have hs2 : MemLp s 2 μ := SimpleFunc.memLp_of_isFiniteMeasure s 2 μ
    have hs1 : MemLp s 1 μ := SimpleFunc.memLp_of_isFiniteMeasure s 1 μ
    -- `‖·‖₁ ≤ ‖·‖₂ · C` on a finite measure space
    set C := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
    have hC0 : C + 1 ≠ 0 := by simp
    have hCtop : C + 1 ≠ ∞ := ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _), ENNReal.one_ne_top⟩
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 (cauchySeq_toLp_birkhoffAverage_two hT hs2)
      (ε / 3 / (C + 1)) (ENNReal.div_pos (ENNReal.div_pos hε.ne' (by norm_num)).ne' hCtop)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hfs : ∀ k, eLpNorm (birkhoffAverage ℝ T f k - birkhoffAverage ℝ T s k) 1 μ < ε / 3 :=
      fun k => by
        rw [show birkhoffAverage ℝ T f k - birkhoffAverage ℝ T s k =
            birkhoffAverage ℝ T (f - ⇑s) k from
              funext fun x => (birkhoffAverage_sub_apply k x).symm]
        exact (eLpNorm_birkhoffAverage_le (𝕜 := ℝ) hT _ le_rfl k).trans_lt
          hs
    have hmid : eLpNorm (birkhoffAverage ℝ T s m - birkhoffAverage ℝ T s n) 1 μ < ε / 3 := by
      have h2 := hN m hm n hn
      rw [Lp.edist_toLp_toLp] at h2
      calc eLpNorm (birkhoffAverage ℝ T s m - birkhoffAverage ℝ T s n) 1 μ
          ≤ eLpNorm (birkhoffAverage ℝ T s m - birkhoffAverage ℝ T s n) 2 μ * C :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
              ((memLp_birkhoffAverage (R := ℝ) hT hs2 m).aestronglyMeasurable.sub
                (memLp_birkhoffAverage (R := ℝ) hT hs2 n).aestronglyMeasurable)
        _ ≤ eLpNorm (birkhoffAverage ℝ T s m - birkhoffAverage ℝ T s n) 2 μ * (C + 1) := by
            gcongr
            exact le_self_add
        _ < ε / 3 / (C + 1) * (C + 1) := ENNReal.mul_lt_mul_left hC0 hCtop h2
        _ = ε / 3 := ENNReal.div_mul_cancel hC0 hCtop
    calc edist ((memLp_birkhoffAverage (R := ℝ) hT hf1 m).toLp _)
          ((memLp_birkhoffAverage (R := ℝ) hT hf1 n).toLp _)
        ≤ edist ((memLp_birkhoffAverage (R := ℝ) hT hf1 m).toLp _)
              ((memLp_birkhoffAverage (R := ℝ) hT hs1 m).toLp (birkhoffAverage ℝ T s m)) +
            edist ((memLp_birkhoffAverage (R := ℝ) hT hs1 m).toLp (birkhoffAverage ℝ T s m))
              ((memLp_birkhoffAverage (R := ℝ) hT hs1 n).toLp (birkhoffAverage ℝ T s n)) +
            edist ((memLp_birkhoffAverage (R := ℝ) hT hs1 n).toLp (birkhoffAverage ℝ T s n))
              ((memLp_birkhoffAverage (R := ℝ) hT hf1 n).toLp _) := edist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        simp only [Lp.edist_toLp_toLp]
        refine ENNReal.add_lt_add (ENNReal.add_lt_add (hfs m) hmid) ?_
        rw [← eLpNorm_neg, neg_sub]
        exact hfs n
      _ = ε := ENNReal.add_thirds ε
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto (fun n => eLpNorm (birkhoffAverage ℝ T f n - ⇑F) 1 μ) atTop (𝓝 0) := by
    rw [← Lp.toLp_coeFn F (Lp.memLp F)] at hF
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).1 hF
  refine ⟨⇑F, memLp_one_iff_integrable.1 (Lp.memLp F), ?_, hlim⟩
  -- invariance: `‖F ∘ T - F‖₁ ≤ ‖Aₙ f - F‖₁ + ‖Aₙ f ∘ T - Aₙ f‖₁ + ‖Aₙ f - F‖₁ → 0`
  have hFm : AEStronglyMeasurable (⇑F) μ := Lp.aestronglyMeasurable F
  have hAm (n : ℕ) : AEStronglyMeasurable (birkhoffAverage ℝ T f n) μ :=
    (memLp_birkhoffAverage (R := ℝ) hT hf1 n).aestronglyMeasurable
  have hshift (n : ℕ) : eLpNorm (birkhoffAverage ℝ T f n ∘ T - birkhoffAverage ℝ T f n) 1 μ ≤
      (n : ℝ≥0∞)⁻¹ * (2 * eLpNorm f 1 μ) := by
    rw [birkhoffAverage_comp_sub_birkhoffAverage, eLpNorm_const_smul]
    gcongr
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [eNorm_inv (by exact_mod_cast hn), Real.eNorm_natCast]
    · refine (eLpNorm_sub_le le_rfl).trans_eq ?_
      rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (hT.iterate n), two_mul]
  have hshift0 : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * (2 * eLpNorm f 1 μ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf1.eLpNorm_ne_top))
  have hbound (n : ℕ) : eLpNorm (⇑F ∘ T - ⇑F) 1 μ ≤
      eLpNorm (birkhoffAverage ℝ T f n - ⇑F) 1 μ + (n : ℝ≥0∞)⁻¹ * (2 * eLpNorm f 1 μ) +
        eLpNorm (birkhoffAverage ℝ T f n - ⇑F) 1 μ := by
    have hsplit : ⇑F ∘ T - ⇑F = (⇑F - birkhoffAverage ℝ T f n) ∘ T +
        (birkhoffAverage ℝ T f n ∘ T - birkhoffAverage ℝ T f n) +
          (birkhoffAverage ℝ T f n - ⇑F) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
      ring
    have hcomp : eLpNorm ((⇑F - birkhoffAverage ℝ T f n) ∘ T) 1 μ =
        eLpNorm (birkhoffAverage ℝ T f n - ⇑F) 1 μ := by
      rw [eLpNorm_comp_measurePreserving (hFm.sub (hAm n)) hT, ← eLpNorm_neg, neg_sub]
    rw [hsplit]
    refine (eLpNorm_add_le le_rfl).trans ?_
    gcongr
    refine (eLpNorm_add_le le_rfl).trans ?_
    rw [hcomp]
    gcongr
    exact hshift n
  have hzero : eLpNorm (⇑F ∘ T - ⇑F) 1 μ = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) ?_ hbound) bot_le
    simpa using (hlim.add hshift0).add hlim
  have hae := (eLpNorm_eq_zero_iff one_ne_zero).1 hzero
  filter_upwards [hae] with x hx
  simpa [sub_eq_zero] using hx

end Cslib.ForMathlib.MeasureTheory.MeasurePreserving
