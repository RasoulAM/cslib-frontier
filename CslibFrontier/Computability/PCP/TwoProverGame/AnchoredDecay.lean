/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredSingleRound
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.FiniteMarkov
import CslibFrontier.Probability.PMF.Union

/-!
# Single-coordinate decay for anchored parallel repetition

This module bridges the single-round strategy extraction of `AnchoredSingleRound` to the
fixed-dimension exponential parallel-repetition bound:

1. **Fourth Markov filter (`anchorWinLossFailureBound`, `exists_good_singleRound_coordinate`):**
   Intersects the prepared-state good coordinates of `AnchoredPreparedState` with a Markov filter
   on `|p - anchorWinProbability| + restKernelWinL1`.
2. **Explicit coordinate step (`anchoredStepConst`, `exists_quantumWinProbOn_insert_le`):**
   Tunes the four Markov thresholds to yield an unchecked coordinate `j ∉ C` whose insertion
   satisfies `quantumWinProbOn G α (insert j C) S ≤ p * (v + 4096 * (Δ / α¹⁶) ^ (1 / 8))`, where
   `Δ = (C.card * max (log (|A| |B|)) 1 + log (1 / p)) / (n - C.card)`.
3. **Greedy coordinate chain (`quantumWinProb_anchored_pow_le_of_le`):**
   Applies `Cslib.PCP.ParallelRepetition.exists_antitone_chain` and
   `Cslib.PCP.ParallelRepetition.le_exp_of_rpow_step` to obtain the prefactor-free exponential
   bound for any repeated strategy on fixed local Hilbert spaces `(ι, κ)`.

## Main definitions

* `Cslib.PCP.AnchoredDependency.anchorWinLossFailureBound`: Markov failure bound for the
  two-anchor win-mass deviation plus kernel `L¹` error.
* `Cslib.PCP.AnchoredDependency.anchoredStepConst`: the explicit step constant `4096`.

## Main results

* `Cslib.PCP.AnchoredDependency.exists_good_singleRound_coordinate`: combines the prepared-state
  good coordinates with the win-loss Markov filter.
* `Cslib.PCP.AnchoredDependency.exists_quantumWinProbOn_insert_le`: chooses one unchecked
  coordinate achieving the explicit 1/8-root single-step bound.
* `Cslib.PCP.AnchoredDependency.quantumWinProb_anchored_pow_le_of_le`: exponential decay for a
  repeated strategy on fixed local Hilbert spaces `(ι, κ)`.

## References

* [Bavarian, Vidick and Yuen, §6.1-6.2][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, printed pp. 34-38).
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*,
  Lemma 7.1][Holenstein2009].
* Built on the anchored repetition and `PMF` infrastructure by Christian Reitwiessner
  (`@chris-ai1`), Josha Dekker, Devon Tuma, Kexing Ying, and Renfei Zhou in
  `https://github.com/cslib-community/cslib-frontier`
  (commit `693aa445216e4802933f3b067350418b02cda47b`, Apache-2.0).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Matrix Quantum Finset Cslib.Probability.PMF
open ParallelRepetition (Shared exists_antitone_chain le_exp_of_rpow_step)
open scoped unitInterval

section GoodCoordinate

variable {X Y A B ι κ : Type*} {n m : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

/-- Markov failure probability for the two-anchor win-mass deviation plus kernel `L¹` error. -/
@[expose] noncomputable def anchorWinLossFailureBound (α : I) (m answers : ℕ) (p ζ : ℝ) : ℝ :=
  let w := (α : ℝ) ^ 2 / 2
  let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
  let ε₂ := Real.sqrt (m * Real.log (answers / p) / 2)
  ((2 * w + 1) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂))) / ((m : ℝ) * (w * ζ))

/-- Intersect the prepared-state good coordinates with the win-loss Markov filter. Whenever the
four failure bounds sum to strictly less than `1`, there exists an unchecked coordinate `j ∉ C`
satisfying both the prepared-state error bound and the win-loss error bound. -/
theorem exists_good_singleRound_coordinate [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {τ η ξ ζ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ) (hζ : 0 < ζ)
    (hlt :
      let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
      let answers := Fintype.card (C → A × B)
      ((anchorAlignmentFailureBound α m answers p τ +
        anchorNormalizationFailureBound α m answers p η) +
        anchorRestFailureBound α m answers p ξ) +
        anchorWinLossFailureBound α m answers p ζ < 1) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    ∃ (j : Free) (U : Rest j → Option X → Matrix ι ι ℂ) (V : Rest j → Option Y → Matrix κ κ ℂ)
      (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support),
      (∀ r x, U r x ∈ unitaryGroup ι ℂ) ∧
      (∀ r y, V r y ∈ unitaryGroup κ ℂ) ∧
      anchoredPairRestScore C G α j
        ((restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin) (fun q r =>
          ‖preparedCheckedVector G α C S j r (U r q.1) (V r q.2) -
            NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
              q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤
        anchorPreparationErrorBound α (τ + 2 * ξ) η ∧
      |p - anchorWinProbability G α C S j| + restKernelWinL1 G α C S j ≤ ζ * p := by
  classical
  intro p
  obtain ⟨U, V, g₁, hU, hV, hg₁, hgood₁⟩ :=
    exists_good_prepared_state_coordinates G α C S e hs hα hτ hη hξ
  let w := (α : ℝ) ^ 2 / 2
  let loss (i : Fin m) :=
    |p - anchorWinProbability G α C S (e i)| + restKernelWinL1 G α C S (e i)
  let g₂ := univ.filter fun i => loss i ≤ ζ * p
  have hp : 0 < p := (toOuterMeasure_toReal_pos_iff _ _).mpr hs
  have hw : 0 < w := by positivity
  have hcard : Fintype.card Free = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have hdev := sum_abs_anchorWinProbability_sub_le G α C S hs
  have hL1 := sum_restKernelWinL1_le G α C S hs
  dsimp only at hdev hL1
  rw [hcard, ← e.sum_comp (fun j => |p - anchorWinProbability G α C S j|)] at hdev
  rw [hcard, ← e.sum_comp (restKernelWinL1 G α C S)] at hL1
  have hg₂ : ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ g₂}).toReal ≤
      anchorWinLossFailureBound α m (Fintype.card (C → A × B)) p ζ := by
    have hsum : ∑ i, w * loss i ≤ p * ((2 * w + 1) * Real.sqrt (m * Real.log (1 / p) / 2) +
        2 * ((1 + w) * (2 * Real.sqrt (m * Real.log (1 / p) / 2) +
          Real.sqrt (m * Real.log ((Fintype.card (C → A × B) : ℝ) / p) / 2)))) := by
      simp only [loss, ← mul_sum, sum_add_distrib, mul_add]
      change w * ∑ x, restKernelWinL1 G α C S (e x) ≤ _ at hL1
      dsimp only [w] at hdev hL1 ⊢
      linarith
    have hmk := uniform_compl_finset_le_of_sum g₂ (fun i => w * loss i)
      (mul_pos hw (mul_pos hζ hp))
      (fun i => mul_nonneg hw.le (add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
      (fun i hi => by
        have hgt : ζ * p < loss i := by
          simpa only [g₂, mem_filter, mem_univ, true_and, not_le] using hi
        exact mul_le_mul_of_nonneg_left hgt.le hw.le)
      hsum
    refine hmk.trans_eq ?_
    rw [Fintype.card_fin, anchorWinLossFailureBound]
    dsimp only [w]
    field_simp [hp.ne']
  have hinter : ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ g₁ ∩ g₂}).toReal < 1 := by
    have hadd := toOuterMeasure_toReal_le_add (uniformOfFintype (Fin m))
      (E := {i | i ∉ g₁ ∩ g₂}) (s := {i | i ∉ g₁}) (t := {i | i ∉ g₂})
      fun _ hi => not_and_or.mp fun h => hi (mem_inter.mpr h)
    linarith
  obtain ⟨i, hi⟩ : (g₁ ∩ g₂).Nonempty := by
    by_contra h
    have huniv : {i : Fin m | i ∉ g₁ ∩ g₂} = Set.univ := by
      simp [Finset.not_nonempty_iff_eq_empty.mp h]
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
      ENNReal.toReal_one] at hinter
    exact lt_irrefl 1 hinter
  obtain ⟨hwin, hprep⟩ := hgood₁ i (mem_inter.mp hi).1
  exact ⟨e i, U i, V i, hwin, hU i, hV i, hprep, (mem_filter.mp (mem_inter.mp hi).2).2⟩

end GoodCoordinate

section ParameterBounds

/-- Explicit step constant in the 1/8-root single-coordinate recurrence for anchored repetition. -/
@[expose] def anchoredStepConst : ℝ := 4096

private theorem rpow_step_scales {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hΔ : 0 < Δ) (ht1 : 4096 * t < 1)
    (ht : t = (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8)) :
    let r := Real.sqrt Δ
    0 < t ∧
    r = (α : ℝ) ^ 8 * t ^ 4 ∧
    r ≤ (α : ℝ) ^ 6 * t ^ 2 ∧
    Δ ≤ r ∧
    r / (α : ℝ) ^ 2 ≤ Real.sqrt (α : ℝ) * t ∧
    Real.sqrt (1188 * r / (α : ℝ) ^ 3) ≤ 35 * (Real.sqrt (α : ℝ) * t) ∧
    Real.sqrt (1188 * r / (α : ℝ) ^ 3 / (α : ℝ)) ≤ 35 * (Real.sqrt (α : ℝ) * t) := by
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos (div_pos hΔ (by positivity)) _
  have ht8 : t ^ 8 = Δ / (α : ℝ) ^ 16 := ht ▸ (Real.rpow_natCast _ 8).symm.trans
    ((Real.rpow_mul (div_pos hΔ (by positivity)).le _ _).symm.trans (by norm_num))
  have hpow (k l : ℕ) : (α : ℝ) ^ k * t ^ l ≤ 1 := by
    nlinarith [pow_le_one₀ hα0.le α.property.2 (n := k),
      pow_le_one₀ ht0.le (by linarith : t ≤ 1) (n := l), pow_nonneg hα0.le k, pow_nonneg ht0.le l]
  have hreq : Real.sqrt Δ = (α : ℝ) ^ 8 * t ^ 4 := by
    rw [show Δ = ((α : ℝ) ^ 8 * t ^ 4) ^ 2 by
      rw [← mul_div_cancel₀ Δ (by positivity : (α : ℝ) ^ 16 ≠ 0), ← ht8]
      ring, Real.sqrt_sq (by positivity)]
  have hr_le : Real.sqrt Δ ≤ (α : ℝ) ^ 6 * t ^ 2 := by
    rw [hreq]
    nlinarith [hpow 2 2, show 0 ≤ (α : ℝ) ^ 6 * t ^ 2 by positivity,
      show (α : ℝ) ^ 8 * t ^ 4 = ((α : ℝ) ^ 6 * t ^ 2) * ((α : ℝ) ^ 2 * t ^ 2) by ring]
  have hΔr : Δ ≤ Real.sqrt Δ := by
    nlinarith [Real.sq_sqrt hΔ.le, Real.sqrt_nonneg Δ, hr_le.trans (hpow 6 2)]
  have hr_div : Real.sqrt Δ / (α : ℝ) ^ 2 ≤ Real.sqrt (α : ℝ) * t := by
    rw [hreq, show (α : ℝ) ^ 8 * t ^ 4 / (α : ℝ) ^ 2 = (α : ℝ) ^ 6 * t ^ 4 by field_simp [hα0.ne']]
    exact mul_le_mul (Real.le_sqrt_of_sq_le (by
        nlinarith [pow_le_one₀ hα0.le α.property.2 (n := 11),
          show ((α : ℝ) ^ 6) ^ 2 = (α : ℝ) * (α : ℝ) ^ 11 by ring]))
      (by nlinarith [pow_le_one₀ ht0.le (by linarith : t ≤ 1) (n := 3),
        show t ^ 4 = t * t ^ 3 by ring]) (by positivity) (Real.sqrt_nonneg _)
  have hηa : Real.sqrt (1188 * Real.sqrt Δ / (α : ℝ) ^ 3 / (α : ℝ)) ≤
      35 * (Real.sqrt (α : ℝ) * t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show 1188 * Real.sqrt Δ / (α : ℝ) ^ 3 / (α : ℝ) =
        1188 * ((α : ℝ) * t ^ 2) * ((α : ℝ) ^ 3 * t ^ 2) by
      rw [hreq]
      field_simp [hα0.ne'], mul_pow, mul_pow, Real.sq_sqrt hα0.le]
    nlinarith [hpow 3 2, show 0 ≤ (α : ℝ) * t ^ 2 by positivity]
  have hη : Real.sqrt (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) ≤ 35 * (Real.sqrt (α : ℝ) * t) :=
    (Real.sqrt_le_sqrt ((le_div_iff₀ hα0).mpr
      (by nlinarith [α.property.2, show 0 ≤ 1188 * Real.sqrt Δ / (α : ℝ) ^ 3 by positivity]))).trans
      hηa
  exact ⟨ht0, hreq, hr_le, hΔr, hr_div, hη, hηa⟩

private theorem anchorNoiseTerms_le {α : I} {m answers : ℕ} {p Δ : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt ((m : ℝ) * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt ((m : ℝ) * Real.log ((answers : ℝ) / p) / 2)
    let mr := (m : ℝ) * Real.sqrt Δ
    ε₁ ≤ mr ∧
    2 * (w * ε₁ + (1 + w) * (2 * ε₁ + ε₂)) ≤ 10 * mr ∧
    (2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂)) ≤ 11 * mr ∧
    anchorRestFailureBound α m answers p (45 * Real.sqrt Δ / (α : ℝ) ^ 2) ≤ 2 / 9 ∧
    anchorWinLossFailureBound α m answers p (99 * Real.sqrt Δ / (α : ℝ) ^ 2) ≤ 2 / 9 := by
  have hsqrt {a : ℝ} (ha : a ≤ (m : ℝ) * Δ) :
      Real.sqrt ((m : ℝ) * a / 2) ≤ (m : ℝ) * Real.sqrt Δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hΔ.le]
    nlinarith
  have hw : (0 : ℝ) ≤ (α : ℝ) ^ 2 / 2 ∧ (α : ℝ) ^ 2 / 2 ≤ 1 / 2 :=
    ⟨by positivity, by nlinarith [α.property.1, α.property.2]⟩
  have hε₁ := hsqrt hlog1
  have hε₂ := hsqrt hlog2
  have h1 := Real.sqrt_nonneg ((m : ℝ) * Real.log (1 / p) / 2)
  have h2 := Real.sqrt_nonneg ((m : ℝ) * Real.log ((answers : ℝ) / p) / 2)
  have hdiv {num c : ℝ} (hc : 0 < c) (hnum : num ≤ c / 9 * ((m : ℝ) * Real.sqrt Δ)) :
      num / ((m : ℝ) * ((α : ℝ) ^ 2 / 2 * (c * Real.sqrt Δ / (α : ℝ) ^ 2))) ≤ 2 / 9 := by
    rw [show (m : ℝ) * ((α : ℝ) ^ 2 / 2 * (c * Real.sqrt Δ / (α : ℝ) ^ 2)) =
        c / 2 * ((m : ℝ) * Real.sqrt Δ) by field_simp [hα0.ne'],
      div_le_iff₀ (mul_pos (half_pos hc) (mul_pos hm (Real.sqrt_pos.mpr hΔ)))]
    linarith
  exact ⟨hε₁, by nlinarith, by nlinarith, hdiv (by norm_num) (by nlinarith),
    hdiv (by norm_num) (by nlinarith)⟩

private theorem normFailure_le_two_ninths {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hp0 : 0 < p) (hΔ : 0 < Δ)
    (ht1 : 4096 * t < 1) (ht : t = (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8))
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ) :
    anchorNormalizationFailureBound α m answers p (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) ≤ 2 / 9 := by
  have ⟨hε₁, _, hB1, _, _⟩ := anchorNoiseTerms_le hα0 hm hΔ hlog1 hlog2
  have ⟨_, _, _, _, hr_div, _, _⟩ := rpow_step_scales hα0 hΔ ht1 ht
  have hα3 : 2 * (α : ℝ) + 1 ≤ 3 := by linarith [α.property.2]
  dsimp only [anchorNormalizationFailureBound]
  calc _ ≤ ((α : ℝ) * (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) * (p * (m * Real.sqrt Δ) / 2) +
        3 * (p * (11 * (m * Real.sqrt Δ)))) / _ := by gcongr
    _ ≤ 2 / 9 := by
      field_simp [hα0.ne']
      nlinarith [show 0 ≤ p * m * Real.sqrt Δ by positivity, (div_le_iff₀ (sq_pos_of_pos hα0)).mp
        (hr_div.trans (by nlinarith [Real.sqrt_le_one.mpr α.property.2] :
          Real.sqrt (α : ℝ) * t ≤ 1 / 18))]

private theorem alignFailure_lt_two_ninths {α : I} {m answers : ℕ} {p Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hm : 0 < (m : ℝ)) (hΔ : 0 < Δ)
    (ht1 : 4096 * t < 1) (ht : t = (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8))
    (hlog1 : Real.log (1 / p) ≤ (m : ℝ) * Δ)
    (hlog2 : Real.log ((answers : ℝ) / p) ≤ (m : ℝ) * Δ)
    (hlogDiff : Real.log (answers : ℝ) - Real.log p ≤ (m : ℝ) * Δ) :
    anchorAlignmentFailureBound α m answers p (96 * Real.sqrt (α : ℝ) * t) < 2 / 9 := by
  have ⟨_, hD, _, _, _⟩ := anchorNoiseTerms_le hα0 hm hΔ hlog1 hlog2
  have ⟨ht0, hreq, hr_le, hΔr, _, _, _⟩ := rpow_step_scales hα0 hΔ ht1 ht
  have hmr : 0 ≤ (m : ℝ) * Real.sqrt Δ := by positivity
  have hlog : (α : ℝ) ^ 2 * (Real.log (answers : ℝ) - Real.log p) ≤ (m : ℝ) * Real.sqrt Δ :=
    (mul_le_mul_of_nonneg_left (hlogDiff.trans (mul_le_mul_of_nonneg_left hΔr hm.le))
      (sq_nonneg _)).trans (by nlinarith [pow_le_one₀ hα0.le α.property.2 (n := 2)])
  dsimp only [anchorAlignmentFailureBound, anchoredAlignmentBound, anchoredAlignmentScale]
  rw [div_lt_iff₀ (by positivity)]
  calc (2 + (α : ℝ)) * _ ≤ 3 * (5 * (m * (α : ℝ) ^ 6 * t ^ 2) + 80 * (m * Real.sqrt Δ)) := by
        refine mul_le_mul (by linarith [α.property.2]) (add_le_add (Real.sqrt_le_iff.mpr
          ⟨by positivity, (mul_le_mul_of_nonneg_left (c := 164 * (m * Real.sqrt Δ))
            (by nlinarith [α.property.2]) (by positivity)).trans (by
              rw [hreq]
              nlinarith [show 0 ≤ (m : ℝ) ^ 2 * (α : ℝ) ^ 12 * t ^ 4 by positivity])⟩)
          (by nlinarith [α.property.2])) (by positivity) (by norm_num)
    _ < _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hα0.le]
        nlinarith [mul_le_mul_of_nonneg_left hr_le hm.le,
          show 0 < (m : ℝ) * (α : ℝ) ^ 6 * t ^ 2 by positivity]

private theorem totalPrepError_le_stepConst {α : I} {Δ t : ℝ}
    (hα0 : 0 < (α : ℝ)) (hΔ : 0 < Δ) (ht1 : 4096 * t < 1)
    (ht : t = (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8)) :
    2 * anchorPreparationErrorBound α
        (96 * Real.sqrt (α : ℝ) * t + 2 * (45 * Real.sqrt Δ / (α : ℝ) ^ 2))
        (1188 * Real.sqrt Δ / (α : ℝ) ^ 3) +
      99 * Real.sqrt Δ / (α : ℝ) ^ 2 ≤ anchoredStepConst * t := by
  set s := Real.sqrt (α : ℝ) * t
  have ⟨ht0, _, _, _, hr_div, hη, hηa⟩ := rpow_step_scales hα0 hΔ ht1 ht
  have hnoise : Real.sqrt (noise α : ℝ)⁻¹ + Real.sqrt (1 - (noise α : ℝ))⁻¹ ≤
      2 / Real.sqrt (α : ℝ) + 2 / Real.sqrt (α : ℝ) := by
    refine add_le_add ?_ ?_ <;> exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [coe_noise, div_pow, Real.sq_sqrt hα0.le,
        inv_le_iff_one_le_mul₀' (by linarith [α.property.2])]
      nlinarith [div_mul_cancel₀ ((2 : ℝ) ^ 2) hα0.ne', α.property.2]⟩
  dsimp only [anchorPreparationErrorBound, anchoredStepConst]
  rw [mul_div_assoc 45, mul_div_assoc 99, mul_assoc 96]
  calc _ ≤ 2 * (96 * s + 2 * (45 * s) + 35 * s + (96 * s + 2 * (45 * s) + 35 * s) +
        (2 / Real.sqrt (α : ℝ) + 2 / Real.sqrt (α : ℝ)) *
          (96 * s + 2 * (45 * s) + 35 * s + 35 * s) + 35 * s) + 99 * s := by gcongr
    _ ≤ _ := by
      dsimp only [s]
      field_simp [(Real.sqrt_pos.mpr hα0).ne']
      nlinarith [Real.sqrt_le_one.mpr α.property.2]

end ParameterBounds

section CoordinateStep

variable {X Y A B ι κ : Type*} {n : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I)

local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

/-- **Single-coordinate decay step** for anchored parallel repetition: for any strict subset
`C ⊊ Finset.univ` and any single-round upper bound `v` on the same local Hilbert spaces `(ι, κ)`,
there exists an unchecked coordinate `j ∉ C` achieving the 1/8-root recurrence with explicit
constant `anchoredStepConst = 4096`. -/
theorem exists_quantumWinProbOn_insert_le (C : Finset (Fin n)) (S : RepeatedStrategy)
    (hα : 0 < (α : ℝ)) (hC : C.card < n) {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    let L := max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1
    let p := quantumWinProbOn G α C S
    ∃ j : Fin n, j ∉ C ∧
      quantumWinProbOn G α (insert j C) S ≤
        p * (v + anchoredStepConst *
          (((C.card : ℝ) * L + Real.log (1 / p)) /
            (((n - C.card : ℕ) : ℝ) * (α : ℝ) ^ 16)) ^ ((1 : ℝ) / 8)) := by
  classical
  intro L p
  let e : Fin (n - C.card) ≃ {i : Fin n // i ∉ C} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])).symm
  let j₀ := e ⟨0, Nat.sub_pos_of_lt hC⟩
  by_cases hCempty : C = ∅
  · subst hCempty
    exact ⟨j₀.val, j₀.property, by simpa [p, Real.zero_rpow (by norm_num : (1 : ℝ) / 8 ≠ 0)]
      using quantumWinProbOn_singleton_le G α S j₀.val hv⟩
  by_cases hp0 : p = 0
  · exact ⟨j₀.val, j₀.property, by simpa only [hp0, zero_mul] using
      (quantumWinProbOn_anti G α S (subset_insert j₀.val C)).trans_eq hp0⟩
  have hp_pos : 0 < p := lt_of_le_of_ne (quantumWinProbOn_nonneg G α C S) (Ne.symm hp0)
  set m := n - C.card
  set Δ := ((C.card : ℝ) * L + Real.log (1 / p)) / (m : ℝ)
  set t := (Δ / (α : ℝ) ^ 16) ^ ((1 : ℝ) / 8)
  by_cases htriv : 1 ≤ anchoredStepConst * t
  · exact ⟨j₀.val, j₀.property, by
      rw [← div_div]
      nlinarith [quantumWinProbOn_anti G α S (subset_insert j₀.val C),
        (quantumWinProbOn_nonneg G α {j₀.val} S).trans
          (quantumWinProbOn_singleton_le G α S j₀.val hv)]⟩
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hC).ne'⟩
  have hs := (toOuterMeasure_toReal_pos_iff (transcriptLaw G α C S) (winsOnChecked G α C)).mp
    (by simpa only [checkedWinProb_eq_quantumWinProbOn] using hp_pos)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hC)
  have hL1 : 1 ≤ L := le_max_right _ _
  have hΔ_pos : 0 < Δ := div_pos (add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr
    (ne_empty_iff_nonempty.mp hCempty).card_pos) (by linarith))
    (Real.log_nonneg ((one_le_div hp_pos).mpr (quantumWinProbOn_le_one G α C S)))) hm_real
  have hmd : (m : ℝ) * Δ = (C.card : ℝ) * L + Real.log (1 / p) := mul_div_cancel₀ _ hm_real.ne'
  have hlog1 : Real.log (1 / p) ≤ m * Δ := by nlinarith [Nat.cast_nonneg (α := ℝ) C.card]
  have hlogDiff : Real.log (Fintype.card (C → A × B) : ℝ) - Real.log p ≤ (m : ℝ) * Δ := by
    simpa [Real.log_pow, hmd, one_div, Real.log_inv, sub_eq_add_neg] using
      mul_le_mul_of_nonneg_left (le_max_left _ 1) (Nat.cast_nonneg (α := ℝ) C.card)
  have hlog2 := (Real.log_div (Nat.cast_pos.mpr
    (@Fintype.card_pos _ _ ⟨hs.choose.1.2⟩)).ne' hp_pos.ne').trans_le hlogDiff
  have htriv' : 4096 * t < 1 := not_le.mp htriv
  have ⟨_, _, _, hRest, hWL⟩ := anchorNoiseTerms_le hα hm_real hΔ_pos hlog1 hlog2
  obtain ⟨j, U, V, hwin, hU, hV, hprep, hloss⟩ := exists_good_singleRound_coordinate
    G α C S e hs hα (τ := 96 * Real.sqrt (α : ℝ) * t)
    (η := 1188 * Real.sqrt Δ / (α : ℝ) ^ 3) (ξ := 45 * Real.sqrt Δ / (α : ℝ) ^ 2)
    (ζ := 99 * Real.sqrt Δ / (α : ℝ) ^ 2) (by positivity) (by positivity) (by positivity)
    (by positivity) (by
      rw [checkedWinProb_eq_quantumWinProbOn]
      linarith [alignFailure_lt_two_ninths hα hm_real hΔ_pos htriv' rfl hlog1 hlog2 hlogDiff,
        normFailure_le_two_ninths hα hm_real hp_pos hΔ_pos htriv' rfl hlog1 hlog2])
  exact ⟨j.val, j.property, by
    rw [← div_div]
    nlinarith [quantumWinProbOn_insert_le_of_prepared G α C S j U V hU hV hwin hv hprep,
      checkedWinProb_eq_quantumWinProbOn G α C S ▸ hloss,
      mul_le_mul_of_nonneg_left (totalPrepError_le_stepConst hα hΔ_pos htriv' rfl) hp_pos.le]⟩

end CoordinateStep

section Chain

variable {X Y A B ι κ : Type*} {n : ℕ}
  [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Dimension-preserving anchored parallel repetition bound** for a repeated strategy `S` on
local Hilbert spaces `(ι, κ)`: if every single-round strategy for `G.anchored α` on `(ι, κ)`
wins with probability at most `v`, then `S` wins `(G.anchored α).pow n` with probability
at most `exp (-((α¹⁶ * (1 - v)⁹ * n) / (8192 * 4096⁸ * max (log (|A| |B|)) 1)))`. -/
theorem quantumWinProb_anchored_pow_le_of_le [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (α : I) (n : ℕ)
    (S : QuantumStrategy (Fin n → Option X) (Fin n → Option Y) (Fin n → A) (Fin n → B) ι κ)
    {v : ℝ}
    (hv : ∀ T : QuantumStrategy (Option X) (Option Y) A B ι κ,
      (G.anchored α).quantumWinProb T ≤ v) :
    ((G.anchored α).pow n).quantumWinProb S ≤
      Real.exp (-((α : ℝ) ^ 16 * (1 - v) ^ 9 * (n : ℝ) /
        (8192 * anchoredStepConst ^ 8 *
          max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1))) := by
  rcases eq_or_lt_of_le α.property.1 with hα0 | hα
  · simpa [← hα0] using ((G.anchored α).pow n).quantumWinProb_le_one S
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  set L := max (Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))) 1
  obtain ⟨p, hp0, hpn, hmem, hmono, hstep'⟩ :=
    exists_antitone_chain (fun C => quantumWinProbOn G α C S)
      (fun k x => x * (v + anchoredStepConst *
        (((k : ℝ) * L + Real.log (1 / x)) / (((n - k : ℕ) : ℝ) * (α : ℝ) ^ 16)) ^ ((1 : ℝ) / 8)))
      (fun _ _ hCD => quantumWinProbOn_anti G α S hCD)
      (fun C hC => exists_quantumWinProbOn_insert_le G α C S hα hC hv)
  have hnn (m : ℕ) : 0 ≤ p m := by
    obtain ⟨C, hC⟩ := hmem m
    rw [hC]
    exact quantumWinProbOn_nonneg G α C S
  have hle1 (m : ℕ) : p m ≤ 1 := by
    obtain ⟨C, hC⟩ := hmem m
    rw [hC]
    exact quantumWinProbOn_le_one G α C S
  have hstep : ∀ m < n, p (m + 1) ≤
      p m * (v + (anchoredStepConst / (α : ℝ) ^ 2) *
        (((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m)) ^ ((1 : ℝ) / 8)) := by
    intro m hm
    refine (hstep' m hm).trans_eq ?_
    rw [Nat.cast_sub hm.le]
    have hlog : 0 ≤ Real.log (1 / p m) := by
      by_cases h0 : p m = 0
      · simp [h0]
      · exact Real.log_nonneg ((one_le_div (lt_of_le_of_ne (hnn m) (Ne.symm h0))).mpr (hle1 m))
    have hnum_nn : 0 ≤ ((m : ℝ) * L + Real.log (1 / p m)) / ((n : ℝ) - m) :=
      div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (le_max_right _ _))) hlog) (sub_nonneg.mpr (Nat.cast_le.mpr hm.le))
    have hα_rpow : ((α : ℝ) ^ 16) ^ ((1 : ℝ) / 8) = (α : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]
      norm_num
    rw [← div_div, Real.div_rpow hnum_nn (by positivity), hα_rpow, div_mul_eq_mul_div,
      mul_div_assoc]
  have hC1 : 1 ≤ anchoredStepConst / (α : ℝ) ^ 2 := by
    rw [anchoredStepConst, one_le_div (sq_pos_of_pos hα)]
    nlinarith [α.property.2]
  have hdecay := le_exp_of_rpow_step hC1 (le_max_right _ _)
    (hp0.trans (quantumWinProbOn_empty G α S)) hnn hmono hstep
  rw [← quantumWinProbOn_univ G α S, ← hpn]
  refine hdecay.trans_eq (congrArg Real.exp ?_)
  dsimp only [L]
  field_simp [hα.ne']

end Chain

end Cslib.PCP.AnchoredDependency
