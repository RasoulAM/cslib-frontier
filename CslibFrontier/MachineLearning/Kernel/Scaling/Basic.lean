/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenlearning fixed-point equations and spectral bounds for kernel ridge regression

Formalizes the finite-mode analytical fixed-point system for kernel ridge regression (KRR) from
Simon, Dickens, Karkada, and DeWeese (2023) [SimonDickensKarkadaDeWeese2023] and Canatar,
Bordelon, and Pehlevan (2021) [CanatarBordelonPehlevan2021]:

* **Fixed-point existence, uniqueness, and Simon–CBP equivalence:** on the valid parameter domain
  `EigenValid` (`λ_i ≥ 0`, `n > 0`, and either `δ > 0` or `δ = 0 ∧ n < #{i | λ_i > 0}`), there is
  a unique `κ > 0` solving `∑_i λ_i / (λ_i + κ) + δ / κ = n` (`eigenKappa_existsUnique`),
  equivalently `κ_CBP = P * κ` solving `κ_CBP = reg + ∑_ρ κ_CBP * η_ρ / (κ_CBP + P * η_ρ)`
  (`cbpKappa_eq`, `cbpKappa_unique`), together with mode learnability `L_i = λ_i / (λ_i + κ)`,
  variance-inflation parameter `γ = n⁻¹ ∑_i L_i² ∈ [0, 1)`, and overfitting factor
  `e_0 = n / (n - ∑_i L_i²) = 1 / (1 - γ) ≥ 1`.
* **Monotonicity and spectral bounds on `κ`**
  ([SimonDickensKarkadaDeWeese2023, Appendix I, Lemma I.1(b)–(d)]): strict antitonicity in `n`,
  strict monotonicity in `δ`, the ridge lower bound `δ / n ≤ κ`, the spectral tail upper bound
  `κ ≤ (δ + ∑_{i ≥ ℓ} λ_i) / (n - ℓ)` for `ℓ < n`, and the mode lower bound
  `λ_ℓ * ((ℓ + 1) / n - 1) ≤ κ` for antitone eigenvalues.

**Scope:** All results in this module are unconditional finite-mode analytical theorems about
the deterministic fixed-point equations and their scalar quantities; they do not make claims
about the empirical or expected risk of a random-sample trained KRR estimator, and no replica
trick or Gaussian-universality hypothesis is assumed. Predicted error formulas, spectral bias,
and task-model alignment live in the upper layer built on top of this module.

## Main definitions

* `Cslib.MachineLearning.Kernel.Scaling.EigenValid`: valid parameter domain.
* `Cslib.MachineLearning.Kernel.Scaling.eigenBudget`: budget function
  `g(κ) = ∑_i λ_i / (λ_i + κ) + δ / κ`.
* `Cslib.MachineLearning.Kernel.Scaling.eigenKappa`: Simon et al.'s effective regularization `κ`.
* `Cslib.MachineLearning.Kernel.Scaling.cbpKappa`: Canatar–Bordelon–Pehlevan's `κ_CBP = P * κ`.
* `Cslib.MachineLearning.Kernel.Scaling.eigenModeLrn`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpGamma`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenOverfit`: mode learnability `L_i`, variance-inflation
  factor `γ`, and overfitting coefficient `e_0`.

## Main results

* `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_existsUnique`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpKappa_eq`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpKappa_unique`: existence, uniqueness, and equivalence
  of the Simon and Canatar–Bordelon–Pehlevan fixed-point equations.
* `Cslib.MachineLearning.Kernel.Scaling.cbpGamma_bounds`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenOverfit_eq_and_bounds`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenOverfit_eq_one_iff`: bounds on `γ` and `e_0`.
* `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_lt_of_n_gt`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_lt_of_ridge_lt`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_ge_ridge_div`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_le_tail`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenKappa_ge_mode`: monotonicity and spectral bounds
  ([SimonDickensKarkadaDeWeese2023, Appendix I, Lemma I.1(b)–(d)]).

## References

* [A. Canatar, B. Bordelon, C. Pehlevan, *Spectral bias and task-model alignment explain
  generalization in kernel regression and infinitely wide neural
  networks*][CanatarBordelonPehlevan2021], Eq. (4).
* [J. B. Simon, M. Dickens, D. Karkada, M. R. DeWeese, *The Eigenlearning Framework: A
  Conservation Law Perspective on Kernel Regression and Wide Neural
  Networks*][SimonDickensKarkadaDeWeese2023], Section 4.1 (Eqs. (6)–(7) and the rational expression
  in Eq. (8); the derivative identity `n * ∂κ/∂δ` in Eq. (8) is outside this module) and
  Appendix I (Lemma I.1(b)–(d)).
-/

public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Cslib.MachineLearning.Kernel.Scaling

/-! ### Core definitions and valid parameter domain -/

section Definitions

/-- Number of strictly positive eigenvalues `#{i : Fin M | 0 < lam i}`. -/
def eigenPosCount {M : ℕ} (lam : Fin M → ℝ) : ℕ :=
  open Classical in (Finset.univ.filter fun i : Fin M => 0 < lam i).card

/-- Defining equation of `eigenPosCount`. -/
theorem eigenPosCount_def {M : ℕ} (lam : Fin M → ℝ) :
    eigenPosCount lam =
      (open Classical in (Finset.univ.filter fun i : Fin M => 0 < lam i).card) := by
  rw [eigenPosCount]

/-- Eigenlearning budget function `g(κ) = ∑_i λ_i / (λ_i + κ) + δ / κ`
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (6)]). Intended domain: `∀ i, 0 ≤ lam i`,
`δ ≥ 0`, `κ > 0`; division by zero maps to `0`. -/
def eigenBudget {M : ℕ} (lam : Fin M → ℝ) (δ κ : ℝ) : ℝ :=
  (∑ i : Fin M, lam i / (lam i + κ)) + δ / κ

/-- Defining equation of `eigenBudget`. -/
theorem eigenBudget_def {M : ℕ} (lam : Fin M → ℝ) (δ κ : ℝ) :
    eigenBudget lam δ κ = (∑ i : Fin M, lam i / (lam i + κ)) + δ / κ := by
  rw [eigenBudget]

/-- Valid parameter domain for a unique strictly positive eigenlearning effective regularization
`κ > 0`: nonnegative eigenvalues, `n > 0`, and either `δ > 0` or (`δ = 0` and
`n < #{i | λ_i > 0}`). -/
structure EigenValid {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) : Prop where
  /-- All kernel eigenvalues are nonnegative. -/
  nonneg : ∀ i, 0 ≤ lam i
  /-- Effective sample size is strictly positive. -/
  samples_pos : 0 < n
  /-- Either ridge regularization is positive or the system is underdetermined. -/
  ridge_or_underdetermined : 0 < δ ∨ (δ = 0 ∧ n < (eigenPosCount lam : ℝ))

/-- Effective regularization `κ` solving `∑_i λ_i / (λ_i + κ) + δ / κ = n`
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (6)]). Intended domain: `EigenValid lam δ n`,
where a unique `κ > 0` exists; returns `0` if no positive root exists. -/
def eigenKappa {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) : ℝ :=
  open Classical in if h : ∃ κ : ℝ, 0 < κ ∧ eigenBudget lam δ κ = n then h.choose else 0

/-- Defining equation of `eigenKappa`. -/
private theorem eigenKappa_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) :
    eigenKappa lam δ n =
      (open Classical in
        if h : ∃ κ : ℝ, 0 < κ ∧ eigenBudget lam δ κ = n then h.choose else 0) := by
  rw [eigenKappa]

/-- Effective regularization `κ_CBP = P * κ` in the convention of
[CanatarBordelonPehlevan2021, Eq. (4)], solving
`κ_CBP = reg + ∑_ρ κ_CBP * η_ρ / (κ_CBP + P * η_ρ)` on `EigenValid η reg P`. -/
def cbpKappa {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) : ℝ :=
  P * eigenKappa η reg P

/-- Defining equation of `cbpKappa`. -/
theorem cbpKappa_def {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) :
    cbpKappa η reg P = P * eigenKappa η reg P := by
  rw [cbpKappa]

/-- Predicted eigenmode learnability `L_i = λ_i / (λ_i + κ)`
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (7)]). -/
def eigenModeLrn {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (i : Fin M) : ℝ :=
  lam i / (lam i + eigenKappa lam δ n)

/-- Defining equation of `eigenModeLrn`. -/
theorem eigenModeLrn_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (i : Fin M) :
    eigenModeLrn lam δ n i = lam i / (lam i + eigenKappa lam δ n) := by
  rw [eigenModeLrn]

/-- Variance-inflation parameter `γ = n⁻¹ ∑_i L_i²`
([CanatarBordelonPehlevan2021, Eq. (4)]). -/
def cbpGamma {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) : ℝ :=
  (∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2) / n

/-- Defining equation of `cbpGamma`. -/
theorem cbpGamma_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) :
    cbpGamma lam δ n = (∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2) / n := by
  rw [cbpGamma]

/-- Overfitting coefficient `e_0 = n / (n - ∑_i L_i²) = 1 / (1 - γ)`
(rational expression in [SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (8)]). -/
def eigenOverfit {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) : ℝ :=
  n / (n - ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2)

/-- Defining equation of `eigenOverfit`. -/
theorem eigenOverfit_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) :
    eigenOverfit lam δ n = n / (n - ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2) := by
  rw [eigenOverfit]



/-- Constructor for `EigenValid` in the positive-ridge regime `δ > 0, n > 0`. -/
theorem EigenValid.of_ridge_pos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ n : ℝ} (hδ : 0 < δ) (hn : 0 < n) : EigenValid lam δ n :=
  ⟨hlam, hn, Or.inl hδ⟩

/-- Constructor for `EigenValid` in the ridgeless regime `δ = 0, 0 < n < #{i | λ_i > 0}`. -/
theorem EigenValid.of_ridgeless {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {n : ℝ} (hn : 0 < n) (hlt : n < (eigenPosCount lam : ℝ)) : EigenValid lam 0 n :=
  ⟨hlam, hn, Or.inr ⟨rfl, hlt⟩⟩

/-- Nonnegativity of `δ` under `EigenValid`. -/
theorem EigenValid.ridge_nonneg {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) : 0 ≤ δ := by
  rcases hv.ridge_or_underdetermined with h | ⟨rfl, _⟩
  · exact h.le
  · exact le_rfl

/-- Under `EigenValid`, either `δ > 0` or some eigenvalue is strictly positive. -/
theorem EigenValid.nontrivial {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) : 0 < δ ∨ ∃ i : Fin M, 0 < lam i := by
  rcases hv.ridge_or_underdetermined with h | ⟨_, hlt⟩
  · exact Or.inl h
  · right
    have hpos : 0 < eigenPosCount lam := by
      exact_mod_cast hv.samples_pos.trans hlt
    rw [eigenPosCount_def] at hpos
    classical
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

end Definitions

/-! ### Fixed-point existence, uniqueness, and Simon–CBP equivalence -/

section FixedPoint

private def eigenSecant {M : ℕ} (lam : Fin M → ℝ) (δ κ₁ κ₂ : ℝ) : ℝ :=
  (∑ i : Fin M, lam i / ((lam i + κ₁) * (lam i + κ₂))) + δ / (κ₁ * κ₂)

private theorem eigenBudget_sub_eq {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (δ : ℝ) {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) :
    eigenBudget lam δ κ₁ - eigenBudget lam δ κ₂ = (κ₂ - κ₁) * eigenSecant lam δ κ₁ κ₂ := by
  rw [eigenBudget_def, eigenBudget_def, eigenSecant, mul_add, Finset.mul_sum]
  have hsum : (∑ i : Fin M, lam i / (lam i + κ₁)) - ∑ i : Fin M, lam i / (lam i + κ₂) =
      ∑ i : Fin M, (κ₂ - κ₁) * (lam i / ((lam i + κ₁) * (lam i + κ₂))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd1 : 0 < lam i + κ₁ := add_pos_of_nonneg_of_pos (hlam i) h₁
    have hd2 : 0 < lam i + κ₂ := add_pos_of_nonneg_of_pos (hlam i) h₂
    field_simp [hd1.ne', hd2.ne']
    ring
  have hrid : δ / κ₁ - δ / κ₂ = (κ₂ - κ₁) * (δ / (κ₁ * κ₂)) := by
    field_simp [h₁.ne', h₂.ne']
  linarith

private theorem eigenSecant_pos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ κ₁ κ₂ : ℝ} (hδ : 0 ≤ δ) (hnt : 0 < δ ∨ ∃ i : Fin M, 0 < lam i)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) : 0 < eigenSecant lam δ κ₁ κ₂ := by
  rw [eigenSecant]
  have hsum_nn : 0 ≤ ∑ i : Fin M, lam i / ((lam i + κ₁) * (lam i + κ₂)) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hlam i)
      (mul_nonneg (add_nonneg (hlam i) h₁.le) (add_nonneg (hlam i) h₂.le))
  rcases hnt with hδp | ⟨i₀, hi₀⟩
  · exact add_pos_of_nonneg_of_pos hsum_nn (by positivity)
  · refine add_pos_of_pos_of_nonneg ?_ (by positivity)
    exact Finset.sum_pos'
      (fun i _ => div_nonneg (hlam i)
        (mul_nonneg (add_nonneg (hlam i) h₁.le) (add_nonneg (hlam i) h₂.le)))
      ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (by positivity)⟩

/-- `eigenBudget lam δ` is strictly decreasing on `(0, ∞)` whenever `δ > 0` or some `λ_i > 0`. -/
theorem eigenBudget_strictAntiOn {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnt : 0 < δ ∨ ∃ i : Fin M, 0 < lam i) :
    StrictAntiOn (eigenBudget lam δ) (Ioi 0) := fun κ₁ h₁ κ₂ h₂ hlt => by
  have hsub := eigenBudget_sub_eq hlam δ h₁ h₂
  have hpos := mul_pos (sub_pos.mpr hlt) (eigenSecant_pos hlam hδ hnt h₁ h₂)
  linarith

/-- `eigenBudget lam δ` is continuous on `(0, ∞)` for nonnegative eigenvalues `lam`. -/
theorem eigenBudget_continuousOn {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i) (δ : ℝ) :
    ContinuousOn (eigenBudget lam δ) (Ioi 0) := by
  have h1 : ContinuousOn (fun κ : ℝ => ∑ i : Fin M, lam i / (lam i + κ)) (Ioi 0) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_const.div (continuousOn_const.add continuousOn_id) fun κ hκ =>
        (add_pos_of_nonneg_of_pos (hlam i) (mem_Ioi.mp hκ)).ne'
  have h2 : ContinuousOn (fun κ : ℝ => δ / κ) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun κ hκ => (mem_Ioi.mp hκ).ne'
  exact (h1.add h2).congr fun κ _ => (eigenBudget_def lam δ κ).symm

private theorem eigenBudget_le_div {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (δ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    eigenBudget lam δ κ ≤ (δ + ∑ i : Fin M, lam i) / κ := by
  rw [eigenBudget_def, add_div, Finset.sum_div, add_comm (δ / κ)]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
  exact div_le_div_of_nonneg_left (hlam i) hκ (by linarith [hlam i])

private theorem eigenBudget_ridgeless_tendsto_posCount {M : ℕ} {lam : Fin M → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    Tendsto (eigenBudget lam 0) (𝓝[>] 0) (𝓝 (eigenPosCount lam : ℝ)) := by
  classical
  have hterm : ∀ i : Fin M, Tendsto (fun κ : ℝ => lam i / (lam i + κ)) (𝓝[>] 0)
      (𝓝 (if 0 < lam i then (1 : ℝ) else 0)) := fun i => by
    by_cases hi : 0 < lam i
    · rw [ite_eq_left hi]
      have hc : ContinuousAt (fun κ : ℝ => lam i / (lam i + κ)) 0 :=
        continuousAt_const.div
          ((continuousAt_const (y := lam i)).add (continuousAt_id (x := (0 : ℝ))))
          (by
            change lam i + 0 ≠ 0
            linarith)
      simpa only [add_zero, div_self hi.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds)
    · have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam i)
      rw [ite_eq_right hi]
      simp only [h0, zero_div]
      exact tendsto_const_nhds
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin M)) fun i _ => hterm i
  have hrhs : ∑ i : Fin M, (if 0 < lam i then (1 : ℝ) else 0) = (eigenPosCount lam : ℝ) := by
    rw [eigenPosCount_def]
    simp only [Finset.sum_boole]
  rw [hrhs] at hsum
  exact hsum.congr fun κ => by
    rw [eigenBudget_def, zero_div, add_zero]

/-- **Existence and uniqueness of `κ > 0`**
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (6)]): for every `EigenValid lam δ n`,
there is a unique `κ > 0` satisfying `eigenBudget lam δ κ = n`. -/
theorem eigenKappa_existsUnique {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) : ∃! κ : ℝ, 0 < κ ∧ eigenBudget lam δ κ = n := by
  have hlam := hv.nonneg
  have hn := hv.samples_pos
  have hδ := hv.ridge_nonneg
  have hnt := hv.nontrivial
  have hhi_ex : ∃ b : ℝ, 0 < b ∧ eigenBudget lam δ b ≤ n := by
    let b : ℝ := (δ + ∑ i : Fin M, lam i) / n + 1
    have hsum_nn : 0 ≤ ∑ i : Fin M, lam i := Finset.sum_nonneg fun i _ => hlam i
    have hb : 0 < b := by positivity
    refine ⟨b, hb, (eigenBudget_le_div hlam δ hb).trans ?_⟩
    rw [div_le_iff₀ hb]
    have hle : (δ + ∑ i : Fin M, lam i) / n ≤ b := by
      dsimp only [b]
      linarith
    exact ((div_le_iff₀ hn).mp hle).trans_eq (mul_comm _ _)
  have hlo_ex : ∃ a : ℝ, 0 < a ∧ n ≤ eigenBudget lam δ a := by
    rcases hv.ridge_or_underdetermined with hδp | ⟨rfl, hlt⟩
    · refine ⟨δ / n, div_pos hδp hn, ?_⟩
      rw [eigenBudget_def]
      have hsum_nn : 0 ≤ ∑ i : Fin M, lam i / (lam i + δ / n) :=
        Finset.sum_nonneg fun i _ =>
          div_nonneg (hlam i) (add_nonneg (hlam i) (div_nonneg hδp.le hn.le))
      have hdiv : δ / (δ / n) = n := by field_simp [hδp.ne', hn.ne']
      linarith
    · have hev := (eigenBudget_ridgeless_tendsto_posCount hlam).eventually (lt_mem_nhds hlt)
      obtain ⟨a, ha_gt, ha_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨a, ha_pos, ha_gt.le⟩
  obtain ⟨a, ha, hna⟩ := hlo_ex
  obtain ⟨b, hb, hbn⟩ := hhi_ex
  have hanti := eigenBudget_strictAntiOn hlam hδ hnt
  have hab : a ≤ b := by
    by_contra hlt
    exact absurd (hanti hb ha (not_le.mp hlt)) (not_lt.mpr (hbn.trans hna))
  have hcont : ContinuousOn (eigenBudget lam δ) (Icc a b) :=
    (eigenBudget_continuousOn hlam δ).mono fun x hx => lt_of_lt_of_le ha hx.1
  obtain ⟨κ, hκ_mem, hκ_eq⟩ := intermediate_value_Icc' hab hcont ⟨hbn, hna⟩
  exact ⟨κ, ⟨lt_of_lt_of_le ha hκ_mem.1, hκ_eq⟩, fun κ' ⟨hκ'p, hκ'eq⟩ =>
    hanti.injOn hκ'p (lt_of_lt_of_le ha hκ_mem.1) (hκ'eq.trans hκ_eq.symm)⟩

/-- Positivity of `eigenKappa` under `EigenValid`. -/
theorem eigenKappa_pos {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    0 < eigenKappa lam δ n := by
  have hex : ∃ κ : ℝ, 0 < κ ∧ eigenBudget lam δ κ = n := (eigenKappa_existsUnique hv).exists
  rw [eigenKappa_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Fixed-point equation `∑_i λ_i / (λ_i + κ) + δ / κ = n` under `EigenValid`. -/
theorem eigenKappa_eq {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    eigenBudget lam δ (eigenKappa lam δ n) = n := by
  have hex : ∃ κ : ℝ, 0 < κ ∧ eigenBudget lam δ κ = n := (eigenKappa_existsUnique hv).exists
  rw [eigenKappa_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- Uniqueness characterization of `eigenKappa`. -/
theorem eigenKappa_unique {M : ℕ} {lam : Fin M → ℝ} {δ n κ : ℝ}
    (hv : EigenValid lam δ n) (hκ : 0 < κ) (heq : eigenBudget lam δ κ = n) :
    κ = eigenKappa lam δ n :=
  (eigenKappa_existsUnique hv).unique ⟨hκ, heq⟩ ⟨eigenKappa_pos hv, eigenKappa_eq hv⟩

/-- Positivity of `cbpKappa` under `EigenValid`. -/
theorem cbpKappa_pos {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ} (hv : EigenValid η reg P) :
    0 < cbpKappa η reg P := by
  rw [cbpKappa_def]
  exact mul_pos hv.samples_pos (eigenKappa_pos hv)

/-- Fixed-point equation for `κ_CBP` ([CanatarBordelonPehlevan2021, Eq. (4)]):
`κ_CBP = reg + ∑_ρ κ_CBP * η_ρ / (κ_CBP + P * η_ρ)`. -/
theorem cbpKappa_eq {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ} (hv : EigenValid η reg P) :
    cbpKappa η reg P = reg + ∑ ρ : Fin M,
      cbpKappa η reg P * η ρ / (cbpKappa η reg P + P * η ρ) := by
  have hP := hv.samples_pos
  set κ := eigenKappa η reg P
  have hκ : 0 < κ := eigenKappa_pos hv
  have heq : (∑ ρ : Fin M, η ρ / (η ρ + κ)) + reg / κ = P := by
    rw [← eigenBudget_def]
    exact eigenKappa_eq hv
  have hmul := congrArg (fun x => κ * x) heq
  rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ hκ.ne'] at hmul
  rw [cbpKappa_def]
  have hsum : ∑ ρ : Fin M, P * κ * η ρ / (P * κ + P * η ρ) =
      ∑ ρ : Fin M, κ * (η ρ / (η ρ + κ)) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hd : 0 < η ρ + κ := add_pos_of_nonneg_of_pos (hv.nonneg ρ) hκ
    have hd2 : P * κ + P * η ρ = P * (η ρ + κ) := by ring
    rw [hd2]
    field_simp [hP.ne', hd.ne']
  rw [hsum]
  linarith

/-- Uniqueness of the positive solution to the fixed-point equation for `cbpKappa`. -/
theorem cbpKappa_unique {M : ℕ} {η : Fin M → ℝ} {reg P K : ℝ} (hv : EigenValid η reg P)
    (hK : 0 < K) (heq : K = reg + ∑ ρ : Fin M, K * η ρ / (K + P * η ρ)) :
    K = cbpKappa η reg P := by
  have hP := hv.samples_pos
  have hκ : K / P = eigenKappa η reg P := by
    refine eigenKappa_unique hv (div_pos hK hP) ?_
    rw [eigenBudget_def]
    have hsum : ∑ ρ : Fin M, η ρ / (η ρ + K / P) =
        (P / K) * ∑ ρ : Fin M, K * η ρ / (K + P * η ρ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hd1 : 0 < η ρ + K / P := add_pos_of_nonneg_of_pos (hv.nonneg ρ) (div_pos hK hP)
      have hd2 : 0 < K + P * η ρ := by
        have := hv.nonneg ρ
        positivity
      field_simp [hP.ne', hK.ne', hd1.ne', hd2.ne']
      ring
    have hreg : reg / (K / P) = (P / K) * reg := by field_simp [hP.ne', hK.ne']
    rw [hsum, hreg, ← mul_add, add_comm, ← heq]
    field_simp [hK.ne']
  rw [cbpKappa_def, ← hκ, mul_div_cancel₀ _ hP.ne']

/-- Basic bounds `0 ≤ L_i < 1` and `1 - L_i = κ / (λ_i + κ)` under `EigenValid`. -/
theorem eigenModeLrn_bounds {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n)
    (i : Fin M) :
    0 ≤ eigenModeLrn lam δ n i ∧ eigenModeLrn lam δ n i < 1 ∧
      1 - eigenModeLrn lam δ n i = eigenKappa lam δ n / (lam i + eigenKappa lam δ n) := by
  have hκ := eigenKappa_pos hv
  have hi := hv.nonneg i
  have hd : 0 < lam i + eigenKappa lam δ n := by linarith
  rw [eigenModeLrn_def]
  refine ⟨div_nonneg hi hd.le, (div_lt_one hd).mpr (by linarith), ?_⟩
  field_simp [hd.ne']
  ring

/-- Fundamental identity `n - ∑_i L_i² = ∑_i L_i (1 - L_i) + δ / κ`. -/
theorem eigenKappa_sub_sum_sq_eq {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    n - ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2 =
      (∑ i : Fin M, eigenModeLrn lam δ n i * (1 - eigenModeLrn lam δ n i)) +
        δ / eigenKappa lam δ n := by
  have heq : (∑ i : Fin M, eigenModeLrn lam δ n i) + δ / eigenKappa lam δ n = n := by
    simp only [eigenModeLrn_def]
    rw [← eigenBudget_def]
    exact eigenKappa_eq hv
  conv_lhs =>
    arg 1
    rw [← heq]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem eigenKappa_mul_secant_self {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) :
    let κ := eigenKappa lam δ n
    κ * eigenSecant lam δ κ κ = n - ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2 := by
  intro κ
  have hκ : 0 < κ := eigenKappa_pos hv
  rw [eigenKappa_sub_sum_sq_eq hv, eigenSecant, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(eigenModeLrn_bounds hv i).2.2, eigenModeLrn_def]
    dsimp only [κ]
    rw [mul_div_assoc', div_mul_div_comm]
    ring
  · dsimp only [κ] at hκ ⊢
    field_simp [hκ.ne']

/-- Strict positivity of `n - ∑_i L_i²` under `EigenValid`. -/
theorem eigen_denom_pos {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    0 < n - ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2 := by
  rw [← eigenKappa_mul_secant_self hv]
  exact mul_pos (eigenKappa_pos hv)
    (eigenSecant_pos hv.nonneg hv.ridge_nonneg hv.nontrivial
      (eigenKappa_pos hv) (eigenKappa_pos hv))

/-- Bounds `0 ≤ γ < 1` on the variance-inflation parameter `cbpGamma`. -/
theorem cbpGamma_bounds {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    0 ≤ cbpGamma lam δ n ∧ cbpGamma lam δ n < 1 := by
  have hn := hv.samples_pos
  rw [cbpGamma_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le, ?_⟩
  rw [div_lt_one hn]
  linarith [eigen_denom_pos hv]

/-- Exact formula `γ = ∑_ρ P η_ρ² / (κ_CBP + P η_ρ)²`
([CanatarBordelonPehlevan2021, Eq. (4)]). -/
theorem cbpGamma_eq_cbp_form {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ} (hv : EigenValid η reg P) :
    cbpGamma η reg P =
      ∑ ρ : Fin M, P * (η ρ) ^ 2 / (cbpKappa η reg P + P * η ρ) ^ 2 := by
  have hP := hv.samples_pos
  have hκ := eigenKappa_pos hv
  rw [cbpGamma_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hd : 0 < η ρ + eigenKappa η reg P := add_pos_of_nonneg_of_pos (hv.nonneg ρ) hκ
  rw [eigenModeLrn_def, cbpKappa_def,
    show P * eigenKappa η reg P + P * η ρ = P * (η ρ + eigenKappa η reg P) by ring]
  field_simp [hP.ne', hd.ne']

/-- Overfitting factor identities and bounds: `e_0 = 1 / (1 - γ)`, `e_0 ≥ 1`, and `e_0 > 1`
strictly whenever some `λ_i > 0` ([SimonDickensKarkadaDeWeese2023, Section 4.1]). -/
theorem eigenOverfit_eq_and_bounds {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) :
    eigenOverfit lam δ n = 1 / (1 - cbpGamma lam δ n) ∧
      1 ≤ eigenOverfit lam δ n ∧
      ((∃ i : Fin M, 0 < lam i) → 1 < eigenOverfit lam δ n) := by
  have hn := hv.samples_pos
  have hd := eigen_denom_pos hv
  have hsum_nn : 0 ≤ ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : eigenOverfit lam δ n = 1 / (1 - cbpGamma lam δ n) := by
    rw [eigenOverfit_def, cbpGamma_def]
    field_simp [hn.ne', hd.ne']
  have hge : 1 ≤ eigenOverfit lam δ n := by
    rw [eigenOverfit_def, one_le_div hd]
    linarith
  refine ⟨heq, hge, fun ⟨i₀, hi₀⟩ => ?_⟩
  rw [eigenOverfit_def, one_lt_div hd]
  have hLi_pos : 0 < eigenModeLrn lam δ n i₀ := by
    rw [eigenModeLrn_def]
    exact div_pos hi₀ (add_pos hi₀ (eigenKappa_pos hv))
  have hsum_pos : 0 < ∑ i : Fin M, (eigenModeLrn lam δ n i) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hLi_pos⟩
  linarith

/-- Characterization of the boundary case `e_0 = 1` on `EigenValid`: the overfitting coefficient
equals `1` iff every eigenvalue vanishes. -/
theorem eigenOverfit_eq_one_iff {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    eigenOverfit lam δ n = 1 ↔ ∀ i, lam i = 0 := by
  constructor
  · intro h1 i
    by_contra hne
    have hpos : 0 < lam i := lt_of_le_of_ne (hv.nonneg i) (Ne.symm hne)
    exact absurd h1 (ne_of_gt ((eigenOverfit_eq_and_bounds hv).2.2 ⟨i, hpos⟩))
  · intro hzero
    have hfun : lam = fun _ => 0 := funext hzero
    rw [hfun]
    simp only [eigenOverfit_def, eigenModeLrn_def, zero_div, zero_pow two_ne_zero,
      Finset.sum_const_zero, sub_zero, div_self hv.samples_pos.ne']

end FixedPoint

/-! ### Monotonicity and spectral bounds on `κ` (Lemma I.1) -/

section MonotonicityAndBounds

/-- Strict monotonicity of `κ` in `n`
([SimonDickensKarkadaDeWeese2023, Appendix I, Lemma I.1(b)]): `n₁ < n₂ → κ(n₂) < κ(n₁)`. -/
theorem eigenKappa_lt_of_n_gt {M : ℕ} {lam : Fin M → ℝ} {δ n₁ n₂ : ℝ}
    (hv₁ : EigenValid lam δ n₁) (hv₂ : EigenValid lam δ n₂) (hlt : n₁ < n₂) :
    eigenKappa lam δ n₂ < eigenKappa lam δ n₁ := by
  have hanti := eigenBudget_strictAntiOn hv₁.nonneg hv₁.ridge_nonneg hv₁.nontrivial
  by_contra hge
  have hle : eigenKappa lam δ n₁ ≤ eigenKappa lam δ n₂ := not_lt.mp hge
  have hb : eigenBudget lam δ (eigenKappa lam δ n₂) ≤ eigenBudget lam δ (eigenKappa lam δ n₁) :=
    hanti.antitoneOn (eigenKappa_pos hv₁) (eigenKappa_pos hv₂) hle
  rw [eigenKappa_eq hv₁, eigenKappa_eq hv₂] at hb
  linarith

/-- `n ↦ eigenKappa lam δ n` is strictly decreasing on `(0, ∞)` when `δ > 0`. -/
theorem eigenKappa_strictAntiOn_n_of_pos {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {δ : ℝ} (hδ : 0 < δ) : StrictAntiOn (eigenKappa lam δ) (Ioi 0) :=
  fun _ h₁ _ h₂ hlt =>
    eigenKappa_lt_of_n_gt (EigenValid.of_ridge_pos hlam hδ h₁)
      (EigenValid.of_ridge_pos hlam hδ h₂) hlt

/-- `n ↦ eigenKappa lam 0 n` is strictly decreasing on `(0, #{i | λ_i > 0})`. -/
theorem eigenKappa_strictAntiOn_n_ridgeless {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    StrictAntiOn (eigenKappa lam 0) (Ioo 0 (eigenPosCount lam : ℝ)) :=
  fun _ h₁ _ h₂ hlt =>
    eigenKappa_lt_of_n_gt (EigenValid.of_ridgeless hlam h₁.1 h₁.2)
      (EigenValid.of_ridgeless hlam h₂.1 h₂.2) hlt

/-- Strict monotonicity of `κ` in the ridge `δ`: `δ₁ < δ₂ → κ(δ₁) < κ(δ₂)`. -/
theorem eigenKappa_lt_of_ridge_lt {M : ℕ} {lam : Fin M → ℝ} {δ₁ δ₂ n : ℝ}
    (hv₁ : EigenValid lam δ₁ n) (hlt : δ₁ < δ₂) :
    eigenKappa lam δ₁ n < eigenKappa lam δ₂ n := by
  have hv₂ : EigenValid lam δ₂ n :=
    EigenValid.of_ridge_pos hv₁.nonneg (hv₁.ridge_nonneg.trans_lt hlt) hv₁.samples_pos
  set κ₁ := eigenKappa lam δ₁ n
  set κ₂ := eigenKappa lam δ₂ n
  have hκ₁ : 0 < κ₁ := eigenKappa_pos hv₁
  have hκ₂ : 0 < κ₂ := eigenKappa_pos hv₂
  have hanti := eigenBudget_strictAntiOn hv₁.nonneg hv₁.ridge_nonneg hv₁.nontrivial
  have hb : eigenBudget lam δ₁ κ₂ < eigenBudget lam δ₁ κ₁ := by
    rw [eigenKappa_eq hv₁, ← eigenKappa_eq hv₂, eigenBudget_def, eigenBudget_def]
    linarith [div_lt_div_of_pos_right hlt hκ₂]
  by_contra hge
  exact absurd (hanti.antitoneOn hκ₂ hκ₁ (not_lt.mp hge)) (not_le.mpr hb)

/-- `δ ↦ eigenKappa lam δ n` is strictly increasing on `(0, ∞)` for `n > 0`. -/
theorem eigenKappa_strictMonoOn_ridge {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {n : ℝ} (hn : 0 < n) : StrictMonoOn (fun δ => eigenKappa lam δ n) (Ioi 0) :=
  fun _ h₁ _ _ hlt =>
    eigenKappa_lt_of_ridge_lt (EigenValid.of_ridge_pos hlam h₁ hn) hlt

/-- Simple ridge lower bound `δ / n ≤ κ` under `EigenValid`. -/
theorem eigenKappa_ge_ridge_div {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n) :
    δ / n ≤ eigenKappa lam δ n := by
  have hκ := eigenKappa_pos hv
  have heq : (∑ i : Fin M, lam i / (lam i + eigenKappa lam δ n)) + δ / eigenKappa lam δ n = n := by
    rw [← eigenBudget_def]
    exact eigenKappa_eq hv
  have hnn : 0 ≤ ∑ i : Fin M, lam i / (lam i + eigenKappa lam δ n) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hv.nonneg i) (by linarith [hv.nonneg i])
  have hle : δ / eigenKappa lam δ n ≤ n := by linarith
  rw [div_le_iff₀ hv.samples_pos]
  linarith [(div_le_iff₀ hκ).mp hle]

/-- **Spectral tail upper bound** ([SimonDickensKarkadaDeWeese2023, Appendix I, Lemma I.1(c)]):
for every `ℓ : ℕ` with `ℓ < n`, `κ ≤ (δ + ∑_{i ≥ ℓ} λ_i) / (n - ℓ)`. -/
theorem eigenKappa_le_tail {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) {ℓ : ℕ} (hℓ : (ℓ : ℝ) < n) :
    eigenKappa lam δ n ≤
      (δ + ∑ i ∈ Finset.univ.filter (fun i : Fin M => ℓ ≤ i.val), lam i) / (n - (ℓ : ℝ)) := by
  set κ := eigenKappa lam δ n
  have hκ : 0 < κ := eigenKappa_pos hv
  have heq : (∑ i : Fin M, lam i / (lam i + κ)) + δ / κ = n := by
    rw [← eigenBudget_def]
    exact eigenKappa_eq hv
  set S_lo := Finset.univ.filter (fun i : Fin M => ¬ ℓ ≤ i.val)
  set S_hi := Finset.univ.filter (fun i : Fin M => ℓ ≤ i.val)
  have hsplit : ∑ i : Fin M, lam i / (lam i + κ) =
      (∑ i ∈ S_hi, lam i / (lam i + κ)) + ∑ i ∈ S_lo, lam i / (lam i + κ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlo_card : S_lo.card ≤ ℓ := by
    rw [← Finset.card_range ℓ]
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp (Finset.mem_filter.mp hi).2))
  have hlo_le : ∑ i ∈ S_lo, lam i / (lam i + κ) ≤ (ℓ : ℝ) := by
    calc ∑ i ∈ S_lo, lam i / (lam i + κ)
        ≤ ∑ _i ∈ S_lo, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (div_le_one (add_pos_of_nonneg_of_pos (hv.nonneg i) hκ)).mpr (by linarith)
      _ = (S_lo.card : ℝ) := by simp
      _ ≤ (ℓ : ℝ) := by exact_mod_cast hlo_card
  have hhi_le : ∑ i ∈ S_hi, lam i / (lam i + κ) ≤ (∑ i ∈ S_hi, lam i) / κ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_left (hv.nonneg i) hκ (by linarith [hv.nonneg i])
  have hbound : n - (ℓ : ℝ) ≤ (δ + ∑ i ∈ S_hi, lam i) / κ := by
    rw [add_div]
    linarith
  have hmul : (n - (ℓ : ℝ)) * κ ≤ δ + ∑ i ∈ S_hi, lam i := (le_div_iff₀ hκ).mp hbound
  exact (le_div_iff₀ (sub_pos.mpr hℓ)).mpr (by linarith)

/-- **Mode lower bound** ([SimonDickensKarkadaDeWeese2023, Appendix I, Lemma I.1(d)]): for
antitone `lam` and any 0-indexed `ℓ : Fin M`, `λ_ℓ * ((ℓ + 1) / n - 1) ≤ κ`. -/
theorem eigenKappa_ge_mode {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) (hanti : Antitone lam) (ℓ : Fin M) :
    lam ℓ * (((ℓ.val + 1 : ℕ) : ℝ) / n - 1) ≤ eigenKappa lam δ n := by
  set κ := eigenKappa lam δ n
  have hκ : 0 < κ := eigenKappa_pos hv
  have hn : 0 < n := hv.samples_pos
  have heq : (∑ i : Fin M, lam i / (lam i + κ)) + δ / κ = n := by
    rw [← eigenBudget_def]
    exact eigenKappa_eq hv
  set S := Finset.Iic ℓ
  have hScard : S.card = ℓ.val + 1 := Fin.card_Iic ℓ
  have hge : ((ℓ.val + 1 : ℕ) : ℝ) * (lam ℓ / (lam ℓ + κ)) ≤ n := by
    calc ((ℓ.val + 1 : ℕ) : ℝ) * (lam ℓ / (lam ℓ + κ))
        = ∑ _i ∈ S, lam ℓ / (lam ℓ + κ) := by rw [Finset.sum_const, hScard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, lam i / (lam i + κ) := Finset.sum_le_sum fun i hi => by
          have hle : lam ℓ ≤ lam i := hanti (Finset.mem_Iic.mp hi)
          rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (hv.nonneg ℓ) hκ)
            (add_pos_of_nonneg_of_pos (hv.nonneg i) hκ)]
          nlinarith
      _ ≤ ∑ i : Fin M, lam i / (lam i + κ) := Finset.sum_le_univ_sum_of_nonneg fun i =>
          div_nonneg (hv.nonneg i) (add_pos_of_nonneg_of_pos (hv.nonneg i) hκ).le
      _ ≤ n := by linarith [div_nonneg hv.ridge_nonneg hκ.le]
  have hd : 0 < lam ℓ + κ := add_pos_of_nonneg_of_pos (hv.nonneg ℓ) hκ
  have hmul : ((ℓ.val + 1 : ℕ) : ℝ) * lam ℓ ≤ n * (lam ℓ + κ) := by
    rw [mul_div_assoc', div_le_iff₀ hd] at hge
    exact hge
  have hrew : lam ℓ * (((ℓ.val + 1 : ℕ) : ℝ) / n - 1) =
      lam ℓ * (((ℓ.val + 1 : ℕ) : ℝ) - n) / n := by field_simp [hn.ne']
  rw [hrew, div_le_iff₀ hn]
  linarith

end MonotonicityAndBounds


/-! ### Non-vacuity witness -/

/-- Positive non-vacuity witness: on a 2-mode spectrum `lam = fun _ => 1` with `δ = 1` and `n = 2`,
`eigenKappa = 1`, `cbpKappa = 2`, `cbpGamma = 1 / 4`, and `eigenOverfit = 4 / 3`. -/
private example :
    let lam : Fin 2 → ℝ := fun _ => 1
    eigenKappa lam 1 2 = 1 ∧ cbpKappa lam 1 2 = 2 ∧
      cbpGamma lam 1 2 = 1 / 4 ∧ eigenOverfit lam 1 2 = 4 / 3 := by
  intro lam
  have hv : EigenValid lam 1 2 :=
    EigenValid.of_ridge_pos (fun _ => zero_le_one) zero_lt_one two_pos
  have hκ : eigenKappa lam 1 2 = 1 := by
    refine (eigenKappa_unique hv zero_lt_one ?_).symm
    rw [eigenBudget_def]
    simp [lam]
    norm_num
  refine ⟨hκ, ?_, ?_, ?_⟩
  · rw [cbpKappa_def, hκ]
    norm_num
  · rw [cbpGamma_def]
    simp [eigenModeLrn_def, hκ, lam]
    norm_num
  · rw [eigenOverfit_def]
    simp [eigenModeLrn_def, hκ, lam]
    norm_num

/-- Ridgeless boundary witness (`δ = 0`, spectrum `(1, 1, 0)`): `eigenPosCount = 2`, so `n = 1`
has unique positive root `κ = 1`, whereas `n = 2` has no positive root even though `2 < 3 = M`. -/
private example :
    let lam : Fin 3 → ℝ := ![1, 1, 0]
    eigenPosCount lam = 2 ∧ eigenKappa lam 0 1 = 1 ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ eigenBudget lam 0 κ = 2 := by
  intro lam
  have hpos : eigenPosCount lam = 2 := by
    rw [eigenPosCount_def]
    have hset : (Finset.univ.filter fun i : Fin 3 => 0 < lam i) = {0, 1} := by
      ext i
      fin_cases i <;> simp [lam]
    rw [hset]
    decide
  have hv : EigenValid lam 0 1 := by
    refine EigenValid.of_ridgeless (fun i => by fin_cases i <;> simp [lam]) zero_lt_one ?_
    rw [hpos]
    norm_num
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hval : ∀ κ : ℝ, eigenBudget lam 0 κ = (1 + κ)⁻¹ + (1 + κ)⁻¹ := fun κ => by
    rw [eigenBudget_def, huniv]
    simp [lam]
  refine ⟨hpos, ?_, ?_⟩
  · refine (eigenKappa_unique hv zero_lt_one ?_).symm
    rw [hval]
    norm_num
  · rintro ⟨κ, hκ, heq⟩
    rw [hval] at heq
    have hlt : (1 + κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith

end Cslib.MachineLearning.Kernel.Scaling
