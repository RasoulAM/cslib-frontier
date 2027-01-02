/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Conductance
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import CslibFrontier.Probability.PMF.Mix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.HeterogeneousProduct
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation, slowing, dyadic coins, and rejection filtering for Markov chains

Four pure-probability tools supporting finite-precision simulation and approximate counting from
rapidly mixing Markov chains, without any computability dependencies:

1. **Kernel perturbation drift (`dist_pow_le_of_dist_step_on`, `dist_pow_le_of_dist_step_le`):**
   if two Markov chains `P` and `Q` agree within total-variation distance `δ` at every step on a
   `P`-closed subset `C`, then their `t`-step laws from any `x ∈ C` stay within `t * δ`.
2. **Slowed Markov chains (`MarkovChain.slow`):** the convex mixture `p · P + (1 - p) · I` with
   holding probability `1 - p` (`p ∈ [0, 1]`) preserves stationarity and reversibility, generalizes
   `MarkovChain.lazy` (`p = 1 / 2`), scales disjoint ergodic flow, conductance, Dirichlet form, and
   spectral gap linearly by `p`, and slows any one-step path-coupling contraction `κ` to
   `1 - p * (1 - κ)`.
3. **Dyadic rational coins and symmetric-weight Metropolis ratios (`dyadicRationalCoin`,
   `metropolisRatio_of_symmetric_natWeights`):** drawing `r` uniformly below `2 ^ B` and testing
   `r * b < 2 ^ B * a` approximates `acceptCoin (a / b)` within total-variation distance
   `(1 / 2) ^ B` for all natural `a, b` (matching `acceptCoin` exactly at `a = 0`, `b = 0`, and
   `b ≤ a`), and symmetric-proposal Metropolis ratios for rational natural weights simplify
   pointwise without a finiteness precondition on the normalizing constant.
4. **Abstract rejection filtering (`rejectionFilterOption`, `rejectionFilter`):** running `T`
   independent draws from `μ` within `δ` of `ν` and returning the first hit in `A` (with
   `ν(A) ≥ p₀ > 0`) approximates the conditioned law `ν(. | A)` within total-variation distance
   `δ / p₀ + exp (-((p₀ - δ) * T))` (sharpening the factor `2` in [JerrumSinclairVigoda2004],
   ECCC TR00-079, Section 2.2, Lemma 2, p. 5 via `Cslib.Probability.PMF.dist_filter_le`).

## Main definitions

* `Cslib.Probability.MarkovChain.slow`: the `p`-slowed Markov chain `p · P + (1 - p) · I`.
* `Cslib.Probability.MarkovChain.dyadicRationalCoin`: `B`-bit dyadic rational acceptance coin.
* `Cslib.Probability.MarkovChain.rejectionFilterOption`,
  `Cslib.Probability.MarkovChain.rejectionFilter`: `T`-trial rejection filter into a target event.

## Main results

* `Cslib.Probability.MarkovChain.dist_pow_le_of_dist_step_on`,
  `Cslib.Probability.MarkovChain.dist_pow_le_of_dist_step_le`: `t`-step kernel perturbation drift.
* `Cslib.Probability.MarkovChain.IsStationary.slow`,
  `Cslib.Probability.MarkovChain.IsReversible.slow`,
  `Cslib.Probability.MarkovChain.edgeFlow_slow_of_disjoint`,
  `Cslib.Probability.MarkovChain.conductance_slow`,
  `Cslib.Probability.MarkovChain.dirichletForm_slow`,
  `Cslib.Probability.MarkovChain.spectralGap_slow`,
  `Cslib.Probability.MarkovChain.exists_coupling_slow`: invariance and linear scaling under slowing.
* `Cslib.Probability.MarkovChain.dist_dyadicRationalCoin_acceptCoin`: `(1 / 2) ^ B` TV error bound
  for `dyadicRationalCoin`.
* `Cslib.Probability.MarkovChain.metropolisRatio_of_symmetric_natWeights`: exact `ℝ≥0∞`
  symmetric-proposal Metropolis ratio identity for rational natural weights.
* `Cslib.Probability.MarkovChain.dist_rejectionFilterOption_filter_le`,
  `Cslib.Probability.MarkovChain.dist_rejectionFilter_filter_le`: rejection-filter TV bound
  (sharpening [JerrumSinclairVigoda2004], ECCC TR00-079, Section 2.2, Lemma 2, p. 5).

## References

* [M. Jerrum, A. Sinclair, and E. Vigoda, *A Polynomial-Time Approximation Algorithm for the
  Permanent of a Matrix with Nonnegative Entries*][JerrumSinclairVigoda2004], ECCC TR00-079,
  Section 2.2, Figure 1 and Lemma 2 (pp. 4--5).
* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017].
* Builds directly on `CslibFrontier.Probability.PMF.Expect` (Renfei Zhou),
  `CslibFrontier.Probability.PMF.Mix` (Matthew Doty, Vinicius de Padua, Pierre Tholoniat), and
  `CslibFrontier.Probability.StatisticalDistance.HeterogeneousProduct` (Edward Lockhart).
-/

public section

open scoped BigOperators ENNReal unitInterval Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

/-! ### Kernel-perturbation total-variation drift -/

section Perturbation

variable {S : Type*} [Fintype S]

/-- **Closed-subset kernel perturbation drift**: if `C` is closed under `P` and every `y ∈ C` has
`dist (P y) (Q y) ≤ δ`, then after `t` steps from any `x ∈ C`,
`dist ((P ^ t) x) ((Q ^ t) x) ≤ t * δ`. -/
theorem dist_pow_le_of_dist_step_on {P Q : MarkovChain S} {C : Set S}
    (hP : ∀ y ∈ C, (P y).support ⊆ C) {δ : ℝ} (hstep : ∀ y ∈ C, dist (P y) (Q y) ≤ δ) :
    ∀ (t : ℕ) {x : S}, x ∈ C → dist ((P ^ t) x) ((Q ^ t) x) ≤ (t : ℝ) * δ
  | 0, x, _ => by simp
  | t + 1, x, hx => by
    rw [pow_succ_apply', pow_succ_apply']
    have h1 : dist ((P x).bind fun y => (P ^ t) y) ((P x).bind fun y => (Q ^ t) y) ≤ (t : ℝ) * δ :=
      dist_bind_right_le_of_le (P x) (fun y => (P ^ t) y) (fun y => (Q ^ t) y) fun y hy =>
        dist_pow_le_of_dist_step_on hP hstep t (hP x hx hy)
    have h2 : dist ((P x).bind fun y => (Q ^ t) y) ((Q x).bind fun y => (Q ^ t) y) ≤ δ :=
      (dist_bind_le (P x) (Q x) (fun y => (Q ^ t) y)).trans (hstep x hx)
    calc dist ((P x).bind fun y => (P ^ t) y) ((Q x).bind fun y => (Q ^ t) y)
        ≤ dist ((P x).bind fun y => (P ^ t) y) ((P x).bind fun y => (Q ^ t) y) +
            dist ((P x).bind fun y => (Q ^ t) y) ((Q x).bind fun y => (Q ^ t) y) :=
          dist_triangle _ _ _
      _ ≤ (t : ℝ) * δ + δ := add_le_add h1 h2
      _ = ((t + 1 : ℕ) : ℝ) * δ := by
          push_cast
          ring

/-- **Global kernel perturbation drift**: if `dist (P y) (Q y) ≤ δ` for every `y`, then
`dist ((P ^ t) x) ((Q ^ t) x) ≤ t * δ` for every `t` and `x`. -/
theorem dist_pow_le_of_dist_step_le {P Q : MarkovChain S} {δ : ℝ}
    (hstep : ∀ y, dist (P y) (Q y) ≤ δ) (t : ℕ) (x : S) :
    dist ((P ^ t) x) ((Q ^ t) x) ≤ (t : ℝ) * δ :=
  dist_pow_le_of_dist_step_on (C := Set.univ) (fun _ _ => Set.subset_univ _)
    (fun y _ => hstep y) t trivial

/-- Triangle-inequality combination of `t`-step mixing of `P` with per-step perturbation `δ` on a
`P`-closed subset `C`. -/
theorem dist_pow_le_add_of_dist_step_on {P Q : MarkovChain S} {π : PMF S} {C : Set S}
    (hP : ∀ y ∈ C, (P y).support ⊆ C) {δ : ℝ} (hstep : ∀ y ∈ C, dist (P y) (Q y) ≤ δ)
    (t : ℕ) {x : S} (hx : x ∈ C) :
    dist ((Q ^ t) x) π ≤ dist ((P ^ t) x) π + (t : ℝ) * δ := by
  calc dist ((Q ^ t) x) π
      ≤ dist ((Q ^ t) x) ((P ^ t) x) + dist ((P ^ t) x) π := dist_triangle _ _ _
    _ = dist ((P ^ t) x) π + dist ((P ^ t) x) ((Q ^ t) x) := by rw [dist_comm ((Q ^ t) x), add_comm]
    _ ≤ dist ((P ^ t) x) π + (t : ℝ) * δ :=
        add_le_add le_rfl (dist_pow_le_of_dist_step_on hP hstep t hx)

end Perturbation

/-! ### Slowed Markov chains `p · P + (1 - p) · I` -/

section Slow

variable {S : Type*}

/-- The **`p`-slowed Markov chain** `p · P + (1 - p) · I` (`p ∈ [0, 1]`): with probability `p`,
take one step of `P`; with probability `1 - p`, stay at the current state. -/
noncomputable def slow (P : MarkovChain S) (p : I) : MarkovChain S where
  step x := PMF.mix p (P x) (PMF.pure x)

/-- Unfolding of `P.slow p` at state `x` as the convex mixture `PMF.mix p (P x) (PMF.pure x)`. -/
theorem slow_apply (P : MarkovChain S) (p : I) (x : S) :
    P.slow p x = PMF.mix p (P x) (PMF.pure x) := by rfl

/-- Pointwise `ℝ≥0∞` transition probability of `P.slow p`. -/
theorem slow_apply_eq (P : MarkovChain S) (p : I) (x y : S) :
    P.slow p x y = ENNReal.ofReal p * P x y + ENNReal.ofReal (1 - p) * PMF.pure x y :=
  PMF.mix_apply p (P x) (PMF.pure x) y

/-- Pointwise real-valued transition probability of `P.slow p`. -/
theorem slow_apply_toReal (P : MarkovChain S) (p : I) (x y : S) :
    (P.slow p x y).toReal = (p : ℝ) * (P x y).toReal + (1 - p) * (PMF.pure x y).toReal :=
  PMF.mix_apply_toReal p (P x) (PMF.pure x) y

/-- Slowing with `p = 0` yields the identity chain `1`. -/
@[simp, scoped grind =]
theorem slow_zero (P : MarkovChain S) : P.slow 0 = 1 := by
  ext1 x
  exact PMF.mix_zero (P x) (PMF.pure x)

/-- Slowing with `p = 1` leaves `P` unchanged. -/
@[simp, scoped grind =]
theorem slow_one (P : MarkovChain S) : P.slow 1 = P := by
  ext1 x
  exact PMF.mix_one (P x) (PMF.pure x)

/-- Slowing with `p = 1 / 2` recovers `P.lazy`. -/
theorem slow_half (P : MarkovChain S) : P.slow ⟨1 / 2, by norm_num⟩ = P.lazy := by
  ext x y
  rw [slow_apply_eq, lazy_apply_eq]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  change ENNReal.ofReal (1 / 2 : ℝ) * P x y + ENNReal.ofReal ((1 : ℝ) - 1 / 2) * PMF.pure x y = _
  rw [hsub, hhalf]

/-- Off-diagonal transition probabilities scale by `p`. -/
@[scoped grind =]
theorem slow_apply_of_ne (P : MarkovChain S) (p : I) {x y : S} (h : x ≠ y) :
    P.slow p x y = ENNReal.ofReal p * P x y := by
  rw [slow_apply_eq, PMF.pure_apply_of_ne _ _ h.symm, mul_zero, add_zero]

/-- Diagonal holding probability of `P.slow p`. -/
@[simp, scoped grind =]
theorem slow_apply_self (P : MarkovChain S) (p : I) (x : S) :
    P.slow p x x = ENNReal.ofReal p * P x x + ENNReal.ofReal (1 - p) := by
  rw [slow_apply_eq, PMF.pure_apply_self, mul_one]

/-- Slowing preserves closure of any subset `C` containing `x`. -/
theorem support_slow_subset {C : Set S} (P : MarkovChain S) (p : I) {x : S} (hx : x ∈ C)
    (hP : (P x).support ⊆ C) : (P.slow p x).support ⊆ C := by
  intro y hy
  rcases eq_or_ne x y with rfl | hxy
  · exact hx
  · rw [PMF.mem_support_iff, slow_apply_of_ne P p hxy] at hy
    exact hP ((PMF.mem_support_iff (P x) y).2 (right_ne_zero_of_mul hy))

/-- Stationarity is preserved by slowing. -/
theorem IsStationary.slow {P : MarkovChain S} {π : PMF S} (h : P.IsStationary π) (p : I) :
    (P.slow p).IsStationary π := by
  change π.bind (fun x => P.slow p x) = π
  simp_rw [slow_apply]
  rw [PMF.bind_mix, h, PMF.bind_pure, PMF.mix_self]

/-- Reversibility (detailed balance) is preserved by slowing. -/
theorem IsReversible.slow {P : MarkovChain S} {π : PMF S} (h : P.IsReversible π) (p : I) :
    (P.slow p).IsReversible π := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [slow_apply_of_ne P p hxy, slow_apply_of_ne P p hxy.symm, ← mul_assoc,
      mul_comm (π x) (ENNReal.ofReal p), mul_assoc, h x y, ← mul_assoc,
      mul_comm (ENNReal.ofReal p) (π y), mul_assoc]

/-- Slowing by `p` scales ergodic flow `Q(A, B)` between disjoint sets by `p`. -/
theorem edgeFlow_slow_of_disjoint (P : MarkovChain S) (π : PMF S) (p : I) {A B : Finset S}
    (hAB : Disjoint A B) :
    (P.slow p).edgeFlow π A B = (p : ℝ) * P.edgeFlow π A B := by
  simp only [edgeFlow_eq_sum, mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [slow_apply_of_ne P p (Finset.disjoint_iff_ne.1 hAB x hx y hy), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p.property.1]
  ring

/-- Slowing by `p` scales the conductance `Φ_*` linearly by `p`. -/
theorem conductance_slow [Fintype S] [DecidableEq S] (P : MarkovChain S) (π : PMF S) (p : I) :
    (P.slow p).conductance π = (p : ℝ) * P.conductance π := by
  rw [conductance_eq_iInf, conductance_eq_iInf]
  simp_rw [edgeFlow_slow_of_disjoint P π p disjoint_compl_right, mul_div_assoc]
  rw [Real.mul_iInf_of_nonneg p.property.1]

/-- Slowing by `p` scales the Dirichlet form linearly by `p`. -/
theorem dirichletForm_slow [Fintype S] (P : MarkovChain S) (π : PMF S) (p : I) (f : S → ℝ) :
    (P.slow p).dirichletForm π f = (p : ℝ) * P.dirichletForm π f := by
  simp only [dirichletForm_eq_sum]
  rw [show (p : ℝ) * ((1 / 2) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2) =
      (1 / 2) * ((p : ℝ) * ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (f x - f y) ^ 2) by ring]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [slow_apply_of_ne P p hxy, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.property.1]
    ring

/-- Slowing by `p` scales the spectral gap `γ` linearly by `p`. -/
theorem spectralGap_slow [Fintype S] (P : MarkovChain S) (π : PMF S) (p : I) :
    (P.slow p).spectralGap π = (p : ℝ) * P.spectralGap π := by
  rcases π.support.subsingleton_or_nontrivial with hsub | hnt
  · rw [spectralGap_eq_zero_of_support_subsingleton _ hsub,
      spectralGap_eq_zero_of_support_subsingleton _ hsub, mul_zero]
  · rcases p.property.1.eq_or_lt with hp0 | hp_pos
    · obtain ⟨⟨f, hf0, hfpos⟩⟩ := nonempty_meanZeroPos_of_support_nontrivial hnt
      have hle : (P.slow p).spectralGap π ≤ 0 := by
        have h :=
          (le_spectralGap_iff_of_support_nontrivial (P := P.slow p) hnt).1 le_rfl f hf0 hfpos
        rwa [dirichletForm_slow, ← hp0, zero_mul, zero_div] at h
      rw [← hp0, zero_mul]
      exact le_antisymm hle (spectralGap_nonneg _ _)
    · refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hp_pos, le_spectralGap_iff_of_support_nontrivial hnt]
        intro f hf0 hfpos
        have h :=
          (le_spectralGap_iff_of_support_nontrivial (P := P.slow p) hnt).1 le_rfl f hf0 hfpos
        rw [dirichletForm_slow, mul_div_assoc] at h
        exact (div_le_iff₀' hp_pos).2 h
      · rw [le_spectralGap_iff_of_support_nontrivial hnt]
        intro f hf0 hfpos
        rw [dirichletForm_slow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_spectralGap_iff_of_support_nontrivial (P := P) hnt).1 le_rfl f hf0 hfpos)
          p.property.1

/-- Slowing by `p` lifts any one-step path coupling with contraction `κ` to a coupling of
`P.slow p` with contraction `1 - p * (1 - κ)`. -/
theorem exists_coupling_slow [Fintype S] (P : MarkovChain S) (p : I) {ρ : S → S → ℝ} {κ : ℝ}
    {x y : S} (ω : PMF (S × S)) (h1 : ω.map Prod.fst = P x) (h2 : ω.map Prod.snd = P y)
    (hω : ∑ q, (ω q).toReal * ρ q.1 q.2 ≤ κ * ρ x y) :
    ∃ ω' : PMF (S × S), ω'.map Prod.fst = P.slow p x ∧ ω'.map Prod.snd = P.slow p y ∧
      ∑ q, (ω' q).toReal * ρ q.1 q.2 ≤ (1 - (p : ℝ) * (1 - κ)) * ρ x y := by
  refine ⟨PMF.mix p ω (PMF.pure (x, y)), ?_, ?_, ?_⟩
  · rw [PMF.mix_map, h1, PMF.pure_map, slow_apply]
  · rw [PMF.mix_map, h2, PMF.pure_map, slow_apply]
  · have hsum : ∑ q : S × S, (PMF.mix p ω (PMF.pure (x, y)) q).toReal * ρ q.1 q.2 =
        (p : ℝ) * (∑ q, (ω q).toReal * ρ q.1 q.2) + (1 - (p : ℝ)) * ρ x y := by
      simp_rw [PMF.mix_apply_toReal, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      congr 1
      rw [sum_pure_toReal_mul (mem_univ (x, y)) (fun q : S × S => ρ q.1 q.2)]
    rw [hsum]
    have hle := mul_le_mul_of_nonneg_left hω p.property.1
    linarith

end Slow

/-! ### Dyadic rational acceptance coin -/

section DyadicCoin

/-- A `B`-bit dyadic approximation to `acceptCoin (a / b)`: draw `r` uniformly in `Fin (2 ^ B)`
and return `true` iff `r * b < 2 ^ B * a`. -/
noncomputable def dyadicRationalCoin (B a b : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2 ^ B))).map fun r => decide (r.val * b < 2 ^ B * a)

/-- Unfolding of `dyadicRationalCoin` as a mapped uniform draw on `Fin (2 ^ B)`. -/
theorem dyadicRationalCoin_eq (B a b : ℕ) :
    dyadicRationalCoin B a b =
      (PMF.uniformOfFintype (Fin (2 ^ B))).map fun r => decide (r.val * b < 2 ^ B * a) := by
  rfl

/-- With numerator `0`, `dyadicRationalCoin` always rejects (`false`), even when `b = 0`. -/
@[simp, scoped grind =]
theorem dyadicRationalCoin_zero_left (B b : ℕ) :
    dyadicRationalCoin B 0 b = PMF.pure false := by
  simp only [dyadicRationalCoin, mul_zero, Nat.not_lt_zero, decide_false, PMF.map]
  exact PMF.bind_const _ _

/-- Whenever `0 < a` and `b ≤ a`, `dyadicRationalCoin` always accepts (`true`), including `b = 0`.
-/
@[scoped grind =]
theorem dyadicRationalCoin_of_le {B a b : ℕ} (hab : b ≤ a) (ha : 0 < a) :
    dyadicRationalCoin B a b = PMF.pure true := by
  have htrue : (fun r : Fin (2 ^ B) => decide (r.val * b < 2 ^ B * a)) = fun _ => true := by
    funext r
    refine decide_eq_true ?_
    calc r.val * b ≤ r.val * a := Nat.mul_le_mul_left r.val hab
      _ < 2 ^ B * a := Nat.mul_lt_mul_of_pos_right r.isLt ha
  rw [dyadicRationalCoin, htrue, PMF.map]
  exact PMF.bind_const _ _

/-- With positive numerator and zero denominator, `dyadicRationalCoin` always accepts (`true`). -/
@[simp, scoped grind =]
theorem dyadicRationalCoin_zero_right_of_pos (B : ℕ) {a : ℕ} (ha : 0 < a) :
    dyadicRationalCoin B a 0 = PMF.pure true :=
  dyadicRationalCoin_of_le (Nat.zero_le a) ha

/-- Exact acceptance probability of `dyadicRationalCoin B a b` for `a < b`:
`⌈2 ^ B * a / b⌉ / 2 ^ B = ((2 ^ B * a + b - 1) / b) / 2 ^ B`. -/
theorem dyadicRationalCoin_true_of_lt {B a b : ℕ} (hab : a < b) :
    dyadicRationalCoin B a b true = (((2 ^ B * a + b - 1) / b : ℕ) : ℝ≥0∞) / (2 ^ B : ℕ) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by omega)
  have hpred : (fun r : Fin (2 ^ B) => decide (r.val * b < 2 ^ B * a)) =
      fun r : Fin (2 ^ B) => decide (r.val < (2 ^ B * a + b - 1) / b) := by
    funext r
    refine decide_eq_decide.mpr ?_
    have hdiv : r.val < (2 ^ B * a + b - 1) / b ↔ (r.val + 1) * b ≤ 2 ^ B * a + b - 1 := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hb]
    rw [hdiv, Nat.add_one_mul]
    omega
  have hm_le : (2 ^ B * a + b - 1) / b ≤ 2 ^ B := by
    rw [Nat.div_le_iff_le_mul_add_pred hb]
    have hpow : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have hmul : 2 ^ B * a + 2 ^ B ≤ 2 ^ B * b := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hab)
    have hcomm : 2 ^ B * b = b * 2 ^ B := Nat.mul_comm _ _
    omega
  rw [dyadicRationalCoin, hpred, uniformFin_decide_lt, Nat.min_eq_right hm_le]

/-- **Dyadic coin accuracy**: `dyadicRationalCoin B a b` approximates `acceptCoin (a / b)` within
total-variation distance `(1 / 2) ^ B` for all natural `a, b` (including `b = 0` and `b ≤ a`). -/
theorem dist_dyadicRationalCoin_acceptCoin (B a b : ℕ) :
    dist (dyadicRationalCoin B a b) (acceptCoin ((a : ℝ≥0∞) / b)) ≤ (1 / 2 : ℝ) ^ B := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have heq : acceptCoin ((0 : ℕ) / (b : ℝ≥0∞)) = PMF.pure false := by
      ext x
      cases x <;> simp [PMF.pure_apply]
    rw [dyadicRationalCoin_zero_left, heq, dist_self]
    positivity
  · rcases le_or_gt b a with hba | hab
    · have h1 : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) / b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · rw [Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr ha.ne')]
          exact le_top
        · rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr hb.ne'))
            (.inl (ENNReal.natCast_ne_top b)), one_mul]
          exact_mod_cast hba
      have heq : acceptCoin ((a : ℝ≥0∞) / b) = PMF.pure true := by
        ext x
        cases x <;> simp [PMF.pure_apply, min_eq_right h1]
      rw [dyadicRationalCoin_of_le hba ha, heq, dist_self]
      positivity
    · have hb : 0 < b := lt_trans ha hab
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
      have hlt : (a : ℝ≥0∞) / b ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (.inl (Nat.cast_ne_zero.mpr hb.ne'))
          (.inl (ENNReal.natCast_ne_top b)), one_mul]
        exact_mod_cast hab.le
      rw [PMF.dist_bool, dyadicRationalCoin_true_of_lt hab, acceptCoin_true,
        min_eq_left hlt, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
      set m : ℕ := (2 ^ B * a + b - 1) / b
      have hmul_lo : 2 ^ B * a ≤ m * b := by
        have hdm : b * m + (2 ^ B * a + b - 1) % b = 2 ^ B * a + b - 1 :=
          Nat.div_add_mod (2 ^ B * a + b - 1) b
        have hmod : (2 ^ B * a + b - 1) % b < b := Nat.mod_lt (2 ^ B * a + b - 1) hb
        have hcomm : m * b = b * m := Nat.mul_comm _ _
        omega
      have hmul_hi : m * b < 2 ^ B * a + b := by
        have hle : m * b ≤ 2 ^ B * a + b - 1 := Nat.div_mul_le_self (2 ^ B * a + b - 1) b
        omega
      have hlo_r : (a : ℝ) / b ≤ (m : ℝ) / (2 : ℝ) ^ B := by
        rw [div_le_div_iff₀ hb_pos hpow_pos]
        exact_mod_cast (by linarith : a * 2 ^ B ≤ m * b)
      have hhi_r : (m : ℝ) / (2 : ℝ) ^ B ≤ (a : ℝ) / b + (1 / 2 : ℝ) ^ B := by
        rw [one_div_pow, div_le_iff₀ hpow_pos, add_mul,
          one_div_mul_cancel hpow_pos.ne']
        have hmb : (m : ℝ) * b ≤ (2 : ℝ) ^ B * a + b := by exact_mod_cast hmul_hi.le
        have hid : ((a : ℝ) / b * (2 : ℝ) ^ B + 1) * b = (2 : ℝ) ^ B * a + b := by
          field_simp
        nlinarith
      rw [abs_of_nonneg (sub_nonneg.mpr hlo_r)]
      linarith

/-- Exact `ℝ≥0∞` arithmetic identity for symmetric-proposal Metropolis ratios at states `x, y`
whose target weights satisfy `π x = c * (wx / dx)` and `π y = c * (wy / dy)` with `dx, dy ≠ 0`,
valid even when `wx = 0` or `wy = 0`. -/
theorem metropolisRatio_of_symmetric_natWeights {State : Type*} (Ψ : MarkovChain State)
    (π : PMF State) {x y : State} {wx dx wy dy : ℕ} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hπx : π x = c * ((wx : ℝ≥0∞) / dx)) (hπy : π y = c * ((wy : ℝ≥0∞) / dy))
    (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hΨ : Ψ x y = Ψ y x) (hΨ0 : Ψ x y ≠ 0) :
    metropolisRatio Ψ π x y =
      ((wy * dx : ℕ) : ℝ≥0∞) / ((wx * dy : ℕ) : ℝ≥0∞) := by
  by_cases hc_top : c = ⊤
  · have hzero : ∀ {z : State} {w d : ℕ}, π z = c * ((w : ℝ≥0∞) / d) → w = 0 :=
      fun {z w d} hπz => by
        by_contra hw
        have hfrac : (w : ℝ≥0∞) / d ≠ 0 := by
          simp [ENNReal.div_eq_zero_iff, hw, ENNReal.natCast_ne_top]
        exact PMF.apply_ne_top π z (by rw [hπz, hc_top, ENNReal.top_mul hfrac])
    rw [metropolisRatio_of_symm Ψ π hΨ hΨ0, hπy, hπx, hzero hπx, hzero hπy]
    simp
  · rw [metropolisRatio_of_symm Ψ π hΨ hΨ0, hπy, hπx,
      ENNReal.mul_div_mul_left _ _ hc0 hc_top]
    have hdx0 : (dx : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hdx
    have hdy0 : (dy : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hdy
    have hdx_top : (dx : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hdy_top : (dy : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Nat.cast_mul, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hdx_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hdx0)),
      inv_inv, ENNReal.mul_inv (Or.inr hdy_top) (Or.inr hdy0)]
    ring

end DyadicCoin

/-! ### Abstract rejection filtering (JSV04 ECCC TR00-079, Section 2.2, Lemma 2) -/

section RejectionFilter

variable {S : Type*}

/-- Run up to `T` independent draws from `μ`, returning `some x` on the first draw in `A` and
`none` if all `T` draws miss `A`. -/
noncomputable def rejectionFilterOption (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)] :
    ℕ → PMF (Option S)
  | 0 => PMF.pure none
  | T + 1 => μ.bind fun x => if x ∈ A then PMF.pure (some x) else rejectionFilterOption μ A T

/-- Zero rejection trials return `none`. -/
@[simp, scoped grind =]
theorem rejectionFilterOption_zero (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)] :
    rejectionFilterOption μ A 0 = PMF.pure none := by rfl

/-- Recursive unfolding of `rejectionFilterOption` for `T + 1` trials. -/
theorem rejectionFilterOption_succ (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)] (T : ℕ) :
    rejectionFilterOption μ A (T + 1) =
      μ.bind fun x => if x ∈ A then PMF.pure (some x) else rejectionFilterOption μ A T := by rfl

/-- All `T` trials fail with probability `(μ(Aᶜ)) ^ T`. -/
theorem rejectionFilterOption_none (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)] (T : ℕ) :
    rejectionFilterOption μ A T none = μ.toOuterMeasure Aᶜ ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [rejectionFilterOption_succ, PMF.bind_apply, pow_succ', ← ih, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]

/-- `rejectionFilterOption` never returns `some x` with `x ∉ A`. -/
theorem rejectionFilterOption_some_of_notMem (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)]
    (T : ℕ) {x : S} (hx : x ∉ A) : rejectionFilterOption μ A T (some x) = 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [rejectionFilterOption_succ, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun y => ?_
    by_cases hy : y ∈ A
    · have hne : x ≠ y := fun h => hx (h ▸ hy)
      simp [hy, hne]
    · simp [hy, ih]

/-- For every `x ∈ A`, `rejectionFilterOption μ A T` assigns mass
`(1 - μ(Aᶜ) ^ T) * (μ.filter A hμ) x` to `some x`. -/
theorem rejectionFilterOption_some_eq_conditioned (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)]
    (hμ : ∃ x ∈ A, x ∈ μ.support) (T : ℕ) (x : S) :
    rejectionFilterOption μ A T (some x) =
      (1 - μ.toOuterMeasure Aᶜ ^ T) * (μ.filter A hμ) x := by
  classical
  induction T with
  | zero => simp
  | succ T ih =>
    have hA_ne : μ.toOuterMeasure A ≠ 0 := by
      obtain ⟨a, ha, hsupp⟩ := hμ
      rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
      exact ⟨a, hsupp, ha⟩
    have hA_top : μ.toOuterMeasure A ≠ ⊤ := PMF.toOuterMeasure_ne_top μ A
    have hAc_le : μ.toOuterMeasure Aᶜ ≤ 1 := PMF.toOuterMeasure_le_one μ Aᶜ
    have hsum1 : μ.toOuterMeasure A + μ.toOuterMeasure Aᶜ = 1 :=
      PMF.toOuterMeasure_add_compl_ennreal μ A
    have hrec : 1 - μ.toOuterMeasure Aᶜ ^ (T + 1) =
        μ.toOuterMeasure A + μ.toOuterMeasure Aᶜ * (1 - μ.toOuterMeasure Aᶜ ^ T) := by
      have hpow_le : μ.toOuterMeasure Aᶜ ^ T ≤ 1 := pow_le_one hAc_le T
      have hpow_succ_le : μ.toOuterMeasure Aᶜ ^ (T + 1) ≤ μ.toOuterMeasure Aᶜ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right zero_le hpow_le
      have hmul : μ.toOuterMeasure Aᶜ * (1 - μ.toOuterMeasure Aᶜ ^ T) =
          μ.toOuterMeasure Aᶜ - μ.toOuterMeasure Aᶜ ^ (T + 1) := by
        rw [ENNReal.mul_sub (fun _ _ => PMF.toOuterMeasure_ne_top μ Aᶜ), mul_one, pow_succ']
      have hne : μ.toOuterMeasure Aᶜ ^ (T + 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (PMF.toOuterMeasure_ne_top μ Aᶜ) hpow_succ_le
      calc 1 - μ.toOuterMeasure Aᶜ ^ (T + 1)
          = (μ.toOuterMeasure A + μ.toOuterMeasure Aᶜ) - μ.toOuterMeasure Aᶜ ^ (T + 1) := by
              rw [hsum1]
        _ = (μ.toOuterMeasure A + (μ.toOuterMeasure Aᶜ - μ.toOuterMeasure Aᶜ ^ (T + 1)) +
              μ.toOuterMeasure Aᶜ ^ (T + 1)) - μ.toOuterMeasure Aᶜ ^ (T + 1) := by
              rw [add_assoc, tsub_add_cancel_of_le hpow_succ_le]
        _ = μ.toOuterMeasure A + (μ.toOuterMeasure Aᶜ - μ.toOuterMeasure Aᶜ ^ (T + 1)) :=
              ENNReal.add_sub_cancel_right hne
        _ = μ.toOuterMeasure A + μ.toOuterMeasure Aᶜ * (1 - μ.toOuterMeasure Aᶜ ^ T) := by
              rw [hmul]
    rw [rejectionFilterOption_succ, PMF.bind_apply, hrec, add_mul]
    have hstep (y : S) :
        μ y * (if y ∈ A then PMF.pure (some y) else rejectionFilterOption μ A T) (some x) =
          (if y = x then (if x ∈ A then μ x else 0) else 0) +
            Aᶜ.indicator μ y * ((1 - μ.toOuterMeasure Aᶜ ^ T) * (μ.filter A hμ) x) := by
      rcases eq_or_ne y x with rfl | hyx
      · by_cases hx : y ∈ A <;> simp [hx, ih]
      · by_cases hy : y ∈ A <;> simp [hy, hyx, hyx.symm, ih]
    simp_rw [hstep]
    rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, mul_assoc]
    congr 1
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← mul_assoc, mul_comm (μ.toOuterMeasure A),
      mul_assoc, ENNReal.mul_inv_cancel hA_ne hA_top, mul_one]
    by_cases hx : x ∈ A <;> simp [hx]

/-- Rejection filter with a fallback value when all `T` trials miss `A`. -/
noncomputable def rejectionFilter (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)]
    (fallback : S) (T : ℕ) : PMF S :=
  (rejectionFilterOption μ A T).map fun o => o.getD fallback

/-- Unfolding of `rejectionFilter` as mapping `Option.getD fallback` over
`rejectionFilterOption`. -/
theorem rejectionFilter_eq (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)]
    (fallback : S) (T : ℕ) :
    rejectionFilter μ A fallback T =
      (rejectionFilterOption μ A T).map fun o => o.getD fallback := by rfl

/-- Zero trials of `rejectionFilter` return `fallback`. -/
@[simp, scoped grind =]
theorem rejectionFilter_zero (μ : PMF S) (A : Set S) [DecidablePred (· ∈ A)] (fallback : S) :
    rejectionFilter μ A fallback 0 = PMF.pure fallback := by
  simp [rejectionFilter_eq]

/-- **Rejection-filter TV bound (`Option` form)** (sharpening [JerrumSinclairVigoda2004],
ECCC TR00-079, Section 2.2, Lemma 2, p. 5, from `2 * δ / p₀` to `δ / p₀` via
`Cslib.Probability.PMF.dist_filter_le`): `T` independent trials from `μ` within `δ` of `ν`
returning the first hit in `A` (where `ν(A) ≥ p₀ > 0`) lie within
`δ / p₀ + exp (-((p₀ - δ) * T))` of `(ν.filter A hν).map some`. -/
theorem dist_rejectionFilterOption_filter_le [Fintype S] (μ ν : PMF S) (A : Set S)
    [DecidablePred (· ∈ A)] (hν : ∃ x ∈ A, x ∈ ν.support) {p₀ δ : ℝ} (hp₀ : 0 < p₀)
    (hA : p₀ ≤ (ν.toOuterMeasure A).toReal) (hδ : dist μ ν ≤ δ) (T : ℕ) :
    dist (rejectionFilterOption μ A T) ((ν.filter A hν).map some) ≤
      δ / p₀ + Real.exp (-((p₀ - δ) * T)) := by
  by_cases hsmall : δ < p₀
  · have hμ_mass : p₀ - δ ≤ (μ.toOuterMeasure A).toReal := by
      have hclose := closeTo_of_dist_le_ofReal hδ
      have hgap := (le_abs_self _).trans (hclose.symm.abs_toReal_sub_le (dist_nonneg.trans hδ) A)
      linarith
    have hμ_pos : 0 < (μ.toOuterMeasure A).toReal := lt_of_lt_of_le (sub_pos.2 hsmall) hμ_mass
    have hμ : ∃ x ∈ A, x ∈ μ.support := (PMF.toOuterMeasure_toReal_pos_iff μ A).1 hμ_pos
    have hstep1 : dist (rejectionFilterOption μ A T) ((μ.filter A hμ).map some) ≤
        Real.exp (-((p₀ - δ) * T)) := by
      have hcl : CloseTo (rejectionFilterOption μ A T) ((μ.filter A hμ).map some)
          (μ.toOuterMeasure Aᶜ ^ T) := by
        refine CloseTo.of_one_sub_mul_le fun o => ?_
        cases o with
        | none =>
          simp [PMF.map_apply]
        | some x =>
          rw [PMF.map_apply_of_injective _ (Option.some_injective S),
            rejectionFilterOption_some_eq_conditioned μ A hμ T x]
      have hdist_le : dist (rejectionFilterOption μ A T) ((μ.filter A hμ).map some) ≤
          (μ.toOuterMeasure Aᶜ).toReal ^ T := by
        rw [← closeTo_ofReal_iff_dist_le (pow_nonneg ENNReal.toReal_nonneg T),
          ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top μ Aᶜ)]
        exact hcl
      have hcompl : (μ.toOuterMeasure Aᶜ).toReal = 1 - (μ.toOuterMeasure A).toReal := by
        linarith [PMF.toOuterMeasure_toReal_add_compl μ A]
      have hexp1 : (μ.toOuterMeasure Aᶜ).toReal ≤ Real.exp (-(p₀ - δ)) := by
        rw [hcompl]
        exact (show 1 - (μ.toOuterMeasure A).toReal ≤ -(p₀ - δ) + 1 by linarith).trans
          (Real.add_one_le_exp _)
      calc dist (rejectionFilterOption μ A T) ((μ.filter A hμ).map some)
          ≤ (μ.toOuterMeasure Aᶜ).toReal ^ T := hdist_le
        _ ≤ Real.exp (-(p₀ - δ)) ^ T := pow_le_pow_left₀ ENNReal.toReal_nonneg hexp1 T
        _ = Real.exp (-((p₀ - δ) * T)) := by
            rw [← Real.exp_natCast_mul]
            ring_nf
    have hstep2 : dist ((μ.filter A hμ).map some) ((ν.filter A hν).map some) ≤ δ / p₀ := by
      calc dist ((μ.filter A hμ).map some) ((ν.filter A hν).map some)
          ≤ dist (μ.filter A hμ) (ν.filter A hν) := dist_map_le _ _ some
        _ ≤ dist μ ν / (ν.toOuterMeasure A).toReal := PMF.dist_filter_le μ ν A hμ hν
        _ ≤ δ / p₀ := div_le_div₀ (dist_nonneg.trans hδ) hδ hp₀ hA
    calc dist (rejectionFilterOption μ A T) ((ν.filter A hν).map some)
        ≤ dist (rejectionFilterOption μ A T) ((μ.filter A hμ).map some) +
            dist ((μ.filter A hμ).map some) ((ν.filter A hν).map some) := dist_triangle _ _ _
      _ ≤ Real.exp (-((p₀ - δ) * T)) + δ / p₀ := add_le_add hstep1 hstep2
      _ = δ / p₀ + Real.exp (-((p₀ - δ) * T)) := add_comm _ _
  · have hge : 1 ≤ δ / p₀ := (le_div_iff₀ hp₀).2 (by linarith [not_lt.1 hsmall])
    have hexp : 0 < Real.exp (-((p₀ - δ) * T)) := Real.exp_pos _
    linarith [dist_le_one (rejectionFilterOption μ A T) ((ν.filter A hν).map some)]

/-- **Rejection-filter TV bound (fallback form)** (sharpening [JerrumSinclairVigoda2004],
ECCC TR00-079, Section 2.2, Figure 1 and Lemma 2, pp. 4--5, from `2 * δ / p₀` to `δ / p₀`): `T`
independent draws from `μ` returning the first hit in `A` (or `fallback` if all `T` miss) lie
within `δ / p₀ + exp (-((p₀ - δ) * T))` of `ν.filter A hν`. -/
theorem dist_rejectionFilter_filter_le [Fintype S] (μ ν : PMF S) (A : Set S)
    [DecidablePred (· ∈ A)] (hν : ∃ x ∈ A, x ∈ ν.support) (fallback : S) {p₀ δ : ℝ}
    (hp₀ : 0 < p₀) (hA : p₀ ≤ (ν.toOuterMeasure A).toReal) (hδ : dist μ ν ≤ δ) (T : ℕ) :
    dist (rejectionFilter μ A fallback T) (ν.filter A hν) ≤
      δ / p₀ + Real.exp (-((p₀ - δ) * T)) := by
  have hmap : ((ν.filter A hν).map some).map (fun o : Option S => o.getD fallback) =
      ν.filter A hν := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  calc dist (rejectionFilter μ A fallback T) (ν.filter A hν)
      = dist ((rejectionFilterOption μ A T).map fun o => o.getD fallback)
          (((ν.filter A hν).map some).map fun o => o.getD fallback) := by
        rw [rejectionFilter_eq, hmap]
    _ ≤ dist (rejectionFilterOption μ A T) ((ν.filter A hν).map some) := dist_map_le _ _ _
    _ ≤ δ / p₀ + Real.exp (-((p₀ - δ) * T)) :=
        dist_rejectionFilterOption_filter_le μ ν A hν hp₀ hA hδ T

end RejectionFilter

/-! ### Boundary and non-vacuity witnesses -/

/-- Degenerate `p = 0` slowing produces the identity chain with zero conductance and spectral
gap. -/
private example (P : MarkovChain Bool) (π : PMF Bool) :
    P.slow 0 = 1 ∧ (P.slow 0).conductance π = 0 ∧ (P.slow 0).spectralGap π = 0 := by
  refine ⟨slow_zero P, ?_, ?_⟩
  · rw [conductance_slow]
    simp
  · rw [spectralGap_slow]
    simp

/-- Boundary witnesses for `dyadicRationalCoin`: zero denominator, `a ≥ b`, and non-trivial
`0 < a < b` accuracy bound strictly below `1`. -/
private example :
    dyadicRationalCoin 2 0 0 = PMF.pure false ∧
    dyadicRationalCoin 2 3 0 = PMF.pure true ∧
    dyadicRationalCoin 2 5 3 = PMF.pure true ∧
    dist (dyadicRationalCoin 2 1 3) (acceptCoin ((1 : ℝ≥0∞) / 3)) ≤ (1 / 2 : ℝ) ^ 2 ∧
    ((1 / 2 : ℝ) ^ 2) < 1 := by
  refine ⟨dyadicRationalCoin_zero_left 2 0, dyadicRationalCoin_zero_right_of_pos 2 (by omega),
    dyadicRationalCoin_of_le (by omega) (by omega),
    by simpa using dist_dyadicRationalCoin_acceptCoin 2 1 3, by norm_num⟩

/-- Non-vacuity witness for Lemma 2: at `p₀ = 1 / 2`, `δ = 1 / 16`, `T = 4`, the rejection-filter
bound is strictly below `1`. -/
private example :
    (1 / 16 : ℝ) / (1 / 2) + Real.exp (-((1 / 2 - 1 / 16) * (4 : ℕ))) < 1 := by
  have hexp : Real.exp (-(7 / 4 : ℝ)) < 3 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (7 / 4 : ℝ)]
  norm_num at hexp ⊢
  linarith

end Cslib.Probability.MarkovChain
