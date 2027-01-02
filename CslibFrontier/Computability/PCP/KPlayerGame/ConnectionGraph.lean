/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.KPlayerGame.Basic
public import CslibFrontier.Computability.PCP.KPlayerGame.Bridges
public import CslibFrontier.Probability.MarkovChain.CanonicalPaths
public import CslibFrontier.Probability.MarkovChain.Spectral
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.Product.VarianceTensorization
import CslibFrontier.Tactic.ENNRealToReal

/-!
# The `(k - 1)`-connection graph and spectral gap of a multiplayer game

For a finite `k`-player game `G : KPlayerGame P Q A`, the **`(k - 1)`-connection Markov chain**
`KPlayerGame.connectionChain G` ([Dinur, Harsha, Venkat, and Yuen, Section 1.2, Definition 2,
p. 5][DinurHarshaVenkatYuen2017]) chooses a uniformly random player `t : P` and resamples `x t`
from `G.questions` conditioned on the other `|P| - 1` coordinates `x_{-t}` (`resampleCoord`).
It is reversible with stationary law `G.questions` and spectral gap
`connectionSpectralGap G := G.connectionChain.spectralGap G.questions`.

## Convention and errata notes (`DinurHarshaVenkatYuen2017`)

* **Laplacian normalization (Section 1.2, Definition 4 and eq. (1), p. 6):**
  `MarkovChain.spectralGap` uses the `1 / 2` factor in the Dirichlet form
  `𝓔(f) = (1 / 2) ∑ ρ(x, y) (f x - f y)^2`, matching Definition 4 and Appendix A.1 (`1 / k`);
  printed eq. (1) on p. 6 omits `1 / 2`.
* **Anchored spectral gap (Appendix A.2, Lemma 15, pp. 16-18):** The paper prints `8k / α^k` on
  p. 16 (later `α^k / (8k)`), omits `1 / k` in edge capacity, and uses `4k (l + 1) (1 - α)^l ≤ 8k`
  for `α < 1 / 2` (which fails for small `α`). Star canonical paths through `fun _ => none` yield
  `α ^ |P| / (2 * |P|^2) ≤ (G.anchored α).connectionSpectralGap` for all `α < 1`.
* **Connected spectral gap (Appendix A.3, p. 18):** The claim `λ(H) ≥ ρ_min` fails on path graphs
  (`ρ_min = Θ(1 / m)` vs `λ = Θ(1 / m^2)`). Simple canonical paths yield
  `ρ_min / |supp(G.questions)| ≤ G.connectionSpectralGap` (and `(|P| * |supp|^3)⁻¹` when uniform).

## Main definitions

* `Cslib.PCP.KPlayerGame.resampleCoord`, `connectionChain`, `connectionSpectralGap`, `IsConnected`.

## Main results

* `isReversible_connectionChain`, `isStationary_connectionChain`, `connectionSpectralGap_nonneg`,
  `connectionSpectralGap_le_one`, `dirichletForm_of_isFreeGame`.
* `connectionSpectralGap_eq_one_div_card_of_isFreeGame`: exact gap `1 / |P|` for free games.
* `pow_div_two_mul_sq_le_connectionSpectralGap_anchored`: `α ^ |P| / (2 * |P|^2)` for anchored
  games (`α < 1`).
* `div_support_ncard_le_connectionSpectralGap_of_isConnected`,
  `inv_card_mul_support_ncard_cube_le_connectionSpectralGap_of_uniform`,
  `HasCompleteSupport.isConnected`: canonical-paths bounds for connected and complete-support games.
* `connectionSpectralGap_ghzGame`, `not_isConnected_ghzGame`: the 3-player GHZ game is disconnected
  with spectral gap `0` ([DinurHarshaVenkatYuen2017, Section 1.2, p. 8]).

## References

* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer parallel repetition for expanding
  games*][DinurHarshaVenkatYuen2017]
* Builds on discrete probability and Markov chain infrastructure in `CslibFrontier.Probability.*`
  authored by Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Davide Paglieri, Edward Lockhart,
  Christian Reitwiessner, Renfei Zhou, and Samuel Schlesinger.
-/

public section

namespace Cslib.PCP.KPlayerGame

open Finset
open scoped BigOperators ENNReal unitInterval

universe u v w

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-! ### Single-coordinate conditional resampling and the `(k - 1)`-connection chain -/

/-- Resample player `t`'s question from `G.questions` conditioned on the other `|P| - 1`
coordinates `fun i : {i // i ≠ t} => x i.val`. -/
noncomputable def resampleCoord (G : KPlayerGame P Q A) (t : P) (x : ∀ i : P, Q i) :
    PMF (∀ i : P, Q i) :=
  Probability.PMF.conditionalSnd
    (G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q))
    (fun i : {i // i ≠ t} => x i.val)

/-- Unfolding equation for `KPlayerGame.resampleCoord`. -/
@[scoped grind =]
theorem resampleCoord_eq (G : KPlayerGame P Q A) (t : P) (x : ∀ i : P, Q i) :
    G.resampleCoord t x =
      Probability.PMF.conditionalSnd
        (G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q))
        (fun i : {i // i ≠ t} => x i.val) := by
  rw [resampleCoord]

/-- Pointwise transition formula for `KPlayerGame.resampleCoord` from a supported question tuple. -/
theorem resampleCoord_apply_of_mem_support (G : KPlayerGame P Q A) (t : P) {x : ∀ i : P, Q i}
    (hx : x ∈ G.questions.support) (y : ∀ i : P, Q i) :
    G.resampleCoord t x y =
      open scoped Classical in
      if (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val then
        G.questions y /
          (G.questions.map fun q (i : {i // i ≠ t}) => q i.val) (fun i => x i.val)
      else 0 := by
  classical
  let J := G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q)
  have hfst : J.map Prod.fst = G.questions.map fun q (i : {i // i ≠ t}) => q i.val := by
    simp only [J, PMF.map_comp]
    rfl
  have hsupp : (fun i : {i // i ≠ t} => x i.val) ∈ (J.map Prod.fst).support := by
    rw [hfst, PMF.support_map]
    exact ⟨x, hx, rfl⟩
  have hJ : J (fun i => x i.val, y) =
      if (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val then
        G.questions y
      else 0 := by
    rw [show J = _ from rfl, PMF.map_apply, tsum_eq_single y fun q hq => by simp [Ne.symm hq]]
    by_cases h : (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val
    · simp [h]
    · simp [h, Ne.symm h]
  rw [resampleCoord, Probability.PMF.conditionalSnd_apply J _ hsupp y, hfst, hJ]
  split_ifs <;> simp

/-- `resampleCoord t` can only move from a supported tuple `x` to tuples agreeing with `x` outside
coordinate `t`. -/
theorem resampleCoord_apply_eq_zero_of_ne (G : KPlayerGame P Q A) (t : P) {x y : ∀ i : P, Q i}
    (hx : x ∈ G.questions.support) {i : P} (hit : i ≠ t) (hxy : y i ≠ x i) :
    G.resampleCoord t x y = 0 := by
  classical
  rw [G.resampleCoord_apply_of_mem_support t hx y]
  exact ite_eq_right fun h => hxy (congrFun h ⟨i, hit⟩)

/-- Detailed balance for single-coordinate resampling with respect to `G.questions`. -/
theorem questions_mul_resampleCoord_comm (G : KPlayerGame P Q A) (t : P) (x y : ∀ i : P, Q i) :
    G.questions x * G.resampleCoord t x y = G.questions y * G.resampleCoord t y x := by
  classical
  by_cases hx : x ∈ G.questions.support
  · by_cases hy : y ∈ G.questions.support
    · rw [G.resampleCoord_apply_of_mem_support t hx y, G.resampleCoord_apply_of_mem_support t hy x]
      by_cases h : (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val
      · rw [ite_eq_left h, ite_eq_left h.symm, ← mul_div_assoc, ← mul_div_assoc,
          mul_comm (G.questions x), h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
    · have hy0 : G.questions y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hy
      rw [G.resampleCoord_apply_of_mem_support t hx y, hy0, ENNReal.zero_div, ite_self, mul_zero,
        zero_mul]
  · have hx0 : G.questions x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
    by_cases hy : y ∈ G.questions.support
    · rw [G.resampleCoord_apply_of_mem_support t hy x, hx0, ENNReal.zero_div, ite_self, mul_zero,
        zero_mul]
    · have hy0 : G.questions y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hy
      rw [hx0, hy0, zero_mul, zero_mul]

/-- Resampling a single coordinate `t` from `G.questions` preserves `G.questions`. -/
theorem questions_bind_resampleCoord (G : KPlayerGame P Q A) (t : P) :
    G.questions.bind (G.resampleCoord t) = G.questions := by
  ext y
  rw [PMF.bind_apply]
  calc ∑' x, G.questions x * G.resampleCoord t x y
      = ∑' x, G.questions y * G.resampleCoord t y x :=
        tsum_congr fun x => G.questions_mul_resampleCoord_comm t x y
    _ = G.questions y := by rw [ENNReal.tsum_mul_left, (G.resampleCoord t y).tsum_coe, mul_one]

/-- The **`(k - 1)`-connection Markov chain** of `G` ([Dinur, Harsha, Venkat, and Yuen,
Section 1.2, Definition 2, p. 5][DinurHarshaVenkatYuen2017]): choose a uniformly random player
`t : P` and resample coordinate `t` from `G.questions` conditioned on the remaining coordinates. -/
noncomputable def connectionChain [Fintype P] [Nonempty P] (G : KPlayerGame P Q A) :
    Probability.MarkovChain (∀ i : P, Q i) where
  step x := (Probability.PMF.uniformOfFintype P).bind fun t => G.resampleCoord t x

/-- Unfolding equation for one step of `KPlayerGame.connectionChain`. -/
@[scoped grind =]
theorem connectionChain_apply [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    (x : ∀ i : P, Q i) :
    G.connectionChain x = (Probability.PMF.uniformOfFintype P).bind fun t => G.resampleCoord t x :=
  by rw [connectionChain]

/-- Pointwise transition probability of `KPlayerGame.connectionChain`. -/
theorem connectionChain_apply_apply [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    (x y : ∀ i : P, Q i) :
    G.connectionChain x y = (Fintype.card P : ℝ≥0∞)⁻¹ * ∑ t : P, G.resampleCoord t x y := by
  rw [connectionChain_apply, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [Probability.PMF.uniformOfFintype_apply]

/-- Real-valued edge weight of `KPlayerGame.connectionChain` as the uniform average over players. -/
theorem connectionWeight_eq_sum [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    (x y : ∀ i : P, Q i) :
    (G.questions x).toReal * (G.connectionChain x y).toReal =
      (Fintype.card P : ℝ)⁻¹ *
        ∑ t : P, (G.questions x).toReal * (G.resampleCoord t x y).toReal := by
  rw [connectionChain_apply_apply]
  ennreal_to_real
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The `(k - 1)`-connection Markov chain is reversible with respect to `G.questions`
([DinurHarshaVenkatYuen2017, Section 1.2, p. 5]). -/
theorem isReversible_connectionChain [Fintype P] [Nonempty P] (G : KPlayerGame P Q A) :
    G.connectionChain.IsReversible G.questions := by
  intro x y
  rw [connectionChain_apply_apply, connectionChain_apply_apply,
    mul_left_comm (G.questions x), mul_left_comm (G.questions y)]
  refine congrArg ((Fintype.card P : ℝ≥0∞)⁻¹ * ·) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => G.questions_mul_resampleCoord_comm t x y

/-- `G.questions` is a stationary distribution of `KPlayerGame.connectionChain`. -/
theorem isStationary_connectionChain [Fintype P] [Nonempty P] (G : KPlayerGame P Q A) :
    G.connectionChain.IsStationary G.questions :=
  G.isReversible_connectionChain.isStationary

/-- Any two tuples differing in two distinct coordinates have zero edge weight in
`KPlayerGame.connectionChain` ([DinurHarshaVenkatYuen2017, Definition 2, p. 5]). -/
theorem connectionWeight_eq_zero_of_two_ne [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    {x y : ∀ i : P, Q i} {i j : P} (hij : i ≠ j) (hi : y i ≠ x i) (hj : y j ≠ x j) :
    (G.questions x).toReal * (G.connectionChain x y).toReal = 0 := by
  by_cases hx : x ∈ G.questions.support
  · rw [connectionWeight_eq_sum]
    have hzero : ∀ t : P, (G.questions x).toReal * (G.resampleCoord t x y).toReal = 0 := fun t => by
      by_cases hti : t = i
      · subst hti
        rw [G.resampleCoord_apply_eq_zero_of_ne t hx hij.symm hj, ENNReal.toReal_zero, mul_zero]
      · rw [G.resampleCoord_apply_eq_zero_of_ne t hx (Ne.symm hti) hi, ENNReal.toReal_zero,
          mul_zero]
    simp [hzero]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

/-- Off-diagonal edge-weight formula for `KPlayerGame.connectionChain`: when `x` and `y` differ only
at player `t`, only coordinate `t` contributes
([DinurHarshaVenkatYuen2017, Definition 2, p. 5]). -/
theorem connectionWeight_eq_of_unique_ne [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    {x y : ∀ i : P, Q i} {t : P} (hxt : y t ≠ x t) :
    (G.questions x).toReal * (G.connectionChain x y).toReal =
      (Fintype.card P : ℝ)⁻¹ * ((G.questions x).toReal * (G.resampleCoord t x y).toReal) := by
  by_cases hx : x ∈ G.questions.support
  · rw [connectionWeight_eq_sum, Finset.sum_eq_single t]
    · intro s _ hst
      rw [G.resampleCoord_apply_eq_zero_of_ne s hx (Ne.symm hst) hxt, ENNReal.toReal_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ t) h
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]

/-- Every positive-weight edge `(x, y)` of `connectionChain` has edge weight at least
`(G.questions x).toReal * (G.questions y).toReal / |P|`. -/
theorem mul_div_card_le_connectionWeight_of_pos [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    {x y : ∀ i : P, Q i} (hpos : 0 < (G.questions x).toReal * (G.connectionChain x y).toReal) :
    (G.questions x).toReal * (G.questions y).toReal / (Fintype.card P : ℝ) ≤
      (G.questions x).toReal * (G.connectionChain x y).toReal := by
  classical
  have hx : x ∈ G.questions.support := (PMF.mem_support_iff _ _).mpr fun h0 => by simp [h0] at hpos
  rw [connectionWeight_eq_sum] at hpos ⊢
  obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (show (∑ _ : P, (0 : ℝ)) <
      ∑ t : P, (G.questions x).toReal * (G.resampleCoord t x y).toReal by
    simpa only [Finset.sum_const_zero] using pos_of_mul_pos_right hpos (by positivity))
  have hres_pos := pos_of_mul_pos_right ht ENNReal.toReal_nonneg
  have hagree : (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val := by_contra
    fun hne => by
      rw [G.resampleCoord_apply_of_mem_support t hx y, ite_eq_right hne,
        ENNReal.toReal_zero] at hres_pos
      exact lt_irrefl 0 hres_pos
  have hle_res : (G.questions y).toReal ≤ (G.resampleCoord t x y).toReal := by
    rw [G.resampleCoord_apply_of_mem_support t hx y, ite_eq_left hagree, ENNReal.toReal_div]
    exact (le_div_iff₀ (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
      ((PMF.support_map _ _).symm ▸ ⟨x, hx, rfl⟩)) (PMF.apply_ne_top _ _))).mpr
      (mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle_res ENNReal.toReal_nonneg).trans
    (Finset.single_le_sum (f := fun s => (G.questions x).toReal * (G.resampleCoord s x y).toReal)
      (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ t)))
    (by positivity)

/-! ### Spectral gap of the `(k - 1)`-connection graph -/

/-- The **spectral gap** `λ(H_G)` of the `(k - 1)`-connection Markov chain of `G` under
`G.questions` ([DinurHarshaVenkatYuen2017, Section 1.2, Definition 4, p. 6]). Uses the exact
normalized-Laplacian convention `𝓔(f) = (1 / 2) ∑ ρ(x, y) (f x - f y)^2`. -/
noncomputable def connectionSpectralGap [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] (G : KPlayerGame P Q A) : ℝ :=
  G.connectionChain.spectralGap G.questions

/-- Unfolding equation for `KPlayerGame.connectionSpectralGap`. -/
@[scoped grind =]
theorem connectionSpectralGap_eq [Fintype P] [DecidableEq P] [Nonempty P] [∀ i, Fintype (Q i)]
    (G : KPlayerGame P Q A) :
    G.connectionSpectralGap = G.connectionChain.spectralGap G.questions := by
  rw [connectionSpectralGap]

/-- The connection spectral gap is nonnegative. -/
theorem connectionSpectralGap_nonneg [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] (G : KPlayerGame P Q A) :
    0 ≤ G.connectionSpectralGap :=
  G.connectionChain.spectralGap_nonneg G.questions

/-- Positive connection spectral gap implies nontrivial question support. -/
theorem support_nontrivial_of_connectionSpectralGap_pos [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] {G : KPlayerGame P Q A} (hpos : 0 < G.connectionSpectralGap) :
    G.questions.support.Nontrivial := by
  by_contra hnot
  have hsub : G.questions.support.Subsingleton := Set.not_nontrivial_iff.mp hnot
  rw [connectionSpectralGap,
    G.connectionChain.spectralGap_eq_zero_of_support_subsingleton hsub] at hpos
  exact lt_irrefl 0 hpos

private theorem sum_mul_resampleCoord_nonneg [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    (G : KPlayerGame P Q A) (t : P) (f : (∀ i : P, Q i) → ℝ) :
    0 ≤ ∑ x, (G.questions x).toReal * f x * ∑ y, (G.resampleCoord t x y).toReal * f y := by
  classical
  let m := G.questions.map fun q (i : {i // i ≠ t}) => q i.val
  let drop : (∀ i : P, Q i) → ∀ i : {i // i ≠ t}, Q i.val := fun x i => x i.val
  rw [← Finset.sum_fiberwise Finset.univ drop]
  refine Finset.sum_nonneg fun u _ => ?_
  by_cases hmu : m u = 0
  · refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_).symm
    have hqx : G.questions x = 0 := by_contra fun hne =>
      (show u ∈ m.support from (PMF.support_map _ _).symm ▸
        ⟨x, hne, (Finset.mem_filter.mp hx).2⟩) hmu
    simp [hqx]
  · suffices h : ∑ x ∈ Finset.univ.filter (fun x => drop x = u),
          (G.questions x).toReal * f x * ∑ y, (G.resampleCoord t x y).toReal * f y =
        (m u).toReal⁻¹ *
          (∑ x ∈ Finset.univ.filter (fun x => drop x = u), (G.questions x).toReal * f x) ^ 2 by
      rw [h]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (sq_nonneg _)
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxu : (fun i : {i // i ≠ t} => x i.val) = u := (Finset.mem_filter.mp hx).2
    by_cases hqx : x ∈ G.questions.support
    · rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => drop y = u),
        Finset.sum_eq_zero (s := Finset.univ.filter fun y => ¬ drop y = u) fun y hy => by
          rw [G.resampleCoord_apply_of_mem_support t hqx y,
            ite_eq_right fun h => (Finset.mem_filter.mp hy).2 (h.trans hxu)]
          simp,
        add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyu : (fun i : {i // i ≠ t} => y i.val) = u := (Finset.mem_filter.mp hy).2
      rw [G.resampleCoord_apply_of_mem_support t hqx y, ite_eq_left (hyu.trans hxu.symm), hxu,
        ENNReal.toReal_div]
      change (G.questions x).toReal * f x * ((G.questions y).toReal / (m u).toReal * f y) = _
      ring
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hqx]

/-- Each single-coordinate resampling operator is positive semidefinite in `ℓ²(G.questions)`,
so `connectionChain.stepOp` is positive semidefinite and `connectionSpectralGap ≤ 1`. -/
theorem connectionSpectralGap_le_one [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] (G : KPlayerGame P Q A) :
    G.connectionSpectralGap ≤ 1 := by
  classical
  by_cases hnt : G.questions.support.Nontrivial
  · obtain ⟨⟨f, hmean, hpos⟩⟩ :=
      Probability.MarkovChain.nonempty_meanZeroPos_of_support_nontrivial hnt
    have hterm (x y : ∀ i : P, Q i) :
        (G.questions x).toReal * f x * ((G.connectionChain x y).toReal * f y) =
          ∑ t : P, (Fintype.card P : ℝ)⁻¹ *
            ((G.questions x).toReal * f x * ((G.resampleCoord t x y).toReal * f y)) := by
      have hw := G.connectionWeight_eq_sum x y
      calc _ = ((G.questions x).toReal * (G.connectionChain x y).toReal) * (f x * f y) := by ring
        _ = _ := by
            rw [hw, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
    have hrew : ∑ x, (G.questions x).toReal * f x * G.connectionChain.stepOp f x =
        (Fintype.card P : ℝ)⁻¹ * ∑ t : P, ∑ x, (G.questions x).toReal * f x *
          ∑ y, (G.resampleCoord t x y).toReal * f y := by
      simp_rw [Probability.MarkovChain.stepOp_apply, Finset.mul_sum, hterm]
      conv_lhs =>
        enter [2, x]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hpsd : 0 ≤ ∑ x, (G.questions x).toReal * f x * G.connectionChain.stepOp f x :=
      hrew ▸ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ => sum_mul_resampleCoord_nonneg G t f)
    have hpoinc := G.connectionChain.spectralGap_mul_le_dirichletForm G.questions f
    rw [← connectionSpectralGap_eq, hmean,
      G.isReversible_connectionChain.dirichletForm_eq_sub] at hpoinc
    simp only [sub_zero] at hpoinc
    exact le_of_mul_le_mul_right (by linarith) hpos
  · rw [connectionSpectralGap,
      G.connectionChain.spectralGap_eq_zero_of_support_subsingleton (Set.not_nontrivial_iff.mp hnt)]
    exact zero_le_one

scoped grind_pattern connectionSpectralGap_nonneg => G.connectionSpectralGap
scoped grind_pattern connectionSpectralGap_le_one => G.connectionSpectralGap

/-! ### Free games: exact spectral gap `1 / |P|` via Efron-Stein variance tensorization -/

/-- In a free game, resampling player `t` from a supported tuple draws player `t`'s question
independently from its marginal `G.questions.map (· t)`. -/
theorem resampleCoord_of_isFreeGame [Fintype P] [DecidableEq P] [∀ i, Finite (Q i)]
    {G : KPlayerGame P Q A} (hfree : G.IsFreeGame) (t : P) {x : ∀ i : P, Q i}
    (hx : x ∈ G.questions.support) :
    G.resampleCoord t x = (G.questions.map fun q => q t).map (Function.update x t) := by
  classical
  let μ : ∀ i : P, PMF (Q i) := fun i => G.questions.map fun q => q i
  have hpi : G.questions = Probability.PMF.pi μ := G.isFreeGame_iff.mp hfree
  have hmarg : (G.questions.map fun q (i : {i // i ≠ t}) => q i.val) (fun i => x i.val) =
      ∏ i : {i // i ≠ t}, μ i.val (x i.val) := by
    have hsplit := congrArg (PMF.map Prod.fst)
      (Probability.PMF.pi_map_piEquivPiSubtypeProd (· ≠ t) μ)
    rw [PMF.map_comp, PMF.map_bind,
      show (fun a : ∀ i : {i // i ≠ t}, Q i.val => PMF.map Prod.fst
          (PMF.map (a, ·) (Probability.PMF.pi fun i : {i // ¬ i ≠ t} => μ i.val))) = PMF.pure from
        funext fun a => by
          rw [PMF.map_comp]
          exact PMF.map_const _ a,
      PMF.bind_pure] at hsplit
    rw [hpi, show (fun q (i : {i // i ≠ t}) => q i.val) =
        Prod.fst ∘ (Equiv.piEquivPiSubtypeProd (· ≠ t) Q) from rfl, hsplit,
      Probability.PMF.pi_apply]
  have hprod_ne : (∏ i : {i // i ≠ t}, μ i.val (x i.val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      (PMF.mem_support_iff _ _).mp ((Probability.PMF.mem_support_pi_iff μ x).mp (hpi ▸ hx) i.val)
  ext y
  rw [G.resampleCoord_apply_of_mem_support t hx y, hmarg]
  by_cases hagree : (fun i : {i // i ≠ t} => y i.val) = fun i : {i // i ≠ t} => x i.val
  · have hy : y = Function.update x t (y t) := funext fun i => by
      by_cases hit : i = t
      · subst hit
        simp
      · simpa [hit] using congrFun hagree ⟨i, hit⟩
    rw [ite_eq_left hagree]
    conv_rhs => rw [hy]
    rw [Probability.PMF.map_apply_of_injective (μ t) (Function.update_injective x t) (y t),
      hpi, Probability.PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun i => μ i (y i)) t,
      Finset.prod_congr rfl fun i _ => by rw [congrFun hagree i],
      ENNReal.mul_div_cancel_right hprod_ne (ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _)]
  · rw [ite_eq_right hagree, Eq.comm, PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨a, -, rfl⟩
    exact hagree (funext fun ⟨i, hi⟩ => Function.update_of_ne hi a x)

/-- On a free game, the Dirichlet form of `connectionChain` equals the uniform average of
single-coordinate conditional variances. -/
theorem dirichletForm_of_isFreeGame [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] {G : KPlayerGame P Q A} (hfree : G.IsFreeGame)
    (f : (∀ i : P, Q i) → ℝ) :
    G.connectionChain.dirichletForm G.questions f =
      (Fintype.card P : ℝ)⁻¹ * ∑ t : P, Probability.PMF.expect G.questions
        fun x => Probability.PMF.variance (G.questions.map fun q => q t)
          fun a => f (Function.update x t a) := by
  classical
  let μ : ∀ i : P, PMF (Q i) := fun i => G.questions.map fun q => q i
  have hpi : G.questions = Probability.PMF.pi μ := G.isFreeGame_iff.mp hfree
  have hinner (t : P) :
      (1 / 2 : ℝ) * ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
          (f x - f y) ^ 2 =
        Probability.PMF.expect G.questions
          fun x => Probability.PMF.variance (μ t) fun a => f (Function.update x t a) := by
    have hsub : ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
          (f x - f y) ^ 2 =
        ∑ x, (Probability.PMF.pi μ x).toReal * ∑ a : Q t, (μ t a).toReal *
          (f x - f (Function.update x t a)) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ G.questions.support
      · rw [G.resampleCoord_of_isFreeGame hfree t hx, ← hpi]
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [Probability.PMF.sum_map_mul (μ t) (Function.update x t) fun y => (f x - f y) ^ 2]
      · simp [← hpi, (PMF.apply_eq_zero_iff _ _).mpr hx]
    rw [hsub, Probability.PMF.sum_pi_mul_update μ t
      fun x => ∑ a : Q t, (μ t a).toReal * (f x - f (Function.update x t a)) ^ 2, hpi]
    simp only [Probability.PMF.variance_eq_half_expect_sq_sub, Probability.PMF.expect,
      Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul, Function.update_idem,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => by ring
  rw [Probability.MarkovChain.dirichletForm_eq_sum]
  have hterm (x y : ∀ i : P, Q i) :
      (G.questions x).toReal * (G.connectionChain x y).toReal * (f x - f y) ^ 2 =
        ∑ t : P, (Fintype.card P : ℝ)⁻¹ *
          ((G.questions x).toReal * (G.resampleCoord t x y).toReal * (f x - f y) ^ 2) := by
    rw [G.connectionWeight_eq_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hterm]
  conv_lhs =>
    enter [2, 2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hinner t]
  simp_rw [← Finset.mul_sum]
  ring

/-- **Exact spectral gap of a free multiplayer game**
([DinurHarshaVenkatYuen2017, Appendix A.1, p. 15]): for any free game `G` with nontrivial
question support, `G.connectionSpectralGap = 1 / |P|` (proved directly for arbitrary finite product
distributions via Efron-Stein variance tensorization). -/
theorem connectionSpectralGap_eq_one_div_card_of_isFreeGame [Fintype P] [DecidableEq P]
    [Nonempty P] [∀ i, Fintype (Q i)] {G : KPlayerGame P Q A} (hfree : G.IsFreeGame)
    (hsupp : G.questions.support.Nontrivial) :
    G.connectionSpectralGap = (Fintype.card P : ℝ)⁻¹ := by
  classical
  let μ : ∀ i : P, PMF (Q i) := fun i => G.questions.map fun q => q i
  have hpi : G.questions = Probability.PMF.pi μ := G.isFreeGame_iff.mp hfree
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hsupp
    obtain ⟨t₀, ht₀⟩ : ∃ t : P, x₀ t ≠ x₁ t := not_forall.mp fun h => hne (funext h)
    let f : (∀ i : P, Q i) → ℝ := fun x => if x t₀ = x₀ t₀ then 1 else 0
    have hvar_pos : 0 < Probability.PMF.variance G.questions f := by
      rw [Probability.PMF.variance_eq_half_expect_sq_sub, Probability.PMF.expect,
        Probability.PMF.sum_bind_mul]
      refine div_pos (Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (Probability.PMF.sum_toReal_mul_nonneg _ fun _ _ => sq_nonneg _))
        ⟨x₀, Finset.mem_univ _, by
          rw [Probability.PMF.sum_map_mul]
          exact mul_pos (ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _))
            (Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
              ⟨x₁, Finset.mem_univ _, mul_pos (ENNReal.toReal_pos hx₁ (PMF.apply_ne_top _ _))
                (by simp [f, Ne.symm ht₀])⟩)⟩) two_pos
    have hdir_f : G.connectionChain.dirichletForm G.questions f =
        (Fintype.card P : ℝ)⁻¹ * Probability.PMF.variance G.questions f := by
      rw [dirichletForm_of_isFreeGame hfree f, Finset.sum_eq_single t₀]
      · congr 1
        simp_rw [show ∀ x, Probability.PMF.variance (G.questions.map fun q => q t₀)
            (fun a => f (Function.update x t₀ a)) =
          Probability.PMF.variance (G.questions.map fun q => q t₀)
            (fun a => if a = x₀ t₀ then 1 else 0) from fun _ => by simp [f]]
        rw [Probability.PMF.expect_const, Probability.PMF.variance_eq_expect_sq_sub_sq,
          Probability.PMF.variance_eq_expect_sq_sub_sq]
        simp only [Probability.PMF.expect, Probability.PMF.sum_map_mul, f]
      · intro t _ htt₀
        simp only [Probability.PMF.expect, show ∀ x, Probability.PMF.variance
            (G.questions.map fun q => q t) (fun a => f (Function.update x t a)) = 0 from fun x => by
          rw [show (fun a => f (Function.update x t a)) = fun _ => f x from
              funext fun a => by simp [f, Function.update_of_ne (Ne.symm htt₀)],
            Probability.PMF.variance, Probability.PMF.expect_const]
          simp, mul_zero, Finset.sum_const_zero]
      · exact fun h => absurd (Finset.mem_univ t₀) h
    have hpoinc := G.connectionChain.spectralGap_mul_le_dirichletForm G.questions f
    rw [← connectionSpectralGap_eq, hdir_f] at hpoinc
    exact le_of_mul_le_mul_right hpoinc hvar_pos
  · rw [connectionSpectralGap,
      Probability.MarkovChain.le_spectralGap_iff_of_support_nontrivial hsupp]
    intro f hmean hpos
    have hef := Probability.PMF.variance_pi_le_sum_expect_variance μ f
    rw [← hpi] at hef
    rw [le_div_iff₀ hpos, dirichletForm_of_isFreeGame hfree f,
      show ∑ x, (G.questions x).toReal * f x ^ 2 = Probability.PMF.variance G.questions f by
        simp [Probability.PMF.variance, Probability.PMF.expect, hmean]]
    exact mul_le_mul_of_nonneg_left hef (by positivity)

/-! ### `α`-Anchored games: canonical-paths spectral gap lower bound -/

/-- For any `α`-anchored game and any subset `S` of players where `u` is anchored (`none`),
the probability mass of `u` equals `α ^ |S|` times the marginal probability of `u` on `Sᶜ`. -/
theorem anchored_questions_eq_pow_mul_marginal [Fintype P]
    (G : KPlayerGame P Q A) (α : I) (S : Finset P) {u : ∀ i : P, Option (Q i)}
    (hu : ∀ i ∈ S, u i = none) :
    (G.anchored α).questions u =
      ENNReal.ofReal (α : ℝ) ^ S.card *
        ((G.anchored α).questions.map fun x (i : {i : P // i ∉ S}) => x i.val)
          (fun i => u i.val) := by
  classical
  let comb (a : {i : P // i ∈ S} → Bool) (b : {i : P // i ∉ S} → Bool) : P → Bool :=
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Bool).symm (a, b)
  have hpi := Probability.PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm (· ∈ S)
    (fun _ : P => Probability.PMF.coin α)
  have hcb_not (a) (b) {i : P} (hi : i ∉ S) : comb a b i = b ⟨i, hi⟩ := by
    simp only [comb, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hi]
  have hcb_mem (a) (b) {i : P} (hi : i ∈ S) : comb a b i = a ⟨i, hi⟩ := by
    simp only [comb, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi]
  have hlaw : (G.anchored α).questions.map (fun x (i : {i : P // i ∉ S}) => x i.val) =
      (Probability.PMF.pi fun _ : {i : P // i ∉ S} => Probability.PMF.coin α).bind fun b =>
        G.questions.map fun q (i : {i : P // i ∉ S}) => if b i then none else some (q i.val) := by
    rw [G.anchored_questions, hpi, PMF.map_bind]
    simp only [pmf_norm]
    rw [show (fun a : {x : P // x ∈ S} → Bool =>
          (Probability.PMF.pi fun _ : {x : P // x ∉ S} => Probability.PMF.coin α).bind fun b =>
            G.questions.map fun q (i : {i : P // i ∉ S}) =>
              if comb a b i.val then none else some (q i.val)) =
        fun _ => (Probability.PMF.pi fun _ : {i : P // i ∉ S} => Probability.PMF.coin α).bind
          fun b => G.questions.map fun q (i : {i : P // i ∉ S}) =>
            if b i then none else some (q i.val) from
      funext fun a => congrArg (PMF.bind _) (funext fun b => congrArg (PMF.map · G.questions)
        (funext fun q => funext fun i => by rw [hcb_not a b i.property])), PMF.bind_const]
  rw [hlaw, G.anchored_questions, hpi, PMF.bind_bind, PMF.bind_apply,
    tsum_eq_single (fun _ => true)]
  · rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply,
      @Probability.PMF.pi_apply _ (Subtype.fintype fun x : P => x ∈ S)]
    simp only [Probability.PMF.coin_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine congrArg (ENNReal.ofReal (α : ℝ) ^ S.card * ·) (tsum_congr fun b =>
      congrArg (_ * ·) ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun q => ?_
    have hiff : u = (fun i => if comb (fun _ => true) b i then none else some (q i)) ↔
        (fun i : {i : P // i ∉ S} => u i.val) =
          fun i : {i : P // i ∉ S} => if b i then none else some (q i.val) :=
      ⟨fun h => funext fun ⟨i, hi⟩ => by simpa [hcb_not _ _ hi] using congrFun h i,
        fun h => funext fun i => by
          by_cases hi : i ∈ S
          · simp [hcb_mem _ _ hi, hu i hi]
          · simpa [hcb_not _ _ hi] using congrFun h ⟨i, hi⟩⟩
    by_cases h : u = fun i => if comb (fun _ => true) b i then none else some (q i)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.mpr h')]
  · intro a ha
    have ⟨⟨i, hi⟩, hfa⟩ : ∃ i : {i : P // i ∈ S}, a i = false := by
      by_contra hall
      push Not at hall
      exact ha (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
    refine mul_eq_zero_of_right _ (by
      rw [PMF.bind_map, PMF.bind_apply, tsum_eq_zero_iff]
      intro b
      dsimp only [Function.comp_def]
      refine mul_eq_zero_of_right _ (by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        exact fun q => ite_eq_right fun h => by
          have hEq := congrFun h i
          simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hfa, hu i hi] at hEq))

/-- For interior anchor rate `0 < α < 1` and nonempty player set `P`, the anchored game has
nontrivial question support (containing both an unanchored tuple and the all-anchor tuple). -/
theorem support_nontrivial_anchored [Fintype P] [Nonempty P] (G : KPlayerGame P Q A)
    {α : I} (h0 : 0 < (α : ℝ)) (h1 : (α : ℝ) < 1) :
    (G.anchored α).questions.support.Nontrivial := by
  obtain ⟨q₀, hq₀⟩ := G.questions.support_nonempty
  obtain ⟨i₀⟩ := ‹Nonempty P›
  refine ⟨fun i => some (q₀ i), ?_, fun _ => none, ?_,
    fun h => Option.some_ne_none (q₀ i₀) (congrFun h i₀)⟩
  · rw [PMF.mem_support_iff, G.anchored_questions_apply_some α q₀]
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne') hq₀
  · rw [PMF.mem_support_iff, G.anchored_questions_apply α (fun _ => none)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by
      simpa using (ENNReal.ofReal_pos.mpr h0).ne') ?_
    rw [← PMF.mem_support_iff, PMF.support_map]
    exact ⟨q₀, hq₀, funext fun ⟨_, h⟩ => Bool.noConfusion h⟩

/-- Flipping one unanchored coordinate `t` to `none` in `G.anchored α` has exact edge weight
`(G.anchored α).questions u * (α / |P|)`. -/
theorem anchored_connectionWeight_update_none [Fintype P] [DecidableEq P] [Nonempty P]
    (G : KPlayerGame P Q A) (α : I) {u : ∀ i : P, Option (Q i)}
    {t : P} (hut : u t ≠ none) :
    ((G.anchored α).questions u).toReal *
        ((G.anchored α).connectionChain u (Function.update u t none)).toReal =
      ((G.anchored α).questions u).toReal * ((α : ℝ) / (Fintype.card P : ℝ)) := by
  classical
  by_cases hu : u ∈ (G.anchored α).questions.support
  · let v := Function.update u t none
    have hres : (G.anchored α).resampleCoord t u v = ENNReal.ofReal (α : ℝ) := by
      rw [(G.anchored α).resampleCoord_apply_of_mem_support t hu v,
        ite_eq_left (funext fun ⟨i, hi⟩ => Function.update_of_ne hi none u)]
      have hpow := G.anchored_questions_eq_pow_mul_marginal α {t} (u := v)
        fun i hi => by
          rw [Finset.mem_singleton.mp hi]
          simp [v]
      simp only [Finset.card_singleton, pow_one] at hpow
      have hmarg_eq : ((G.anchored α).questions.map fun x (i : {i : P // i ∉ ({t} : Finset P)}) =>
            x i.val) (fun i => v i.val) =
          ((G.anchored α).questions.map fun x (i : {i : P // i ≠ t}) => x i.val)
            (fun i => u i.val) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun x => ?_
        have hiff : (fun i : {i : P // i ∉ ({t} : Finset P)} => v i.val) =
              (fun i : {i : P // i ∉ ({t} : Finset P)} => x i.val) ↔
            (fun i : {i : P // i ≠ t} => u i.val) = (fun i : {i : P // i ≠ t} => x i.val) :=
          ⟨fun h => funext fun ⟨i, hi⟩ => by simpa [v, hi] using congrFun h ⟨i, by simpa using hi⟩,
            fun h => funext fun ⟨i, hi⟩ => by
              have hi' : i ≠ t := by simpa using hi
              simpa [v, hi'] using congrFun h ⟨i, hi'⟩⟩
        simp [hiff]
      rw [hpow, hmarg_eq]
      exact ENNReal.mul_div_cancel_right
        ((PMF.mem_support_iff _ _).mp ((PMF.support_map _ _).symm ▸ ⟨u, hu, rfl⟩))
        (PMF.apply_ne_top _ _)
    rw [(G.anchored α).connectionWeight_eq_of_unique_ne (t := t) (by simpa [v] using hut.symm),
      hres, ENNReal.toReal_ofReal α.property.1]
    ring
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hu]

private def maskPrefix {k : ℕ} (e : Fin k ≃ P) (x : ∀ i : P, Option (Q i)) (r : ℕ) :
    ∀ i : P, Option (Q i) :=
  fun i => if (e.symm i).val < r then none else x i

private def toNoneWalk {k : ℕ} (e : Fin k ≃ P) (x : ∀ i : P, Option (Q i)) :
    List ((∀ i : P, Option (Q i)) × (∀ i : P, Option (Q i))) :=
  (List.finRange k).filterMap fun r =>
    if (x (e r)).isSome then some (maskPrefix e x r.val, maskPrefix e x (r.val + 1)) else none

private theorem isWalk_toNoneWalk_aux {k : ℕ} (e : Fin k ≃ P) (x : ∀ i : P, Option (Q i)) :
    ∀ r : ℕ, r ≤ k →
      Probability.MarkovChain.IsWalk
        (((List.finRange k).drop r).filterMap fun j =>
          if (x (e j)).isSome then
            some (maskPrefix e x j.val, maskPrefix e x (j.val + 1))
          else none)
        (maskPrefix e x r) (fun _ => none) := by
  intro r hr
  induction hdiff : k - r generalizing r with
  | zero =>
    obtain rfl : r = k := by omega
    rw [List.drop_eq_nil_of_le (by simp), List.filterMap_nil, Probability.MarkovChain.isWalk_nil]
    exact funext fun i => by simp [maskPrefix, (e.symm i).isLt]
  | succ d ih =>
    have hrlt : r < k := by omega
    have hdrop : (List.finRange k).drop r = ⟨r, hrlt⟩ :: (List.finRange k).drop (r + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp [hrlt])]
      simp
    rw [hdrop, List.filterMap_cons]
    have hstep := ih (r + 1) (by omega) (by omega)
    by_cases hs : (x (e ⟨r, hrlt⟩)).isSome
    · simpa only [hs, ↓reduceIte, Probability.MarkovChain.isWalk_cons] using ⟨trivial, hstep⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hsame : maskPrefix e x r = maskPrefix e x (r + 1) := funext fun i => by
        simp only [maskPrefix]
        rcases lt_trichotomy (e.symm i).val r with hlt | heq | hgt
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · obtain rfl : i = e ⟨r, hrlt⟩ := by
            rw [← e.apply_symm_apply i]
            exact congrArg e (Fin.ext heq)
          simp [Option.not_isSome_iff_eq_none.mp (by simpa using hs)]
        · simp [show ¬ (e.symm i).val < r by omega, show ¬ (e.symm i).val < r + 1 by omega]
      rwa [hsame]

private theorem maskPrefix_succ_eq_update [DecidableEq P] {k : ℕ} (e : Fin k ≃ P)
    (x : ∀ i : P, Option (Q i)) (r : Fin k) :
    maskPrefix e x (r.val + 1) = Function.update (maskPrefix e x r.val) (e r) none := by
  funext i
  by_cases hi : i = e r
  · subst hi
    simp [maskPrefix]
  · have hne : (e.symm i).val ≠ r.val := fun h => hi (by
      rw [← e.apply_symm_apply i]
      congr 1
      exact Fin.ext h)
    rw [Function.update_of_ne hi]
    simp only [maskPrefix]
    by_cases hlt : (e.symm i).val < r.val
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have hgt : ¬ (e.symm i).val < r.val + 1 := by omega
      simp [hlt, hgt]

private theorem mem_toNoneWalk_iff [DecidableEq P] {k : ℕ} (e : Fin k ≃ P)
    (x : ∀ i : P, Option (Q i)) (p : (∀ i : P, Option (Q i)) × (∀ i : P, Option (Q i))) :
    p ∈ toNoneWalk e x ↔
      ∃ r : Fin k, (x (e r)).isSome ∧ p.1 = maskPrefix e x r.val ∧
        p.2 = Function.update p.1 (e r) none := by
  simp only [toNoneWalk, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    by_cases hs : (x (e r)).isSome
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hr
      have hp1 : p.1 = maskPrefix e x r.val := (congrArg Prod.fst hr).symm
      exact ⟨r, hs, hp1, by rw [← congrArg Prod.snd hr, hp1, maskPrefix_succ_eq_update]⟩
    · simp [hs] at hr
  · rintro ⟨r, hs, hp1, hp2⟩
    refine ⟨r, ?_⟩
    simp only [hs, ↓reduceIte, Option.some.injEq]
    exact Prod.ext hp1.symm (by rw [hp2, hp1, maskPrefix_succ_eq_update])

private theorem toNoneWalk_card_none [Fintype P] {k : ℕ} (e : Fin k ≃ P)
    {x : ∀ i : P, Option (Q i)} {p : (∀ i : P, Option (Q i)) × (∀ i : P, Option (Q i))}
    (hp : p ∈ toNoneWalk e x) :
    (Finset.univ.filter fun i : P => p.2 i = none).card =
      (Finset.univ.filter fun i : P => p.1 i = none).card + 1 := by
  classical
  obtain ⟨r, hs, hp1, hp2⟩ := (mem_toNoneWalk_iff e x p).mp hp
  have hne : p.1 (e r) ≠ none := by
    rw [hp1]
    simpa [maskPrefix] using Option.isSome_iff_ne_none.mp hs
  have hins : (Finset.univ.filter fun i : P => p.2 i = none) =
      insert (e r) (Finset.univ.filter fun i : P => p.1 i = none) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hp2]
    by_cases hi : i = e r
    · subst hi
      simp
    · simp [hi]
  rw [hins, Finset.card_insert_of_notMem (by simp [hne])]

private theorem toNoneWalk_count_le_one [Fintype P] [∀ i, DecidableEq (Q i)]
    {k : ℕ} (e : Fin k ≃ P) (x : ∀ i : P, Option (Q i))
    (p : (∀ i : P, Option (Q i)) × (∀ i : P, Option (Q i))) :
    (toNoneWalk e x).count p ≤ 1 := by
  refine List.nodup_iff_count_le_one.mp (List.Nodup.filterMap (fun a b p ha hb => ?_)
    (List.nodup_finRange k)) p
  by_cases hsa : (x (e a)).isSome
  · by_cases hsb : (x (e b)).isSome
    · simp only [hsa, hsb, ↓reduceIte, Option.mem_def, Option.some.injEq] at ha hb
      have h1 := congrArg Prod.fst (ha.trans hb.symm)
      by_contra hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · simpa [maskPrefix, hlt, Option.isSome_iff_ne_none.mp hsa] using congrFun h1 (e a)
      · simpa [maskPrefix, hgt, Option.isSome_iff_ne_none.mp hsb] using (congrFun h1 (e b)).symm
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte, Option.mem_def, reduceCtorEq] at hb
  · simp only [hsa, Bool.false_eq_true, ↓reduceIte, Option.mem_def, reduceCtorEq] at ha

private theorem mem_support_maskPrefix [Fintype P] (G : KPlayerGame P Q A) {α : I}
    (h0 : 0 < (α : ℝ)) {k : ℕ} (e : Fin k ≃ P) {x : ∀ i : P, Option (Q i)}
    (hx : x ∈ (G.anchored α).questions.support) (r : ℕ) :
    maskPrefix e x r ∈ (G.anchored α).questions.support := by
  classical
  let S : Finset P := Finset.univ.filter fun i => (e.symm i).val < r
  rw [PMF.mem_support_iff, G.anchored_questions_eq_pow_mul_marginal α S (u := maskPrefix e x r)
    fun i hi => by simp [maskPrefix, (Finset.mem_filter.mp hi).2]]
  refine mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr h0).ne') ?_
  rw [← PMF.mem_support_iff, PMF.support_map]
  exact ⟨x, hx, funext fun ⟨i, hi⟩ => by
    simp [maskPrefix, show ¬ (e.symm i).val < r by simpa [S] using hi]⟩

private theorem sum_questions_eq_div_pow_of_maskPrefix [Fintype P] [DecidableEq P]
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] (G : KPlayerGame P Q A) {α : I} (h0 : 0 < (α : ℝ))
    {k : ℕ} (e : Fin k ≃ P) (u : ∀ i : P, Option (Q i)) (r : Fin k)
    (hu : ∀ i, (e.symm i).val < r.val → u i = none) :
    (∑ x ∈ Finset.univ.filter (fun x => maskPrefix e x r.val = u),
        ((G.anchored α).questions x).toReal) =
      ((G.anchored α).questions u).toReal / (α : ℝ) ^ r.val := by
  classical
  let S : Finset P := Finset.univ.filter fun i => (e.symm i).val < r.val
  have hScard : S.card = r.val := by
    rw [← Finset.card_range r.val]
    exact Finset.card_bij (fun i _ => (e.symm i).val)
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => e.symm.injective (Fin.ext h))
      (fun m hm => ⟨e ⟨m, lt_trans (Finset.mem_range.mp hm) r.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hm⟩, by simp⟩)
  have hpowR := congrArg ENNReal.toReal (G.anchored_questions_eq_pow_mul_marginal α S (u := u)
    fun i hi => hu i (Finset.mem_filter.mp hi).2)
  rw [hScard] at hpowR
  ennreal_to_real at hpowR
  rw [Probability.PMF.map_apply_toReal, ← Finset.sum_filter] at hpowR
  have hfilt : (Finset.univ.filter fun x : ∀ i : P, Option (Q i) =>
      (fun i : {i : P // i ∉ S} => u i.val) = fun i : {i : P // i ∉ S} => x i.val) =
      Finset.univ.filter fun x => maskPrefix e x r.val = u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => funext fun i => by
        by_cases hlt : (e.symm i).val < r.val
        · simp [maskPrefix, hlt, hu i hlt]
        · simpa [maskPrefix, hlt] using (congrFun h ⟨i, by simpa [S] using hlt⟩).symm,
      fun h => funext fun ⟨i, hi⟩ => by
        simpa [maskPrefix, show ¬ (e.symm i).val < r.val by simpa [S] using hi] using
          (congrFun h i).symm⟩
  rw [hfilt] at hpowR
  exact (eq_div_iff (pow_ne_zero r.val h0.ne')).mpr (by linarith)

private theorem anchored_fwd_congestion [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] (G : KPlayerGame P Q A) {α : I}
    (h0 : 0 < (α : ℝ)) (e : Fin (Fintype.card P) ≃ P)
    {x₀ : ∀ i : P, Option (Q i)} (hx₀ : x₀ ∈ (G.anchored α).questions.support)
    {p : (∀ i : P, Option (Q i)) × (∀ i : P, Option (Q i))} (hp : p ∈ toNoneWalk e x₀) :
    (1 / (((G.anchored α).questions p.1).toReal *
          ((G.anchored α).connectionChain p.1 p.2).toReal)) *
        ∑ x, ∑ y, ((G.anchored α).questions x).toReal * ((G.anchored α).questions y).toReal *
          (((toNoneWalk e x ++ (toNoneWalk e y).reverse.map Prod.swap).length : ℝ)) *
          (((toNoneWalk e x ++ (toNoneWalk e y).reverse.map Prod.swap).count p : ℝ)) ≤
      2 * (Fintype.card P : ℝ) ^ 2 / (α : ℝ) ^ Fintype.card P := by
  let Γ (x y : ∀ i : P, Option (Q i)) :=
    toNoneWalk e x ++ (toNoneWalk e y).reverse.map Prod.swap
  obtain ⟨r, hs, hp1, hp2⟩ := (mem_toNoneWalk_iff e x₀ p).mp hp
  have hp1_supp := hp1 ▸ mem_support_maskPrefix G h0 e hx₀ r.val
  have hp1_ne : p.1 (e r) ≠ none := by simpa [hp1, maskPrefix] using Option.isSome_iff_ne_none.mp hs
  have hno_bwd (y) : p ∉ (toNoneWalk e y).reverse.map Prod.swap := fun hm => by
    obtain ⟨q, hq, hsw⟩ := by simpa only [List.mem_map, List.mem_reverse] using hm
    have h1 := toNoneWalk_card_none e hp
    have h2 := toNoneWalk_card_none e hq
    rw [← hsw] at h1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hlen (x y) : ((Γ x y).length : ℝ) ≤ 2 * (Fintype.card P : ℝ) := by
    have hl (z : ∀ i : P, Option (Q i)) : (toNoneWalk e z).length ≤ Fintype.card P := by
      simpa only [toNoneWalk, List.length_finRange] using
        List.length_filterMap_le _ (List.finRange _)
    exact_mod_cast (by
      rw [List.length_append, List.length_map, List.length_reverse]
      linarith [hl x, hl y] : (Γ x y).length ≤ 2 * Fintype.card P)
  have hsum_le : ∑ x, ∑ y, ((G.anchored α).questions x).toReal *
        ((G.anchored α).questions y).toReal * ((Γ x y).length : ℝ) * ((Γ x y).count p : ℝ) ≤
      2 * (Fintype.card P : ℝ) * (((G.anchored α).questions p.1).toReal / (α : ℝ) ^ r.val) := by
    rw [← sum_questions_eq_div_pow_of_maskPrefix G h0 e p.1 r fun i hi => by
      simp [hp1, maskPrefix, hi], Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hmx : maskPrefix e x r.val = p.1
    · rw [ite_eq_left hmx]
      refine (Finset.sum_le_sum fun y _ => mul_le_mul (mul_le_mul_of_nonneg_left (hlen x y)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (show ((Γ x y).count p : ℝ) ≤ 1 by
          rw [List.count_append, List.count_eq_zero.mpr (hno_bwd y), add_zero]
          exact_mod_cast toNoneWalk_count_le_one e x p)
        (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      simp_rw [mul_one, ← Finset.sum_mul, ← Finset.mul_sum, Probability.PMF.sum_toReal]
      ring
    · rw [ite_eq_right hmx]
      refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
      have hnot : p ∉ toNoneWalk e x := fun hpx => by
        obtain ⟨r', _, hp1', hp2'⟩ := (mem_toNoneWalk_iff e x p).mp hpx
        exact hmx ((by_contra fun hne => hp1_ne (by
          simpa [Function.update_of_ne (e.injective.ne (Ne.symm hne))] using
            congrFun (hp2'.symm.trans hp2) (e r)) : r' = r) ▸ hp1'.symm)
      rw [List.count_append, List.count_eq_zero.mpr hnot, List.count_eq_zero.mpr (hno_bwd y)]
      simp
  have hp1_pos := ENNReal.toReal_pos hp1_supp (PMF.apply_ne_top _ _)
  have hk_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcap := hp2 ▸ G.anchored_connectionWeight_update_none α hp1_ne
  rw [hcap]
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  calc (1 / (((G.anchored α).questions p.1).toReal * ((α : ℝ) / (Fintype.card P : ℝ)))) *
          (2 * (Fintype.card P : ℝ) * (((G.anchored α).questions p.1).toReal / (α : ℝ) ^ r.val))
      = 2 * (Fintype.card P : ℝ) ^ 2 / (α : ℝ) ^ (r.val + 1) := by
        rw [pow_succ]
        field_simp [hp1_pos.ne', h0.ne', hk_pos.ne']
        ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos h0 _)
        (pow_le_pow_of_le_one α.property.1 α.property.2 r.isLt)

/-- **Spectral-gap lower bound for `α`-anchored multiplayer games**
(strengthening and fixing [DinurHarshaVenkatYuen2017, Appendix A.2, Lemma 15, pp. 16-18] for all
`α < 1`): routing canonical paths through the all-anchor vertex `fun _ => none` yields
`α ^ |P| / (2 * |P|^2) ≤ (G.anchored α).connectionSpectralGap`. -/
theorem pow_div_two_mul_sq_le_connectionSpectralGap_anchored [Fintype P] [DecidableEq P]
    [Nonempty P] [∀ i, Fintype (Q i)] (G : KPlayerGame P Q A) {α : I}
    (h1 : (α : ℝ) < 1) :
    (α : ℝ) ^ Fintype.card P / (2 * (Fintype.card P : ℝ) ^ 2) ≤
      (G.anchored α).connectionSpectralGap := by
  classical
  rcases α.property.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow Fintype.card_ne_zero, zero_div]
    exact (G.anchored α).connectionSpectralGap_nonneg
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let Γ (x y : ∀ i : P, Option (Q i)) :=
    toNoneWalk e x ++ (toNoneWalk e y).reverse.map Prod.swap
  have hwalk (z : ∀ i : P, Option (Q i)) :
      Probability.MarkovChain.IsWalk (toNoneWalk e z) z (fun _ => none) := by
    simpa only [toNoneWalk, List.drop_zero,
      show maskPrefix e z 0 = z from funext fun i => by simp [maskPrefix]] using
      isWalk_toNoneWalk_aux e z 0 (Nat.zero_le _)
  have hQ_fwd {x : ∀ i : P, Option (Q i)} (hx : x ∈ (G.anchored α).questions.support)
      {p} (hp : p ∈ toNoneWalk e x) :
      0 < ((G.anchored α).questions p.1).toReal *
          ((G.anchored α).connectionChain p.1 p.2).toReal := by
    obtain ⟨r, hs, hp1, hp2⟩ := (mem_toNoneWalk_iff e x p).mp hp
    have hp1_supp := hp1 ▸ mem_support_maskPrefix G h0 e hx r.val
    rw [hp2, G.anchored_connectionWeight_update_none α
      (by simpa [hp1, maskPrefix] using Option.isSome_iff_ne_none.mp hs)]
    exact mul_pos (ENNReal.toReal_pos hp1_supp (PMF.apply_ne_top _ _)) (by positivity)
  have hsupp_xy {x y}
      (hxy : 0 < ((G.anchored α).questions x).toReal * ((G.anchored α).questions y).toReal) :
      x ∈ (G.anchored α).questions.support ∧ y ∈ (G.anchored α).questions.support :=
    ⟨(PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hxy,
      (PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hxy⟩
  have hcnt_rev (z : ∀ i : P, Option (Q i)) (q : (∀ i : P, Option (Q i)) × _) :
      ((toNoneWalk e z).reverse.map Prod.swap).count q.swap = (toNoneWalk e z).count q := by
    rw [List.count_map_of_injective (l := (toNoneWalk e z).reverse) (f := Prod.swap)
      Prod.swap_injective, List.count_reverse]
  have hinv := Probability.MarkovChain.inv_unweighted_congestion_le_spectralGap
    (A := 2 * (Fintype.card P : ℝ) ^ 2 / (α : ℝ) ^ Fintype.card P)
    (G.anchored α).connectionChain (G.anchored α).questions
    (G.support_nontrivial_anchored h0 h1) Γ
    (fun x y _ => Probability.MarkovChain.isWalk_append (hwalk x)
      (Probability.MarkovChain.isWalk_reverse_edges (hwalk y)))
    (fun x y hxy p hp => by
      rcases List.mem_append.mp hp with hf | hb
      · exact hQ_fwd (hsupp_xy hxy).1 hf
      · obtain ⟨q, hq, rfl⟩ := by simpa only [List.mem_map, List.mem_reverse] using hb
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [(G.anchored α).isReversible_connectionChain.toReal_mul_eq q.2 q.1]
        exact hQ_fwd (hsupp_xy hxy).2 hq)
    (fun p ⟨x₀, y₀, hxy₀, hp₀⟩ => by
      rcases List.mem_append.mp hp₀ with hf | hb
      · exact anchored_fwd_congestion G h0 e (hsupp_xy hxy₀).1 hf
      · obtain ⟨q, hq, rfl⟩ := by simpa only [List.mem_map, List.mem_reverse] using hb
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [(G.anchored α).isReversible_connectionChain.toReal_mul_eq q.2 q.1,
          Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
            rw [mul_comm ((G.anchored α).questions x).toReal,
              show (Γ x y).length = (Γ y x).length by
                  simp only [Γ, List.length_append, List.length_map, List.length_reverse]
                  omega,
              show (Γ x y).count q.swap = (Γ y x).count q by
                  simp only [Γ, List.count_append, hcnt_rev y q,
                    show ((toNoneWalk e x).reverse.map Prod.swap).count q =
                      (toNoneWalk e x).count q.swap by simpa using hcnt_rev x q.swap, add_comm]])]
        exact anchored_fwd_congestion G h0 e (hsupp_xy hxy₀).2 hq)
  simpa only [connectionSpectralGap, inv_div] using hinv

/-! ### `(k - 1)`-Connected games and complete-support games -/

/-- A game `G` is **`(k - 1)`-connected** ([DinurHarshaVenkatYuen2017, Section 1.2, p. 5]) if
every pair of supported question tuples is joined by a positive-weight walk in `connectionChain`. -/
def IsConnected [Fintype P] [Nonempty P] (G : KPlayerGame P Q A) : Prop :=
  ∀ x ∈ G.questions.support, ∀ y ∈ G.questions.support,
    ∃ es : List ((∀ i : P, Q i) × (∀ i : P, Q i)),
      Probability.MarkovChain.IsWalk es x y ∧
      ∀ e ∈ es, 0 < (G.questions e.1).toReal * (G.connectionChain e.1 e.2).toReal

/-- Defining equivalence for `KPlayerGame.IsConnected`. -/
theorem isConnected_iff [Fintype P] [Nonempty P] (G : KPlayerGame P Q A) :
    G.IsConnected ↔
      ∀ x ∈ G.questions.support, ∀ y ∈ G.questions.support,
        ∃ es : List ((∀ i : P, Q i) × (∀ i : P, Q i)),
          Probability.MarkovChain.IsWalk es x y ∧
          ∀ e ∈ es, 0 < (G.questions e.1).toReal * (G.connectionChain e.1 e.2).toReal := by
  rw [IsConnected]

/-- Every complete-support game is `(k - 1)`-connected. -/
theorem HasCompleteSupport.isConnected [Fintype P] [Nonempty P]
    {G : KPlayerGame P Q A} (hcs : G.HasCompleteSupport) : G.IsConnected := by
  classical
  have hmem : ∀ q, q ∈ G.questions.support := G.hasCompleteSupport_iff.mp hcs
  intro x _ y _
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let step (r : ℕ) : ∀ i : P, Q i := fun i => if (e.symm i).val < r then y i else x i
  have hwalk : ∀ r ≤ Fintype.card P, ∃ es, Probability.MarkovChain.IsWalk es (step r) y ∧
      ∀ p ∈ es, 0 < (G.questions p.1).toReal * (G.connectionChain p.1 p.2).toReal := by
    intro r hr
    induction hdiff : Fintype.card P - r generalizing r with
    | zero =>
      refine ⟨[], ?_, by simp⟩
      rw [Probability.MarkovChain.isWalk_nil]
      exact funext fun i => by
        have hi := (e.symm i).isLt
        simp [step, show (e.symm i).val < r by omega]
    | succ d ih =>
      have hrlt : r < Fintype.card P := by omega
      obtain ⟨es, hws, hQs⟩ := ih (r + 1) (by omega) (by omega)
      refine ⟨(step r, step (r + 1)) :: es, ⟨rfl, hws⟩, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem'
      · have hagree : (fun i : {i // i ≠ e ⟨r, hrlt⟩} => step (r + 1) i.val) =
            fun i : {i // i ≠ e ⟨r, hrlt⟩} => step r i.val := funext fun ⟨i, hi⟩ => by
          have hne : (e.symm i).val ≠ r := fun h => hi (by
            rw [← e.apply_symm_apply i]
            exact congrArg e (Fin.ext h))
          simp only [step]
          by_cases hlt : (e.symm i).val < r
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · simp [hlt, show ¬ (e.symm i).val < r + 1 by omega]
        rw [G.connectionWeight_eq_sum]
        refine mul_pos (by positivity) (Finset.sum_pos'
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ⟨e ⟨r, hrlt⟩, Finset.mem_univ _,
            mul_pos (ENNReal.toReal_pos (hmem _) (PMF.apply_ne_top _ _)) (by
              rw [G.resampleCoord_apply_of_mem_support _ (hmem _) _, ite_eq_left hagree,
                ENNReal.toReal_div]
              exact div_pos (ENNReal.toReal_pos (hmem _) (PMF.apply_ne_top _ _))
                (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
                  ((PMF.support_map _ _).symm ▸ ⟨step r, hmem _, rfl⟩))
                  (PMF.apply_ne_top _ _)))⟩)
      · exact hQs p hmem'
  simpa [step] using hwalk 0 (Nat.zero_le _)

/-- **Canonical-paths spectral-gap lower bound for `(k - 1)`-connected games**
(fixing [DinurHarshaVenkatYuen2017, Appendix A.3, p. 18] with the exact support-size scaling):
if `G` is `(k - 1)`-connected with nontrivial support and every off-diagonal positive-weight edge
has weight at least `ρ`, then `ρ / |supp(G.questions)| ≤ G.connectionSpectralGap`. -/
theorem div_support_ncard_le_connectionSpectralGap_of_isConnected [Fintype P] [DecidableEq P]
    [Nonempty P] [∀ i, Fintype (Q i)] {G : KPlayerGame P Q A} (hconn : G.IsConnected)
    (hsupp : G.questions.support.Nontrivial) {ρ : ℝ}
    (hρ : ∀ x y, x ≠ y → 0 < (G.questions x).toReal * (G.connectionChain x y).toReal →
      ρ ≤ (G.questions x).toReal * (G.connectionChain x y).toReal) :
    ρ / (G.questions.support.ncard : ℝ) ≤ G.connectionSpectralGap := by
  classical
  rcases le_or_gt ρ 0 with hρ0 | hρ_pos
  · exact (div_nonpos_of_nonpos_of_nonneg hρ0 (Nat.cast_nonneg _)).trans
      G.connectionSpectralGap_nonneg
  have hsimple (x y) (hx : x ∈ G.questions.support) (hy : y ∈ G.questions.support) :=
    Probability.MarkovChain.exists_simple_walk_of_isWalk (hconn x hx y hy)
  let Γ (x y : ∀ i : P, Q i) :=
    if h : x ∈ G.questions.support ∧ y ∈ G.questions.support then (hsimple x y h.1 h.2).choose
    else []
  have hxy_supp {x y} (hxy : 0 < (G.questions x).toReal * (G.questions y).toReal) :
      x ∈ G.questions.support ∧ y ∈ G.questions.support :=
    ⟨(PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hxy,
      (PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hxy⟩
  have hprop (x y : ∀ i : P, Q i) :
      ((Γ x y).length : ℝ) ≤ (G.questions.support.ncard : ℝ) ∧ ∀ p, ((Γ x y).count p : ℝ) ≤ 1 := by
    by_cases h : x ∈ G.questions.support ∧ y ∈ G.questions.support
    · simp only [Γ, dite_eq_left h]
      obtain ⟨_, hQ, hnd⟩ := (hsimple x y h.1 h.2).choose_spec
      have hmem := Probability.MarkovChain.forall_mem_walkVertices h.1
        (fun e he => ⟨(PMF.mem_support_iff _ _).mpr fun h0 => by simpa [h0] using hQ e he,
          (PMF.mem_support_iff _ _).mpr fun h0 => by
            simpa [h0] using
              lt_of_lt_of_eq (hQ e he) (G.isReversible_connectionChain.toReal_mul_eq e.1 e.2)⟩)
      have hcard : (hsimple x y h.1 h.2).choose.length + 1 ≤ G.questions.support.ncard := by
        rw [← Probability.MarkovChain.length_walkVertices x, ← List.toFinset_card_of_nodup hnd,
          Set.ncard_eq_toFinset_card']
        exact Finset.card_le_card fun v hv =>
          Set.mem_toFinset.mpr (hmem v (List.mem_toFinset.mp hv))
      exact ⟨by exact_mod_cast Nat.le_of_succ_le hcard, fun p => by
        exact_mod_cast List.nodup_iff_count_le_one.mp
          (Probability.MarkovChain.nodup_of_walkVertices_nodup hnd) p⟩
    · simp only [Γ, dite_eq_right h, List.length_nil, Nat.cast_zero, List.count_nil,
        Nat.cast_nonneg, zero_le_one, and_self, implies_true]
  have hinv := Probability.MarkovChain.inv_unweighted_congestion_le_spectralGap
    (A := (G.questions.support.ncard : ℝ) / ρ) G.connectionChain G.questions hsupp Γ
    (fun x y hxy => by
      simpa only [Γ, dite_eq_left (hxy_supp hxy)] using
        (hsimple x y (hxy_supp hxy).1 (hxy_supp hxy).2).choose_spec.1)
    (fun x y hxy p hp => (hsimple x y (hxy_supp hxy).1 (hxy_supp hxy).2).choose_spec.2.1 p
      (by simpa only [Γ, dite_eq_left (hxy_supp hxy)] using hp))
    (fun p ⟨x₀, y₀, hxy₀, hp₀⟩ => by
      simp only [Γ, dite_eq_left (hxy_supp hxy₀)] at hp₀
      have hsum : ∑ x, ∑ y, (G.questions x).toReal * (G.questions y).toReal *
            ((Γ x y).length : ℝ) * ((Γ x y).count p : ℝ) ≤ (G.questions.support.ncard : ℝ) :=
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul (mul_le_mul_of_nonneg_left (hprop x y).1
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
            ((hprop x y).2 p) (Nat.cast_nonneg _) (by positivity)).trans_eq (by
          simp only [mul_one, ← Finset.sum_mul, ← Finset.mul_sum, Probability.PMF.sum_toReal,
            one_mul])
      have hspec := (hsimple x₀ y₀ (hxy_supp hxy₀).1 (hxy_supp hxy₀).2).choose_spec
      rw [one_div, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hρ_pos
        (hρ p.1 p.2 (Probability.MarkovChain.edge_ne_of_walkVertices_nodup hspec.1 hspec.2.2 hp₀)
          (hspec.2.1 p hp₀)))
        hsum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (by positivity))
  simpa only [connectionSpectralGap, inv_div] using hinv

/-- Uniform-support specialization of `div_support_ncard_le_connectionSpectralGap_of_isConnected`
([DinurHarshaVenkatYuen2017, Corollary 7(3), p. 7], with support-size scaling): if `G` is
`(k - 1)`-connected and uniform on its nontrivial support `S`, then
`(|P| * |S|^3)⁻¹ ≤ G.connectionSpectralGap`. -/
theorem inv_card_mul_support_ncard_cube_le_connectionSpectralGap_of_uniform [Fintype P]
    [DecidableEq P] [Nonempty P] [∀ i, Fintype (Q i)] {G : KPlayerGame P Q A}
    (hconn : G.IsConnected) (hsupp : G.questions.support.Nontrivial)
    (hunif : ∀ x ∈ G.questions.support,
      (G.questions x).toReal = (G.questions.support.ncard : ℝ)⁻¹) :
    ((Fintype.card P : ℝ) * (G.questions.support.ncard : ℝ) ^ 3)⁻¹ ≤ G.connectionSpectralGap := by
  have hncard_pos : 0 < (G.questions.support.ncard : ℝ) := by
    obtain ⟨x, hx, _⟩ := hsupp
    exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩)
  have hk_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hρ (x y : ∀ i : P, Q i) (_ : x ≠ y)
      (hpos : 0 < (G.questions x).toReal * (G.connectionChain x y).toReal) :
      ((Fintype.card P : ℝ) * (G.questions.support.ncard : ℝ) ^ 2)⁻¹ ≤
        (G.questions x).toReal * (G.connectionChain x y).toReal := by
    have hx : x ∈ G.questions.support := (PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hpos
    have hy : y ∈ G.questions.support := by
      rw [G.isReversible_connectionChain.toReal_mul_eq x y] at hpos
      exact (PMF.mem_support_iff _ _).mpr fun h => by simp [h] at hpos
    have hle := G.mul_div_card_le_connectionWeight_of_pos hpos
    have hlhs : ((Fintype.card P : ℝ) * (G.questions.support.ncard : ℝ) ^ 2)⁻¹ =
        (G.questions x).toReal * (G.questions y).toReal / (Fintype.card P : ℝ) := by
      rw [hunif x hx, hunif y hy]
      field_simp [hncard_pos.ne', hk_pos.ne']
    exact hlhs.le.trans hle
  have hgap := div_support_ncard_le_connectionSpectralGap_of_isConnected hconn hsupp hρ
  exact (le_of_eq (by field_simp [hncard_pos.ne', hk_pos.ne'])).trans hgap

/-! ### Disconnectedness of the 3-player GHZ game (`DinurHarshaVenkatYuen2017`, Section 1.2) -/

/-- In the 3-player GHZ game, fixing any two players' questions uniquely determines the third
player's question on the support, so single-coordinate resampling is the identity on the support
([DinurHarshaVenkatYuen2017, Section 1.2, p. 8]). -/
theorem resampleCoord_ghzGame (t : Fin 3) {x : Fin 3 → Bool} (hx : x ∈ ghzGame.questions.support) :
    ghzGame.resampleCoord t x = PMF.pure x := by
  have huniq : ∀ y ∈ ghzGame.questions.support,
      (fun i : {i : Fin 3 // i ≠ t} => y i.val) = (fun i : {i : Fin 3 // i ≠ t} => x i.val) →
        y = x := by
    intro y hy hagree
    rw [mem_support_ghzGame_iff] at hx hy
    refine funext fun i => ?_
    by_cases hit : i = t
    · subst hit
      fin_cases i
      · have h1 := congrFun hagree ⟨1, by decide⟩
        have h2 := congrFun hagree ⟨2, by decide⟩
        cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
      · have h0 := congrFun hagree ⟨0, by decide⟩
        have h2 := congrFun hagree ⟨2, by decide⟩
        cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp_all
      · have h0 := congrFun hagree ⟨0, by decide⟩
        have h1 := congrFun hagree ⟨1, by decide⟩
        cases hx2 : x 2 <;> cases hy2 : y 2 <;> simp_all
    · exact congrFun hagree ⟨i, hit⟩
  ext y
  rw [ghzGame.resampleCoord_apply_of_mem_support t hx y, PMF.pure_apply]
  by_cases hyx : y = x
  · subst hyx
    have hmarg : (ghzGame.questions.map fun q (i : {i : Fin 3 // i ≠ t}) => q i.val)
        (fun i => y i.val) = ghzGame.questions y := by
      rw [PMF.map_apply, tsum_eq_single y fun q hqy => by
        by_cases hq : q ∈ ghzGame.questions.support
        · exact ite_eq_right fun h => hqy (huniq q hq h.symm)
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]]
      simp
    rw [ite_eq_left rfl, ite_eq_left rfl, hmarg, ENNReal.div_self hx (PMF.apply_ne_top _ _)]
  · rw [ite_eq_right hyx]
    by_cases hagree :
        (fun i : {i : Fin 3 // i ≠ t} => y i.val) = fun i : {i : Fin 3 // i ≠ t} => x i.val
    · rw [ite_eq_left hagree, (PMF.apply_eq_zero_iff _ _).mpr fun hy => hyx (huniq y hy hagree),
        ENNReal.zero_div]
    · rw [ite_eq_right hagree]

private theorem connectionChain_ghzGame_eq_zero {x y : Fin 3 → Bool}
    (hx : x ∈ ghzGame.questions.support) (hxy : x ≠ y) :
    ghzGame.connectionChain x y = 0 := by
  rw [ghzGame.connectionChain_apply_apply]
  have hz (t : Fin 3) : ghzGame.resampleCoord t x y = 0 := by
    rw [resampleCoord_ghzGame t hx, PMF.pure_apply_of_ne _ _ (Ne.symm hxy)]
  simp [hz]

/-- The `(k - 1)`-connection graph of the 3-player GHZ game is totally disconnected, so its
spectral gap is `0` ([DinurHarshaVenkatYuen2017, Section 1.2, p. 8]). -/
@[simp, scoped grind =]
theorem connectionSpectralGap_ghzGame : ghzGame.connectionSpectralGap = 0 := by
  have hnt : ghzGame.questions.support.Nontrivial :=
    ⟨![true, false, false], (mem_support_ghzGame_iff _).mpr (by decide),
      ![false, true, false], (mem_support_ghzGame_iff _).mpr (by decide),
      fun h => Bool.noConfusion (congrFun h 0)⟩
  obtain ⟨⟨f, hmean, hpos⟩⟩ :=
    Probability.MarkovChain.nonempty_meanZeroPos_of_support_nontrivial hnt
  have hdir0 : ghzGame.connectionChain.dirichletForm ghzGame.questions f = 0 := by
    rw [Probability.MarkovChain.dirichletForm_eq_sum]
    suffices h : ∑ x, ∑ y, (ghzGame.questions x).toReal * (ghzGame.connectionChain x y).toReal *
        (f x - f y) ^ 2 = 0 by rw [h, mul_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x ∈ ghzGame.questions.support
    · by_cases hxy : x = y
      · simp [hxy]
      · simp [connectionChain_ghzGame_eq_zero hx hxy]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  have hpoinc := ghzGame.connectionChain.spectralGap_mul_le_dirichletForm ghzGame.questions f
  rw [hmean, hdir0] at hpoinc
  simp only [sub_zero] at hpoinc
  exact le_antisymm (nonpos_of_mul_nonpos_left hpoinc hpos) ghzGame.connectionSpectralGap_nonneg

/-- The 3-player GHZ game is not `(k - 1)`-connected
([DinurHarshaVenkatYuen2017, Section 1.2, p. 8]). -/
theorem not_isConnected_ghzGame : ¬ ghzGame.IsConnected := by
  intro hconn
  obtain ⟨es, hwalk, hQ⟩ := hconn ![true, false, false]
    ((mem_support_ghzGame_iff _).mpr (by decide)) ![false, true, false]
    ((mem_support_ghzGame_iff _).mpr (by decide))
  have hstay : ∀ {l : List ((Fin 3 → Bool) × (Fin 3 → Bool))} {a b : Fin 3 → Bool},
      Probability.MarkovChain.IsWalk l a b → a ∈ ghzGame.questions.support →
      (∀ e ∈ l, 0 < (ghzGame.questions e.1).toReal * (ghzGame.connectionChain e.1 e.2).toReal) →
      a = b := by
    intro l
    induction l with
    | nil => exact fun hw _ _ => hw
    | cons e l ih =>
      rintro a b ⟨rfl, htail⟩ ha hQl
      have huv : e.1 = e.2 := by_contra fun hne => by
        simpa [connectionChain_ghzGame_eq_zero ha hne] using hQl e List.mem_cons_self
      exact huv.trans (ih htail (huv ▸ ha) fun q hq => hQl q (List.mem_cons_of_mem _ hq))
  exact Bool.noConfusion (congrFun (hstay hwalk ((mem_support_ghzGame_iff _).mpr (by decide)) hQ) 0)

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Boundary witness exercising the exact `k = 1` free-game gap `1`, the `α = 1 / 2` anchored
spectral-gap lower bound on `ghzGame`, complete-support connectedness, and GHZ disconnectedness. -/
private example :
    let G1 : KPlayerGame (Fin 1) (fun _ => Bool) (fun _ => Bool) :=
      { questions := Probability.PMF.pi fun _ => Probability.PMF.uniformOfFintype Bool
        accepts := fun q a => q 0 = a 0 }
    G1.connectionSpectralGap = 1 ∧
    G1.IsConnected ∧
    (1 / 144 : ℝ) ≤ (ghzGame.anchored ⟨1 / 2, by norm_num, by norm_num⟩).connectionSpectralGap ∧
    ghzGame.connectionSpectralGap = 0 ∧
    ¬ ghzGame.IsConnected := by
  intro G1
  have hfree : G1.IsFreeGame := (G1.isFreeGame_iff_exists_pi).mpr ⟨_, rfl⟩
  have hcs : G1.HasCompleteSupport := G1.hasCompleteSupport_iff.mpr fun q => by
    rw [show G1.questions = _ from rfl, Probability.PMF.mem_support_pi_iff]
    intro i
    simp
  have hmem := G1.hasCompleteSupport_iff.mp hcs
  have hnt : G1.questions.support.Nontrivial :=
    ⟨fun _ => false, hmem _, fun _ => true, hmem _, fun h => Bool.noConfusion (congrFun h 0)⟩
  have hgap1 : G1.connectionSpectralGap = 1 := by
    simpa [Fintype.card_fin] using connectionSpectralGap_eq_one_div_card_of_isFreeGame hfree hnt
  have hanch := ghzGame.pow_div_two_mul_sq_le_connectionSpectralGap_anchored
    (α := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num)
  norm_num [Fintype.card_fin] at hanch
  exact ⟨hgap1, hcs.isConnected, hanch, connectionSpectralGap_ghzGame, not_isConnected_ghzGame⟩

end BoundaryWitnesses

end Cslib.PCP.KPlayerGame
