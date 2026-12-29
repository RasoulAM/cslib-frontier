/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Coding.SlepianWolf.Basic
import CslibFrontier.Probability.Entropy.AEP
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Union

/-!
# Slepian-Wolf coding theorem and rate region

This module completes the two-source Slepian-Wolf coding theorem for correlated i.i.d. finite
sources (following [CoverThomas2006, Section 15.4]; originally [SlepianWolf1973], with the
random-binning proof due to [Cover1975]).

Intersecting the marginal and joint weak AEP typical sets from
`CslibFrontier.Probability.Entropy.AEP` (kept as a private import so ergodic-theory dependencies
do not enter the public interface) produces `jointTypicalSet`, whose total size is at most
`2 ^ (n * (H(X, Y) + ε))` and whose fibers are bounded by `2 ^ (n * (H(X | Y) + 2 * ε))` and
`2 ^ (n * (H(Y | X) + 2 * ε))` without division by zero on zero-probability outcomes. Applying the
finite random-binning lemma `exists_binning_code` achieves every strictly interior rate pair, and
diagonalization lifts achievability to the full closed Slepian-Wolf rate region.

All entropies and rates are in base-2 bits, respecting `Cslib.Probability.PMF.conditionalEntropy`'s
`(observation, hidden)` convention (`H(Y | X) = conditionalEntropy p`,
`H(X | Y) = conditionalEntropy (p.map Prod.swap)`).

## Main definitions

* `Cslib.Probability.Coding.jointTypicalSet`: jointly `ε`-typical length-`n` block pairs.
* `Cslib.Probability.Coding.identicalFairBits`: correlated fair-bit source `(B, B)`.
* `Cslib.Probability.Coding.independentFairBits`: independent fair-bit source `(B₁, B₂)`.

## Main results

* `Cslib.Probability.Coding.card_jointTypicalSet_le`,
  `Cslib.Probability.Coding.card_filter_snd_jointTypicalSet_le`,
  `Cslib.Probability.Coding.card_filter_fst_jointTypicalSet_le`,
  `Cslib.Probability.Coding.tendsto_toOuterMeasure_compl_jointTypicalSet`: cardinality, fiber, and
  asymptotic probability bounds for `jointTypicalSet`.
* `Cslib.Probability.Coding.slepianWolfAchievable_of_strict`: strict-slack achievability via
  random binning on `jointTypicalSet`.
* `Cslib.Probability.Coding.slepianWolfAchievable_of_forall_pos`,
  `Cslib.Probability.Coding.slepianWolfAchievable_of_mem_slepianWolfRegion`: diagonalization to
  the closed boundary of the rate region.
* `Cslib.Probability.Coding.slepianWolfAchievable_iff`,
  `Cslib.Probability.Coding.slepianWolfAchievableRegion_eq`,
  `Cslib.Probability.Coding.isClosed_slepianWolfAchievableRegion`: full Slepian-Wolf coding
  theorem (following [CoverThomas2006, Section 15.4]).
* `Cslib.Probability.Coding.slepianWolfAchievable_map_graph_iff`,
  `Cslib.Probability.Coding.slepianWolfAchievable_identicalFairBits_iff`,
  `Cslib.Probability.Coding.slepianWolfAchievable_independentFairBits_iff`: deterministic
  side-information, identical fair-bit, and independent fair-bit clients.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  Section 15.4.
* [D. Slepian and J. K. Wolf, *Noiseless Coding of Correlated Information
  Sources*][SlepianWolf1973], IEEE Trans. Inform. Theory 19(4), pp. 471-480, 1973.
* [T. M. Cover, *A Proof of the Data Compression Theorem of Slepian and Wolf for Ergodic
  Sources*][Cover1975], IEEE Trans. Inform. Theory 21(2), pp. 226-228, 1975.
-/

public section

namespace Cslib.Probability.Coding

open Cslib.Probability Cslib.Probability.PMF Filter Topology
open scoped BigOperators ENNReal

variable {α β : Type*}

/-! ### Jointly typical block pairs -/

/-- Jointly `ε`-typical length-`n` block pairs `(x, y)` for i.i.d. draws from `p`: `x` is
`ε`-typical for `p.map Prod.fst`, `y` is `ε`-typical for `p.map Prod.snd`, and `i ↦ (x i, y i)`
is `ε`-typical for `p`. -/
noncomputable def jointTypicalSet [Finite α] [Finite β] (p : PMF (α × β)) (n : ℕ) (ε : ℝ) :
    Finset ((Fin n → α) × (Fin n → β)) :=
  open Classical in
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  Finset.univ.filter fun z =>
    z.1 ∈ (StationarySource.iid (p.map Prod.fst)).typicalSet n ε ∧
    z.2 ∈ (StationarySource.iid (p.map Prod.snd)).typicalSet n ε ∧
    (fun i => (z.1 i, z.2 i)) ∈ (StationarySource.iid p).typicalSet n ε

/-- Membership in `jointTypicalSet p n ε` is the three-way exponential probability sandwich for
the first marginal, second marginal, and joint block laws. -/
theorem mem_jointTypicalSet [Finite α] [Finite β] {p : PMF (α × β)} {n : ℕ} {ε : ℝ}
    {z : (Fin n → α) × (Fin n → β)} :
    z ∈ jointTypicalSet p n ε ↔
      ((2 : ℝ) ^ (-((n : ℝ) * (entropy (p.map Prod.fst) + ε))) ≤
          (PMF.iid (p.map Prod.fst) n z.1).toReal ∧
        (PMF.iid (p.map Prod.fst) n z.1).toReal ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropy (p.map Prod.fst) - ε)))) ∧
      ((2 : ℝ) ^ (-((n : ℝ) * (entropy (p.map Prod.snd) + ε))) ≤
          (PMF.iid (p.map Prod.snd) n z.2).toReal ∧
        (PMF.iid (p.map Prod.snd) n z.2).toReal ≤
          (2 : ℝ) ^ (-((n : ℝ) * (entropy (p.map Prod.snd) - ε)))) ∧
      ((2 : ℝ) ^ (-((n : ℝ) * (entropy p + ε))) ≤ (jointBlock p n z).toReal ∧
        (jointBlock p n z).toReal ≤ (2 : ℝ) ^ (-((n : ℝ) * (entropy p - ε)))) := by
  classical
  rcases z with ⟨x, y⟩
  simp only [jointTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and,
    StationarySource.mem_typicalSet, StationarySource.iid_block, StationarySource.entropyRate_iid,
    jointBlock_apply]

/-- Swapping coordinates preserves joint typicality under `p.map Prod.swap`. -/
@[simp, scoped grind =]
theorem mem_jointTypicalSet_swap [Finite α] [Finite β] (p : PMF (α × β)) (n : ℕ) (ε : ℝ)
    (z : (Fin n → α) × (Fin n → β)) :
    z.swap ∈ jointTypicalSet (p.map Prod.swap) n ε ↔ z ∈ jointTypicalSet p n ε := by
  have hfst : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := map_map_eq_map p fun _ => rfl
  have hsnd : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := map_map_eq_map p fun _ => rfl
  have hent : entropy (p.map Prod.swap) = entropy p :=
    entropy_map_of_injective p Prod.swap_injective
  have hjb : jointBlock (p.map Prod.swap) n z.swap = jointBlock p n z := by
    rw [← jointBlock_map_swap]
    exact map_apply_of_injective (jointBlock p n) Prod.swap_injective z
  simp only [mem_jointTypicalSet, hfst, hsnd, hent, hjb, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- Total cardinality of the jointly typical set: `|jointTypicalSet p n ε| ≤ 2 ^ (n (H(X, Y) + ε))`.
-/
theorem card_jointTypicalSet_le [Finite α] [Finite β] (p : PMF (α × β)) (n : ℕ) (ε : ℝ) :
    ((jointTypicalSet p n ε).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (entropy p + ε)) := by
  classical
  have hle : (jointTypicalSet p n ε).card ≤ ((StationarySource.iid p).typicalSet n ε).card := by
    refine Finset.card_le_card_of_injOn (fun z i => (z.1 i, z.2 i)) ?_ ?_
    · intro z hz
      simp only [jointTypicalSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz ⊢
      exact hz.2.2
    · intro z₁ _ z₂ _ h
      exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
        (funext fun i => congrArg Prod.snd (congrFun h i))
  refine (Nat.cast_le.mpr hle).trans ?_
  simpa only [StationarySource.entropyRate_iid] using
    (StationarySource.iid p).card_typicalSet_le n ε

/-- Fiber bound over a fixed second block `y`:
`|{x | (x, y) ∈ jointTypicalSet p n ε}| ≤ 2 ^ (n (H(X | Y) + 2 ε))`. -/
theorem card_filter_snd_jointTypicalSet_le [Finite α] [Finite β] [DecidableEq β]
    (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (y : Fin n → β) :
    (((jointTypicalSet p n ε).filter fun z => z.2 = y).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (conditionalEntropy (p.map Prod.swap) + 2 * ε)) := by
  set F := (jointTypicalSet p n ε).filter fun z => z.2 = y
  rcases F.eq_empty_or_nonempty with hF | ⟨z₀, hz₀⟩
  · rw [hF, Finset.card_empty, Nat.cast_zero]
    positivity
  · let := Fintype.ofFinite α
    let := Fintype.ofFinite β
    obtain ⟨hz₀T, hz₀y⟩ := Finset.mem_filter.mp hz₀
    obtain ⟨_, ⟨_, hy_ub⟩, _⟩ := mem_jointTypicalSet.mp hz₀T
    rw [hz₀y] at hy_ub
    have hsum : (F.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (entropy p + ε))) ≤
        (PMF.iid (p.map Prod.snd) n y).toReal :=
      calc (F.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (entropy p + ε)))
          = ∑ _z ∈ F, (2 : ℝ) ^ (-((n : ℝ) * (entropy p + ε))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ F, (jointBlock p n z).toReal := Finset.sum_le_sum fun z hz => by
            obtain ⟨_, _, hjb, _⟩ := mem_jointTypicalSet.mp (Finset.mem_filter.mp hz).1
            exact hjb
        _ ≤ ∑ z : (Fin n → α) × (Fin n → β),
              if y = z.2 then (jointBlock p n z).toReal else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ =>
              ENNReal.toReal_nonneg
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.symm⟩
        _ = (PMF.iid (p.map Prod.snd) n y).toReal := by
            rw [← map_apply_toReal (jointBlock p n) Prod.snd y, jointBlock_map_snd]
    have hmul := mul_le_mul_of_nonneg_right (hsum.trans hy_ub)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (entropy p + ε)))
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add two_pos] at hmul
    refine hmul.trans_eq (congrArg ((2 : ℝ) ^ ·) ?_)
    have hH : conditionalEntropy (p.map Prod.swap) = entropy p - entropy (p.map Prod.snd) := by
      rw [conditionalEntropy, entropy_map_of_injective p Prod.swap_injective,
        show (p.map Prod.swap).map Prod.fst = p.map Prod.snd from map_map_eq_map p fun _ => rfl]
    rw [hH]
    ring

/-- Fiber bound over a fixed first block `x`:
`|{y | (x, y) ∈ jointTypicalSet p n ε}| ≤ 2 ^ (n (H(Y | X) + 2 ε))`. -/
theorem card_filter_fst_jointTypicalSet_le [Finite α] [Finite β] [DecidableEq α]
    (p : PMF (α × β)) (n : ℕ) (ε : ℝ) (x : Fin n → α) :
    (((jointTypicalSet p n ε).filter fun z => z.1 = x).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (conditionalEntropy p + 2 * ε)) := by
  have hcard :
      ((jointTypicalSet p n ε).filter fun z => z.1 = x).card =
        ((jointTypicalSet (p.map Prod.swap) n ε).filter fun z => z.2 = x).card := by
    refine Finset.card_bij (fun z _ => z.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
    · intro z hz
      obtain ⟨hzT, hzx⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(mem_jointTypicalSet_swap p n ε z).mpr hzT, hzx⟩
    · intro z hz
      obtain ⟨hzT, hzx⟩ := Finset.mem_filter.mp hz
      refine ⟨z.swap, Finset.mem_filter.mpr ⟨?_, hzx⟩, Prod.swap_swap z⟩
      exact (mem_jointTypicalSet_swap p n ε z.swap).mp (by simpa only [Prod.swap_swap] using hzT)
  rw [hcard]
  simpa only [map_map_eq_self p Prod.swap_swap] using
    card_filter_snd_jointTypicalSet_le (p.map Prod.swap) n ε x

/-- Monotonicity of single-source typical sets in the tolerance `ε`. -/
private theorem typicalSet_subset_of_le {γ : Type*} [Finite γ] (S : StationarySource γ)
    (n : ℕ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : S.typicalSet n ε₁ ⊆ S.typicalSet n ε₂ := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := S.mem_typicalSet.mp hx
  refine S.mem_typicalSet.mpr ⟨?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans hlo
    nlinarith [n.cast_nonneg (α := ℝ)]
  · refine hhi.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    nlinarith [n.cast_nonneg (α := ℝ)]

/-- The atypical probability of an i.i.d. source tends to `0` for every fixed `ε > 0`. -/
private theorem tendsto_toOuterMeasure_compl_iid_typicalSet {γ : Type*} [Finite γ]
    (q : PMF γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
        ((PMF.iid q n).toOuterMeasure
          (((StationarySource.iid q).typicalSet n ε : Set (Fin n → γ))ᶜ)).toReal)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (StationarySource.eventually_lt_iid_typicalSet q hη)
  refine ⟨N₀, fun n hn => ?_⟩
  have hsub : ((StationarySource.iid q).typicalSet n ε : Set (Fin n → γ))ᶜ ⊆
      ((StationarySource.iid q).typicalSet n η : Set (Fin n → γ))ᶜ :=
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      (typicalSet_subset_of_le (StationarySource.iid q) n (min_le_left ε δ)))
  have hmono :
      ((PMF.iid q n).toOuterMeasure
        (((StationarySource.iid q).typicalSet n ε : Set (Fin n → γ))ᶜ)).toReal ≤
      ((PMF.iid q n).toOuterMeasure
        (((StationarySource.iid q).typicalSet n η : Set (Fin n → γ))ᶜ)).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((PMF.iid q n).toOuterMeasure.mono hsub)
  have hadd := toOuterMeasure_toReal_add_compl (PMF.iid q n)
    ((StationarySource.iid q).typicalSet n η : Set (Fin n → γ))
  have hlt := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith [min_le_right ε δ]

/-- For every `ε > 0`, the probability that `(X^n, Y^n)` fails to be jointly `ε`-typical tends to
`0` as `n → ∞`. -/
theorem tendsto_toOuterMeasure_compl_jointTypicalSet [Finite α] [Finite β] (p : PMF (α × β))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
        ((jointBlock p n).toOuterMeasure
          ((jointTypicalSet p n ε : Set ((Fin n → α) × (Fin n → β)))ᶜ)).toReal)
      atTop (𝓝 0) := by
  have h1 := tendsto_toOuterMeasure_compl_iid_typicalSet (p.map Prod.fst) hε
  have h2 := tendsto_toOuterMeasure_compl_iid_typicalSet (p.map Prod.snd) hε
  have h3 := tendsto_toOuterMeasure_compl_iid_typicalSet p hε
  have hsum : Tendsto (fun n : ℕ =>
      ((PMF.iid (p.map Prod.fst) n).toOuterMeasure
          (((StationarySource.iid (p.map Prod.fst)).typicalSet n ε : Set _)ᶜ)).toReal +
      ((PMF.iid (p.map Prod.snd) n).toOuterMeasure
          (((StationarySource.iid (p.map Prod.snd)).typicalSet n ε : Set _)ᶜ)).toReal +
      ((PMF.iid p n).toOuterMeasure
          (((StationarySource.iid p).typicalSet n ε : Set _)ᶜ)).toReal) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun n => ?_)
  set A₁ : Set ((Fin n → α) × (Fin n → β)) :=
    Prod.fst ⁻¹' ((StationarySource.iid (p.map Prod.fst)).typicalSet n ε : Set _)ᶜ
  set A₂ : Set ((Fin n → α) × (Fin n → β)) :=
    Prod.snd ⁻¹' ((StationarySource.iid (p.map Prod.snd)).typicalSet n ε : Set _)ᶜ
  set A₃ : Set ((Fin n → α) × (Fin n → β)) :=
    (fun z i => (z.1 i, z.2 i)) ⁻¹' ((StationarySource.iid p).typicalSet n ε : Set _)ᶜ
  have hcov : ∀ z ∈ (jointTypicalSet p n ε : Set ((Fin n → α) × (Fin n → β)))ᶜ,
      z ∈ A₁ ∪ A₂ ∨ z ∈ A₃ := by
    intro z hz
    simp only [Set.mem_compl_iff, Finset.mem_coe, jointTypicalSet, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and_or] at hz
    rcases hz with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hbound := (toOuterMeasure_toReal_le_add (jointBlock p n) hcov).trans
    (add_le_add
      (toOuterMeasure_toReal_le_add (jointBlock p n) (E := A₁ ∪ A₂) (s := A₁) (t := A₂)
        fun _ h => h) le_rfl)
  simpa only [A₁, A₂, A₃, ← PMF.toOuterMeasure_map_apply, jointBlock_map_fst,
    jointBlock_map_snd, jointBlock_map_pair] using hbound

/-! ### Strict-slack achievability via random binning -/

/-- Rounding down a real `x ≥ 1` loses at most a factor of `2`: `x / 2 ≤ ⌊x⌋₊`. -/
private theorem half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases h2 : x < 2
  · exact (by linarith : x / 2 ≤ 1).trans (Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx))
  · linarith [Nat.sub_one_lt_floor x]

/-- Exponent-difference comparison `(2 ^ (n * a)) / (2 ^ (n * b)) ≤ (2 ^ c) ^ n` when `a - b ≤ c`.
-/
private theorem rpow_div_rpow_le_pow {n : ℕ} {a b c : ℝ} (h : a - b ≤ c) :
    (2 : ℝ) ^ ((n : ℝ) * a) / (2 : ℝ) ^ ((n : ℝ) * b) ≤ ((2 : ℝ) ^ c) ^ n := by
  rw [← Real.rpow_sub two_pos, ← mul_sub, ← Real.rpow_natCast ((2 : ℝ) ^ c) n,
    ← Real.rpow_mul two_pos.le, mul_comm c (n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h n.cast_nonneg)

/-- Ratio bound for floor-rounded exponential counts:
`⌊2 ^ (n * a)⌋₊ / ⌊2 ^ (n * b)⌋₊ ≤ 2 * (2 ^ c) ^ n` when `0 ≤ b` and `a - b ≤ c`. -/
private theorem natFloor_rpow_div_le {n : ℕ} {a b c : ℝ} (hb : 0 ≤ b) (hab : a - b ≤ c) :
    ((⌊(2 : ℝ) ^ ((n : ℝ) * a)⌋₊ : ℝ) / (⌊(2 : ℝ) ^ ((n : ℝ) * b)⌋₊ : ℝ)) ≤
      2 * ((2 : ℝ) ^ c) ^ n := by
  have hle : ((⌊(2 : ℝ) ^ ((n : ℝ) * a)⌋₊ : ℝ) / (⌊(2 : ℝ) ^ ((n : ℝ) * b)⌋₊ : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * a) / ((2 : ℝ) ^ ((n : ℝ) * b) / 2) :=
    div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity)
      (half_le_natFloor (Real.one_le_rpow one_le_two (by positivity)))
  rw [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (rpow_div_rpow_le_pow hab) (by norm_num))

/-- Floor-rounded message counts `M n = ⌊2 ^ (n * R)⌋₊` have extended-real rate limsup at most `R`.
-/
private theorem limsup_logb_natFloor_rpow_le {R : ℝ} (hR : 0 ≤ R) :
    Filter.limsup (fun n : ℕ => ((Real.logb 2 (⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) / n : ℝ) : EReal))
      Filter.atTop ≤ (R : EReal) := by
  have hle : ∀ n : ℕ, Real.logb 2 (⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) / n ≤ R := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [Nat.cast_zero, div_zero] using hR
    · have hpos : (0 : ℝ) < (⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) := by
        exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow one_le_two (by positivity))
      have hlog : Real.logb 2 (⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) ≤ (n : ℝ) * R :=
        (Real.logb_le_logb_of_le one_lt_two hpos (Nat.floor_le (by positivity))).trans_eq
          (Real.logb_rpow two_pos (by norm_num))
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hlog.trans_eq (mul_comm _ _))
  rw [Filter.limsup_le_iff']
  exact fun b hb =>
    Filter.Eventually.of_forall fun n => (EReal.coe_le_coe_iff.mpr (hle n)).trans hb.le

/-- One block-length step of strict-slack random binning: there exists a deterministic code of
sizes `⌊2 ^ (n * R_X)⌋₊` and `⌊2 ^ (n * R_Y)⌋₊` with error at most
`Pr[(X^n, Y^n) ∉ jointTypicalSet p n ε] + 8 * (2 ^ (-(Δ / 2))) ^ n`. -/
private theorem exists_code_of_strict_step [Finite α] [Finite β] (p : PMF (α × β))
    {R_X R_Y Δ : ℝ} (hΔ : 0 ≤ Δ) (hRX : 0 ≤ R_X) (hRY : 0 ≤ R_Y)
    (hX : conditionalEntropy (p.map Prod.swap) + Δ ≤ R_X)
    (hY : conditionalEntropy p + Δ ≤ R_Y)
    (hXY : entropy p + Δ ≤ R_X + R_Y) (n : ℕ) :
    ∃ c : SlepianWolfCode α β n ⌊(2 : ℝ) ^ ((n : ℝ) * R_X)⌋₊ ⌊(2 : ℝ) ^ ((n : ℝ) * R_Y)⌋₊,
      c.errProb p ≤
        ((jointBlock p n).toOuterMeasure
          ((jointTypicalSet p n (Δ / 4) : Set ((Fin n → α) × (Fin n → β)))ᶜ)).toReal +
          8 * ((2 : ℝ) ^ (-(Δ / 2))) ^ n := by
  classical
  set ε : ℝ := Δ / 4
  set M : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * R_X)⌋₊
  set N : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * R_Y)⌋₊
  obtain ⟨f, g, dec, herr⟩ := exists_binning_code (M := M) (N := N) (jointBlock p n)
    (jointTypicalSet p n ε)
    (fun y => Nat.le_floor (card_filter_snd_jointTypicalSet_le p n ε y))
    (fun x => Nat.le_floor (card_filter_fst_jointTypicalSet_le p n ε x))
    (Nat.floor_pos.mpr (Real.one_le_rpow one_le_two (by positivity)))
    (Nat.floor_pos.mpr (Real.one_le_rpow one_le_two (by positivity)))
  refine ⟨⟨f, g, dec⟩, herr.trans ?_⟩
  have hAM := natFloor_rpow_div_le (n := n) (a := conditionalEntropy (p.map Prod.swap) + 2 * ε)
    (b := R_X) (c := -(Δ / 2)) hRX (by simp only [ε]; linarith)
  have hBN := natFloor_rpow_div_le (n := n) (a := conditionalEntropy p + 2 * ε)
    (b := R_Y) (c := -(Δ / 2)) hRY (by simp only [ε]; linarith)
  have hMN : (2 : ℝ) ^ ((n : ℝ) * (R_X + R_Y)) / 4 ≤ (M : ℝ) * N := by
    have hmul := mul_le_mul
      (half_le_natFloor (Real.one_le_rpow one_le_two (mul_nonneg n.cast_nonneg hRX)))
      (half_le_natFloor (Real.one_le_rpow one_le_two (mul_nonneg n.cast_nonneg hRY)))
      (by positivity) (by positivity)
    exact le_of_eq_of_le (by rw [mul_add, Real.rpow_add two_pos]; ring) hmul
  have hTMN : ((jointTypicalSet p n ε).card : ℝ) / ((M : ℝ) * N) ≤
      4 * ((2 : ℝ) ^ (-(Δ / 2))) ^ n := by
    have hle := div_le_div₀ (by positivity) (card_jointTypicalSet_le p n ε) (by positivity) hMN
    rw [div_div_eq_mul_div, mul_comm _ (4 : ℝ), mul_div_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (rpow_div_rpow_le_pow (by simp only [ε]; linarith)) (by norm_num))
  linarith

/-- **Strict-slack Slepian-Wolf achievability**: every interior rate pair satisfying
`R_X > H(X | Y)`, `R_Y > H(Y | X)`, and `R_X + R_Y > H(X, Y)` is achievable. -/
theorem slepianWolfAchievable_of_strict [Finite α] [Finite β] (p : PMF (α × β)) {R_X R_Y : ℝ}
    (hX : conditionalEntropy (p.map Prod.swap) < R_X)
    (hY : conditionalEntropy p < R_Y)
    (hXY : entropy p < R_X + R_Y) :
    SlepianWolfAchievable p R_X R_Y := by
  set Δ : ℝ := min (min (R_X - conditionalEntropy (p.map Prod.swap)) (R_Y - conditionalEntropy p))
    (R_X + R_Y - entropy p)
  have hΔ : 0 < Δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hRX : 0 ≤ R_X := (conditionalEntropy_nonneg (p.map Prod.swap)).trans hX.le
  have hRY : 0 ≤ R_Y := (conditionalEntropy_nonneg p).trans hY.le
  have h12 : Δ ≤ min (R_X - conditionalEntropy (p.map Prod.swap)) (R_Y - conditionalEntropy p) :=
    min_le_left _ _
  choose c hc using fun n => exists_code_of_strict_step p hΔ.le hRX hRY
    (by linarith [h12.trans (min_le_left _ _)]) (by linarith [h12.trans (min_le_right _ _)])
    (by linarith [min_le_right (min (R_X - conditionalEntropy (p.map Prod.swap))
      (R_Y - conditionalEntropy p)) (R_X + R_Y - entropy p)]) n
  refine ⟨fun n => ⌊(2 : ℝ) ^ ((n : ℝ) * R_X)⌋₊, fun n => ⌊(2 : ℝ) ^ ((n : ℝ) * R_Y)⌋₊, c,
    fun _ => Nat.floor_pos.mpr (Real.one_le_rpow one_le_two (by positivity)),
    fun _ => Nat.floor_pos.mpr (Real.one_le_rpow one_le_two (by positivity)),
    limsup_logb_natFloor_rpow_le hRX, limsup_logb_natFloor_rpow_le hRY, ?_⟩
  have hpow : Tendsto (fun n : ℕ => 8 * ((2 : ℝ) ^ (-(Δ / 2))) ^ n) atTop (𝓝 0) := by
    have hlt : (2 : ℝ) ^ (-(Δ / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul 8
  have hub :=
    (tendsto_toOuterMeasure_compl_jointTypicalSet p (ε := Δ / 4) (by positivity)).add hpow
  rw [add_zero] at hub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun n => (c n).errProb_nonneg p) (Eventually.of_forall hc)

/-! ### Diagonalization to the closed boundary -/

/-- Strictly increasing threshold sequence dominating `N₀`. -/
private def diagThresh (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | k + 1 => max (diagThresh N₀ k + 1) (N₀ (k + 1))

private theorem diagThresh_strictMono (N₀ : ℕ → ℕ) : StrictMono (diagThresh N₀) :=
  strictMono_nat_of_lt_succ fun _ => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private theorem le_diagThresh (N₀ : ℕ → ℕ) : ∀ k, N₀ k ≤ diagThresh N₀ k
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- Active diagonal stage at block length `n`: the largest `k ≤ n` with `diagThresh N₀ k ≤ n`,
or `0` before the initial threshold. -/
private def diagIdx (N₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  let S := (Finset.range (n + 1)).filter fun k => diagThresh N₀ k ≤ n
  if h : S.Nonempty then S.max' h else 0

private theorem diagIdx_spec (N₀ : ℕ → ℕ) {K n : ℕ} (hn : diagThresh N₀ K ≤ n) :
    K ≤ diagIdx N₀ n ∧ N₀ (diagIdx N₀ n) ≤ n := by
  set S := (Finset.range (n + 1)).filter fun k => diagThresh N₀ k ≤ n
  have hKmem : K ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (((diagThresh_strictMono N₀).id_le K).trans hn)), hn⟩
  have hne : S.Nonempty := ⟨K, hKmem⟩
  have hidx : diagIdx N₀ n = S.max' hne := by simp only [diagIdx, S, dite_eq_left hne]
  rw [hidx]
  exact ⟨Finset.le_max' S K hKmem,
    (le_diagThresh N₀ _).trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩

/-- Extract a single diagonalization stage at slack `δ > 0` from achievability at
`(R_X + δ / 2, R_Y + δ / 2)`. -/
private theorem exists_diag_stage {p : PMF (α × β)} {R_X R_Y δ : ℝ} (hδ : 0 < δ)
    (h : SlepianWolfAchievable p (R_X + δ / 2) (R_Y + δ / 2)) :
    ∃ (N₀ : ℕ) (M N : ℕ → ℕ) (c : ∀ n, SlepianWolfCode α β n (M n) (N n)),
      (∀ n, 0 < M n) ∧ (∀ n, 0 < N n) ∧
      ∀ n, N₀ ≤ n →
        Real.logb 2 (M n) / n ≤ R_X + δ ∧
        Real.logb 2 (N n) / n ≤ R_Y + δ ∧
        (c n).errProb p ≤ δ := by
  obtain ⟨M, N, c, hM, hN, hRX, hRY, herr⟩ := h
  have hevX : ∀ᶠ n : ℕ in atTop, Real.logb 2 (M n) / n ≤ R_X + δ := by
    simpa only [add_assoc, add_halves] using
      (limsup_coe_le_iff _ (R_X + δ / 2)).mp hRX (δ / 2) (half_pos hδ)
  have hevY : ∀ᶠ n : ℕ in atTop, Real.logb 2 (N n) / n ≤ R_Y + δ := by
    simpa only [add_assoc, add_halves] using
      (limsup_coe_le_iff _ (R_Y + δ / 2)).mp hRY (δ / 2) (half_pos hδ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hevX.and (hevY.and (herr.eventually (gt_mem_nhds hδ))))
  exact ⟨N₀, M, N, c, hM, hN, fun n hn =>
    let ⟨h1, h2, h3⟩ := hN₀ n hn
    ⟨h1, h2, h3.le⟩⟩

/-- **Diagonalization (closedness of achievability)**: if `(R_X + ε, R_Y + ε)` is achievable for
every `ε > 0`, then `(R_X, R_Y)` itself is achievable. -/
theorem slepianWolfAchievable_of_forall_pos {p : PMF (α × β)} {R_X R_Y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → SlepianWolfAchievable p (R_X + ε) (R_Y + ε)) :
    SlepianWolfAchievable p R_X R_Y := by
  have hstage : ∀ k : ℕ,
      ∃ (N₀ : ℕ) (M N : ℕ → ℕ) (c : ∀ n, SlepianWolfCode α β n (M n) (N n)),
        (∀ n, 0 < M n) ∧ (∀ n, 0 < N n) ∧
        ∀ n, N₀ ≤ n →
          Real.logb 2 (M n) / n ≤ R_X + 1 / ((k : ℝ) + 1) ∧
          Real.logb 2 (N n) / n ≤ R_Y + 1 / ((k : ℝ) + 1) ∧
          (c n).errProb p ≤ 1 / ((k : ℝ) + 1) :=
    fun k => exists_diag_stage (by positivity) (h (1 / ((k : ℝ) + 1) / 2) (by positivity))
  choose N₀ M N c hM hN hgood using hstage
  let idx := diagIdx N₀
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n, diagThresh N₀ K ≤ n →
      Real.logb 2 (M (idx n) n) / n ≤ R_X + ε ∧
      Real.logb 2 (N (idx n) n) / n ≤ R_Y + ε ∧
      (c (idx n) n).errProb p < ε := by
    intro ε hε
    refine ⟨⌈ε⁻¹⌉₊, fun n hn => ?_⟩
    obtain ⟨hK, hNn⟩ := diagIdx_spec N₀ hn
    obtain ⟨h1, h2, h3⟩ := hgood (idx n) n hNn
    have hKε : (1 : ℝ) / ((idx n : ℝ) + 1) < ε := by
      have hlt : ε⁻¹ < (idx n : ℝ) + 1 :=
        lt_of_le_of_lt ((Nat.le_ceil _).trans (by exact_mod_cast hK)) (lt_add_one _)
      rw [one_div, inv_lt_comm₀ (by positivity) hε]
      exact hlt
    exact ⟨by linarith, by linarith, lt_of_le_of_lt h3 hKε⟩
  refine ⟨fun n => M (idx n) n, fun n => N (idx n) n, fun n => c (idx n) n,
    fun n => hM (idx n) n, fun n => hN (idx n) n, ?_, ?_, ?_⟩
  · exact (limsup_coe_le_iff _ R_X).mpr fun ε hε =>
      let ⟨K, hK⟩ := hbound ε hε
      eventually_atTop.mpr ⟨diagThresh N₀ K, fun n hn => (hK n hn).1⟩
  · exact (limsup_coe_le_iff _ R_Y).mpr fun ε hε =>
      let ⟨K, hK⟩ := hbound ε hε
      eventually_atTop.mpr ⟨diagThresh N₀ K, fun n hn => (hK n hn).2.1⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hbound ε hε
    refine ⟨diagThresh N₀ K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((c (idx n) n).errProb_nonneg p)]
    exact (hK n hn).2.2

/-- **Achievability of the closed Slepian-Wolf region**: every rate pair in `slepianWolfRegion p`
is achievable, including boundary and corner points. -/
theorem slepianWolfAchievable_of_mem_slepianWolfRegion [Finite α] [Finite β] (p : PMF (α × β))
    {R_X R_Y : ℝ} (h : (R_X, R_Y) ∈ slepianWolfRegion p) :
    SlepianWolfAchievable p R_X R_Y := by
  obtain ⟨hX, hY, hXY⟩ := h
  exact slepianWolfAchievable_of_forall_pos fun ε hε =>
    slepianWolfAchievable_of_strict p (by linarith) (by linarith) (by linarith)

/-! ### Slepian-Wolf coding theorem -/

/-- **Slepian-Wolf coding theorem** (following [CoverThomas2006, Section 15.4]): a rate pair
`(R_X, R_Y)` (in bits per symbol) is achievable for i.i.d. draws from `p` iff
`(R_X, R_Y) ∈ slepianWolfRegion p`. -/
theorem slepianWolfAchievable_iff [Finite α] [Finite β] (p : PMF (α × β)) (R_X R_Y : ℝ) :
    SlepianWolfAchievable p R_X R_Y ↔ (R_X, R_Y) ∈ slepianWolfRegion p :=
  ⟨SlepianWolfAchievable.mem_slepianWolfRegion, slepianWolfAchievable_of_mem_slepianWolfRegion p⟩

/-- **Slepian-Wolf rate region characterization** (following [CoverThomas2006, Section 15.4]): the
set of achievable rate pairs equals `slepianWolfRegion p`. -/
theorem slepianWolfAchievableRegion_eq [Finite α] [Finite β] (p : PMF (α × β)) :
    slepianWolfAchievableRegion p = slepianWolfRegion p := by
  ext ⟨R_X, R_Y⟩
  exact slepianWolfAchievable_iff p R_X R_Y

/-- The Slepian-Wolf achievable region is closed in `ℝ × ℝ`. -/
theorem isClosed_slepianWolfAchievableRegion [Finite α] [Finite β] (p : PMF (α × β)) :
    IsClosed (slepianWolfAchievableRegion p) := by
  rw [slepianWolfAchievableRegion_eq]
  exact isClosed_slepianWolfRegion p

/-! ### Concrete clients and boundary witnesses -/

/-- Deterministic side-information client `Y = f(X)` for `X ~ pX`: `H(Y | X) = 0`,
`H(X | Y) = H(X) - H(f(X))`, and `H(X, Y) = H(X)`. -/
theorem slepianWolfAchievable_map_graph_iff [Finite α] [Finite β] (pX : PMF α) (f : α → β)
    (R_X R_Y : ℝ) :
    SlepianWolfAchievable (pX.map fun a => (a, f a)) R_X R_Y ↔
      entropy pX - entropy (pX.map f) ≤ R_X ∧ 0 ≤ R_Y ∧ entropy pX ≤ R_X + R_Y := by
  have hinj : Function.Injective fun a : α => (a, f a) := fun _ _ h => (Prod.mk.inj h).1
  have hent : entropy (pX.map fun a => (a, f a)) = entropy pX := entropy_map_of_injective pX hinj
  have hfst : (pX.map fun a => (a, f a)).map Prod.fst = pX := map_map_eq_self pX fun _ => rfl
  have hcondY : conditionalEntropy (pX.map fun a => (a, f a)) = 0 := by
    rw [conditionalEntropy, hent, hfst, sub_self]
  have hswap : (pX.map fun a => (a, f a)).map Prod.swap = pX.map fun a => (f a, a) :=
    map_map_eq_map pX fun _ => rfl
  have hcondX : conditionalEntropy ((pX.map fun a => (a, f a)).map Prod.swap) =
      entropy pX - entropy (pX.map f) := by
    rw [hswap, conditionalEntropy,
      entropy_map_of_injective pX (fun _ _ h => (Prod.mk.inj h).2),
      map_map_eq_map pX fun _ => rfl]
  rw [slepianWolfAchievable_iff, mem_slepianWolfRegion, hcondX, hcondY, hent]

/-- Two identical fair bits `(B, B)` for `B ~ Uniform(Bool)`. -/
@[expose] noncomputable def identicalFairBits : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => (b, b)

/-- Two independent fair bits `(B₁, B₂) ~ Uniform(Bool) × Uniform(Bool)`. -/
@[expose] noncomputable def independentFairBits : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).bind fun a => (PMF.uniformOfFintype Bool).map (a, ·)

/-- For identical fair bits, `H(X | Y) = H(Y | X) = 0` and `H(X, Y) = 1`, so either encoder may
be silent as long as `0 ≤ R_X`, `0 ≤ R_Y`, and `1 ≤ R_X + R_Y`. -/
theorem slepianWolfAchievable_identicalFairBits_iff (R_X R_Y : ℝ) :
    SlepianWolfAchievable identicalFairBits R_X R_Y ↔ 0 ≤ R_X ∧ 0 ≤ R_Y ∧ 1 ≤ R_X + R_Y := by
  simpa only [identicalFairBits, id_eq, PMF.map_id, sub_self, entropy_uniform, Fintype.card_bool,
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using
    slepianWolfAchievable_map_graph_iff (PMF.uniformOfFintype Bool) id R_X R_Y

/-- For independent fair bits, `H(X | Y) = H(Y | X) = 1` and `H(X, Y) = 2`, so both encoders need
rate at least `1`. -/
theorem slepianWolfAchievable_independentFairBits_iff (R_X R_Y : ℝ) :
    SlepianWolfAchievable independentFairBits R_X R_Y ↔ 1 ≤ R_X ∧ 1 ≤ R_Y := by
  have hH1 : entropy (PMF.uniformOfFintype Bool) = 1 := by
    simp only [entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two]
  have hent : entropy independentFairBits = 2 := by
    rw [independentFairBits, entropy_prod, hH1]
    norm_num
  have hfst : independentFairBits.map Prod.fst = PMF.uniformOfFintype Bool :=
    map_fst_bind_pair (PMF.uniformOfFintype Bool) _
  have hsnd : independentFairBits.map Prod.snd = PMF.uniformOfFintype Bool :=
    map_snd_bind_pair_const (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype Bool)
  have hcondY : conditionalEntropy independentFairBits = 1 := by
    rw [conditionalEntropy, hent, hfst, hH1]
    norm_num
  have hcondX : conditionalEntropy (independentFairBits.map Prod.swap) = 1 := by
    rw [conditionalEntropy, entropy_map_of_injective independentFairBits Prod.swap_injective,
      show (independentFairBits.map Prod.swap).map Prod.fst = independentFairBits.map Prod.snd from
        map_map_eq_map independentFairBits fun _ => rfl, hent, hsnd, hH1]
    norm_num
  rw [slepianWolfAchievable_iff, mem_slepianWolfRegion, hcondX, hcondY, hent]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, by linarith⟩

-- Corner-point witnesses for identical fair bits: either encoder can be silent.
private example : SlepianWolfAchievable identicalFairBits 0 1 :=
  (slepianWolfAchievable_identicalFairBits_iff 0 1).mpr (by norm_num)

private example : SlepianWolfAchievable identicalFairBits 1 0 :=
  (slepianWolfAchievable_identicalFairBits_iff 1 0).mpr (by norm_num)

-- Sum-rate rejection for identical fair bits: `(1/3, 1/3)` lies below `H(X, Y) = 1`.
private example : ¬ SlepianWolfAchievable identicalFairBits (1 / 3) (1 / 3) := by
  rw [slepianWolfAchievable_identicalFairBits_iff]
  norm_num

-- Independent fair bits: corner `(1, 1)` is achievable, while dropping either rate below `1` fails.
private example : SlepianWolfAchievable independentFairBits 1 1 :=
  (slepianWolfAchievable_independentFairBits_iff 1 1).mpr (by norm_num)

private example : ¬ SlepianWolfAchievable independentFairBits (1 / 2) 2 := by
  rw [slepianWolfAchievable_independentFairBits_iff]
  norm_num

private example : ¬ SlepianWolfAchievable independentFairBits 2 (1 / 2) := by
  rw [slepianWolfAchievable_independentFairBits_iff]
  norm_num

-- Asymmetric deterministic witness: `X = (B₁, B₂) ~ independentFairBits` (2 bits), `Y = X.1`
-- (1 bit), so `H(X | Y) = 1`, `H(Y | X) = 0`, `H(X, Y) = 2`; corners `(1, 1)` and `(2, 0)` are
-- achievable, while `(0, 2)` fails the individual rate bound `H(X | Y) ≤ R_X`.
private example :
    SlepianWolfAchievable (independentFairBits.map fun x => (x, x.1)) 1 1 ∧
    SlepianWolfAchievable (independentFairBits.map fun x => (x, x.1)) 2 0 ∧
    ¬ SlepianWolfAchievable (independentFairBits.map fun x => (x, x.1)) 0 2 := by
  have hH1 : entropy (PMF.uniformOfFintype Bool) = 1 := by
    simp only [entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two]
  have hH2 : entropy independentFairBits = 2 := by
    rw [independentFairBits, entropy_prod, hH1]
    norm_num
  have hfst : independentFairBits.map Prod.fst = PMF.uniformOfFintype Bool :=
    map_fst_bind_pair (PMF.uniformOfFintype Bool) _
  simp only [slepianWolfAchievable_map_graph_iff, hH2, hfst, hH1]
  norm_num

-- Constant source boundary: `(0, 0)` is achievable, negative rates are rejected.
private example : SlepianWolfAchievable (PMF.pure (false, false)) 0 0 := by
  rw [slepianWolfAchievable_iff, mem_slepianWolfRegion, conditionalEntropy, conditionalEntropy]
  simp only [PMF.map, PMF.pure_bind, Function.comp_def, entropy_pure, sub_self, add_zero, le_refl,
    and_self]

private example : ¬ SlepianWolfAchievable (PMF.pure (false, false)) (-1) 2 := by
  rw [slepianWolfAchievable_iff, mem_slepianWolfRegion]
  intro ⟨hX, _, _⟩
  linarith [conditionalEntropy_nonneg ((PMF.pure (false, false)).map Prod.swap)]

end Cslib.Probability.Coding
