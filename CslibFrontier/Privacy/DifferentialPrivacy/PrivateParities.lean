/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.Privacy.DifferentialPrivacy.PrivatePAC
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product

import CslibFrontier.MachineLearning.PACLearning.FiniteClass
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-theoretic subsample-and-solve private parity learner

This module formalizes an independent finite-sample, information-theoretic proper pure-DP learner
for the concept class of parity functions `parityClass ι := Set.range (parityOn (ι := ι))` on
`ι → Bool` (identified with dot-product parities `x ↦ x ⬝ᵥ c` via
`Cslib.BitString.dotProduct_eq_parityOn`), inspired by the subsample-and-solve parity mechanism of
Kasiviswanathan, Lee, Nissim, Raskhodnikova, and Smith and its exposition in
[Vadhan2016, §8.2, Theorem 8.5 & Claim 8.6, pp. 68–70].

**Important scope disclaimer (computational efficiency left open):** [Vadhan2016, §8.2,
Theorem 8.5] asserts that parities are *efficiently* and privately PAC learnable in polynomial time
(via Gaussian elimination and uniform affine-subspace sampling), separating efficient private PAC
learning from statistical query learning. This module works purely in the semantic `PMF`
Markov-kernel model without a machine runtime or exact-sampling cost model; accordingly, it does
**not** formalize the computational efficiency claim of [Vadhan2016, Theorem 8.5], which remains
open.

* **Consistent parity affine subspace (`consistentParities`):** for a labeled sample
  `S : LabeledSample (ι → Bool) Bool m`, `consistentParities S` is the finite set of parity index
  sets `s : Finset ι` matching every example in `S`. Replacing a single example `i` with the zero
  example `(fun _ => false, false)` drops at most one linear constraint over `𝔽₂`, so whenever
  `consistentParities S` is nonempty, its cardinality is at least half that of the zeroed-row
  consistent set (`card_consistentParities_update_zero_le_two_mul`, proved via `symmDiff` and
  `parityOn_symmDiff`).
* **Single-round subsample-and-solve mechanism (`paritySubsampleMechanism`):** given keep
  probability `p : unitInterval`:
  1. with probability `1 / 2`, output `none` (`⊥`);
  2. otherwise draw an independent `keep : Fin m → Bool` from `PMF.pi (fun _ => PMF.coin p)`,
     replace each dropped row (`keep i = false`) with `(fun _ => false, false)` (`maskSample`),
     and sample uniformly from `consistentParities (maskSample S keep)` (`uniformConsistentParity`,
     returning `none` if empty).
* **Exact pure-DP analysis (refining [Vadhan2016, §8.2, Claim 8.6]):**
  [Vadhan2016, p. 69] states Claim 8.6 as `(2ε, 0)`-DP at keep probability `p = ε` while explicitly
  noting *"We willfully identify `1 ± ε` with `e^{±ε}`, neglecting `O(ε²)` terms"*; literally,
  `(1 + p) / (1 - p) > exp (2 * p)` for every `p ∈ (0, 1)`. We prove the exact zeroed-row pointwise
  inequalities matching [Vadhan2016, Claim 8.6 proof, p. 70, eqs. (9)–(10)]
  (`one_sub_mul_le_paritySubsampleMechanism` and `paritySubsampleMechanism_le_one_add_mul`),
  yielding exact `(Real.log ((1 + p) / (1 - p)), 0)`-DP for every `p < 1`
  (`differentiallyPrivate_paritySubsampleMechanism`), the explicit upper bound
  `(2 * p / (1 - p), 0)`-DP (`differentiallyPrivate_paritySubsampleMechanism_two_div`), and exact
  `(ε, 0)`-DP for every `ε ≥ 0` at the calibrated keep probability
  `parityKeepProb ε = (exp ε - 1) / (exp ε + 1)`
  (`differentiallyPrivate_paritySubsampleMechanism_calibrated`).
* **Disjoint-block amplification (`privateParityLearner`):** splitting `t * m` examples into `t`
  disjoint blocks of size `m` via `finProdFinEquiv`, running `paritySubsampleMechanism p`
  independently on each block, and returning `parityOn (((List.finRange t).findSome? out).getD ∅)`
  is always proper (`privateParityLearner_support_subset`), preserves exact pure DP with **zero
  `t`-factor composition loss** (`differentiallyPrivate_privateParityLearner`,
  `differentiallyPrivate_privateParityLearner_calibrated`), and achieves expected excess-error
  probability at most `(2 ^ t)⁻¹ + 2 ^ |ι| * (1 - p * α) ^ m` over every distribution in
  `realizableDistributions (parityClass ι)` (`lintegral_privateParityLearner_error_le`).
* **Coupled proper private PAC headlines (`isPrivatePACLearner_privateParityLearner`,
  `isPrivatePACLearner_privateParityLearner_calibrated`):** bundle `IsPrivatePACLearner` (privacy
  and distribution-free realizable PAC accuracy) and properness (`support ⊆ parityClass ι`) for
  the exact same mechanism. At calibrated keep probability `parityKeepProb ε ≥ ε / (2 + ε)`,
  choosing `t ≥ log₂ (2 / β)` and `(2 + ε) * (|ι| * log 2 + log (2 / β)) ≤ ε * α * m` gives
  sample complexity `t * m = O(log (1 / β) * (|ι| + log (1 / β)) / (ε * α))` (for `ε ≤ 1`,
  `O(|ι| / ε)` at fixed `α, β`).

### Source-correspondence notes ([Vadhan2016, §8.2, Theorem 8.5 & Claim 8.6])

* **No runtime or sampler cost model:** polynomial-time Gaussian elimination, uniform
  affine-subspace sampling, and coin-flipping complexity are not modelled;
  [Vadhan2016, Theorem 8.5] remains open.
* **Exact vs. approximate Claim 8.6 privacy budget:** at keep probability `p ∈ (0, 1)`, exact
  privacy is `log ((1 + p) / (1 - p))` (strictly greater than `2 * p`, bounded by
  `2 * p / (1 - p)`); exact `(ε, 0)`-DP holds for all `ε ≥ 0` at
  `p = parityKeepProb ε = (exp ε - 1) / (exp ε + 1)`.
* **Fixed-parameter `IsPrivatePACLearner` vs. asymptotic single-point prediction:** inherits the
  fixed-parameter hypothesis-error model of `IsPrivatePACLearner` (`PrivatePAC.lean`), generalized
  from `Fin d → Bool` to arbitrary finite index types `ι`.
* **Amplification mechanism:** uses `t` disjoint blocks of size `m` and selects the first non-`none`
  block output (`((List.finRange t).findSome? out).getD ∅`, defaulting to `parityOn ∅`), preserving
  exact `(ε, 0)`-DP with zero `t`-factor privacy composition loss while amplifying confidence as
  `2 ^ (-t) + 2 ^ |ι| * (1 - p * α) ^ m`.

## Main definitions

* `Cslib.Privacy.parityClass`: concept class of all parity functions `parityOn s` on `ι → Bool`.
* `Cslib.Privacy.consistentParities`: finite set of parity index sets consistent with a sample.
* `Cslib.Privacy.maskSample`: zero-out dropped rows of a labeled parity sample.
* `Cslib.Privacy.uniformConsistentParity`: uniform draw from `consistentParities S`, or `none`.
* `Cslib.Privacy.paritySubsampleCore`: subsampled consistent parity draw without initial abort.
* `Cslib.Privacy.paritySubsampleMechanism`: single-round mechanism with `1 / 2` abort probability.
* `Cslib.Privacy.parityKeepProb`: calibrated keep probability `(exp ε - 1) / (exp ε + 1)` in
  `[0, 1)`.
* `Cslib.Privacy.privateParityLearner`: `t`-block disjoint-sample proper private parity learner.

## Main results

* `Cslib.Privacy.card_consistentParities_update_zero_le_two_mul`: affine-subspace halving bound.
* `Cslib.Privacy.one_sub_mul_le_paritySubsampleMechanism`,
  `Cslib.Privacy.paritySubsampleMechanism_le_one_add_mul`: exact zeroed-row ratio bounds.
* `Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism`,
  `Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism_two_div`,
  `Cslib.Privacy.differentiallyPrivate_paritySubsampleMechanism_calibrated`: single-round pure DP.
* `Cslib.Privacy.lintegral_paritySubsampleMechanism_bad_le`: single-round realizable failure bound.
* `Cslib.Privacy.privateParityLearner_support_subset`: properness of `privateParityLearner`.
* `Cslib.Privacy.differentiallyPrivate_privateParityLearner`,
  `Cslib.Privacy.differentiallyPrivate_privateParityLearner_calibrated`: zero-composition-loss DP.
* `Cslib.Privacy.lintegral_privateParityLearner_error_le`: exact multi-block failure bound.
* `Cslib.Privacy.isPrivatePACLearner_privateParityLearner`,
  `Cslib.Privacy.isPrivatePACLearner_privateParityLearner_calibrated`: coupled proper private PAC
  learning of parities over `realizableDistributions (parityClass ι)`.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §8.2 Theorem 8.5 and
  Claim 8.6 (August 9, 2016 tutorial manuscript, printed pp. 68–70 / PDF pp. 69–71; background
  only — computational efficiency is not modelled).
-/

open MeasureTheory Set
open Cslib.MachineLearning.PACLearning
open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

/-- The concept class of all parity functions `parityOn s` on `ι → Bool`. -/
@[expose] def parityClass (ι : Type*) : ConceptClass (ι → Bool) Bool :=
  Set.range (parityOn (ι := ι))

/-- The finite set of parity index sets `s : Finset ι` whose parity function agrees with every
labeled example in `S`. -/
def consistentParities {ι : Type*} [Fintype ι] {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) : Finset (Finset ι) :=
  Finset.univ.filter fun s => ∀ i : Fin m, parityOn s (S i).1 = (S i).2

/-- Membership characterization for `consistentParities`. -/
@[simp] theorem mem_consistentParities {ι : Type*} [Fintype ι] {m : ℕ}
    {S : LabeledSample (ι → Bool) Bool m} {s : Finset ι} :
    s ∈ consistentParities S ↔ ∀ i : Fin m, parityOn s (S i).1 = (S i).2 := by
  simp [consistentParities]

private theorem parityOn_const_false {ι : Type*} (s : Finset ι) :
    parityOn s (fun _ => false) = false :=
  (parityOnAddMonoidHom s).map_zero

/-- Zeroing out row `i` drops exactly the linear constraint at row `i`: `consistentParities S` is
obtained by filtering the zeroed-row consistent set on row `i`. -/
theorem consistentParities_eq_filter_update_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) :
    consistentParities S =
      (consistentParities (Function.update S i (fun _ => false, false))).filter
        fun s => parityOn s (S i).1 = (S i).2 := by
  ext s
  simp only [mem_consistentParities, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨fun j => ?_, h i⟩
    rcases eq_or_ne j i with rfl | hji
    · simp [parityOn_const_false]
    · simp [Function.update_of_ne hji, h j]
  · rintro ⟨h, hi⟩ j
    rcases eq_or_ne j i with rfl | hji
    · exact hi
    · simpa [Function.update_of_ne hji] using h j

/-- **Affine-subspace halving bound** ([Vadhan2016, §8.2, Claim 8.6 proof, p. 70]): adding one
linear parity constraint to a consistent set `V_{-i}` leaves a nonempty solution set `V` of size
at least `|V_{-i}| / 2` (equivalently `|V_{-i}| ≤ 2 * |V|`). -/
theorem card_consistentParities_update_zero_le_two_mul {ι : Type*} [Fintype ι] {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) (hne : (consistentParities S).Nonempty) :
    (consistentParities (Function.update S i (fun _ => false, false))).card ≤
      2 * (consistentParities S).card := by
  classical
  set V₀ := consistentParities (Function.update S i (fun _ => false, false))
  set V := consistentParities S
  set V' := V₀.filter fun s => ¬ parityOn s (S i).1 = (S i).2
  have hpart : V.card + V'.card = V₀.card := by
    rw [show V = V₀.filter fun s => parityOn s (S i).1 = (S i).2 from
      consistentParities_eq_filter_update_zero S i]
    exact Finset.card_filter_add_card_filter_not _
  suffices hle : V'.card ≤ V.card by omega
  rcases V'.eq_empty_or_nonempty with hempty | ⟨s₁, hs₁⟩
  · simp [hempty]
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀_mem : s₀ ∈ V₀ ∧ parityOn s₀ (S i).1 = (S i).2 := by
    rw [show V = consistentParities S from rfl, consistentParities_eq_filter_update_zero S i,
      Finset.mem_filter] at hs₀
    exact hs₀
  have hs₁_mem : s₁ ∈ V₀ ∧ parityOn s₁ (S i).1 ≠ (S i).2 := by simpa [V'] using hs₁
  let shift (s : Finset ι) : Finset ι := symmDiff s (symmDiff s₀ s₁)
  refine Finset.card_le_card_of_injOn shift (fun s hs => ?_) (fun a _ b _ hab => ?_)
  · have hs_mem : s ∈ V₀ ∧ parityOn s (S i).1 ≠ (S i).2 := by simpa [V'] using hs
    rw [Finset.mem_coe, show V = consistentParities S from rfl,
      consistentParities_eq_filter_update_zero S i, Finset.mem_filter, mem_consistentParities]
    refine ⟨fun j => ?_, ?_⟩
    · have h0 := mem_consistentParities.mp hs₀_mem.1 j
      have h1 := mem_consistentParities.mp hs₁_mem.1 j
      have hsj := mem_consistentParities.mp hs_mem.1 j
      simp only [shift, parityOn_symmDiff, h0, h1, hsj]
      cases (Function.update S i (fun _ => false, false) j).2 <;> rfl
    · simp only [shift, parityOn_symmDiff, hs₀_mem.2, Bool.eq_not_of_ne hs_mem.2,
        Bool.eq_not_of_ne hs₁_mem.2]
      cases (S i).2 <;> rfl
  · have hinv (t : Finset ι) : symmDiff (shift t) (symmDiff s₀ s₁) = t := by simp [shift]
    rw [← hinv a, ← hinv b, hab]

/-- Replace each dropped row (`keep i = false`) of a labeled parity sample with the zero example
`(fun _ => false, false)`. -/
def maskSample {ι : Type*} {m : ℕ} (S : LabeledSample (ι → Bool) Bool m)
    (keep : Fin m → Bool) : LabeledSample (ι → Bool) Bool m :=
  fun i => if keep i then S i else (fun _ => false, false)

/-- Coordinatewise specification of `maskSample`. -/
@[simp] theorem maskSample_apply {ι : Type*} {m : ℕ} (S : LabeledSample (ι → Bool) Bool m)
    (keep : Fin m → Bool) (i : Fin m) :
    maskSample S keep i = if keep i then S i else (fun _ => false, false) := by
  rfl

/-- Sample a parity index set uniformly from `consistentParities S` (returning `some s`), or
return `none` if no parity is consistent with `S`. -/
noncomputable def uniformConsistentParity {ι : Type*} [Fintype ι] {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) : PMF (Option (Finset ι)) :=
  if h : (consistentParities S).Nonempty then
    (Probability.PMF.uniformOfFinset (consistentParities S) h).map some
  else
    PMF.pure none

/-- Failure (`none`) probability of `uniformConsistentParity S`. -/
theorem uniformConsistentParity_apply_none {ι : Type*} [Fintype ι] {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) :
    uniformConsistentParity S none = if (consistentParities S).Nonempty then 0 else 1 := by
  unfold uniformConsistentParity
  split_ifs with h
  · simp [PMF.map_apply]
  · simp

/-- Output probability of `some s` under `uniformConsistentParity S` when `s` is consistent. -/
theorem uniformConsistentParity_apply_some_of_mem {ι : Type*} [Fintype ι] {m : ℕ}
    {S : LabeledSample (ι → Bool) Bool m} {s : Finset ι} (hs : s ∈ consistentParities S) :
    uniformConsistentParity S (some s) = ((consistentParities S).card : ℝ≥0∞)⁻¹ := by
  classical
  have hne : (consistentParities S).Nonempty := ⟨s, hs⟩
  unfold uniformConsistentParity
  rw [dite_eq_left hne, PMF.map_apply, tsum_eq_single s]
  · rw [ite_eq_left rfl, Probability.PMF.uniformOfFinset_apply, ite_eq_left hs]
  · intro t ht
    simp [ht.symm]

/-- Output probability of `some s` under `uniformConsistentParity S` when `s` is inconsistent. -/
theorem uniformConsistentParity_apply_some_of_notMem {ι : Type*} [Fintype ι] {m : ℕ}
    {S : LabeledSample (ι → Bool) Bool m} {s : Finset ι} (hs : s ∉ consistentParities S) :
    uniformConsistentParity S (some s) = 0 := by
  classical
  unfold uniformConsistentParity
  split_ifs with h
  · rw [PMF.map_apply, tsum_eq_single s]
    · rw [ite_eq_left rfl, Probability.PMF.uniformOfFinset_apply, ite_eq_right hs]
    · intro t ht
      simp [ht.symm]
  · simp

/-- Single-round subsampling parity solver without the initial `1 / 2` abort coin: keep each row
independently with probability `p` (zeroing dropped rows) and sample uniformly from the consistent
parity affine subspace (or return `none` if inconsistent). -/
noncomputable def paritySubsampleCore {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) : PMF (Option (Finset ι)) :=
  (Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p).bind fun keep =>
    uniformConsistentParity (maskSample S keep)

/-- Specification equation for `paritySubsampleCore`. -/
theorem paritySubsampleCore_eq_bind {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) :
    paritySubsampleCore p S =
      (Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p).bind fun keep =>
        uniformConsistentParity (maskSample S keep) := by
  rfl

/-- Single-round subsample-and-solve private parity mechanism (after [Vadhan2016, §8.2, p. 69]):
with probability `1 / 2` output `none` (`⊥`), otherwise run `paritySubsampleCore p S`. -/
noncomputable def paritySubsampleMechanism {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) : PMF (Option (Finset ι)) :=
  (Probability.PMF.uniformOfFintype Bool).bind fun pass =>
    if pass then paritySubsampleCore p S else PMF.pure none

/-- Specification equation for `paritySubsampleMechanism`. -/
theorem paritySubsampleMechanism_eq_bind {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) :
    paritySubsampleMechanism p S =
      (Probability.PMF.uniformOfFintype Bool).bind fun pass =>
        if pass then paritySubsampleCore p S else PMF.pure none := by
  rfl

/-- Failure (`none`) probability of `paritySubsampleMechanism p S`. -/
theorem paritySubsampleMechanism_apply_none {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) :
    paritySubsampleMechanism p S none = 2⁻¹ + 2⁻¹ * paritySubsampleCore p S none := by
  rw [paritySubsampleMechanism_eq_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [Probability.PMF.uniformOfFintype_apply, add_comm]

/-- Output probability of `some s` under `paritySubsampleMechanism p S`. -/
theorem paritySubsampleMechanism_apply_some {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) (s : Finset ι) :
    paritySubsampleMechanism p S (some s) = 2⁻¹ * paritySubsampleCore p S (some s) := by
  rw [paritySubsampleMechanism_eq_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [Probability.PMF.uniformOfFintype_apply]

/-- Calibrated keep probability `max 0 ((exp ε - 1) / (exp ε + 1))` in `[0, 1)`, equal to
`(exp ε - 1) / (exp ε + 1)` for `ε ≥ 0` and yielding exact `(ε, 0)`-DP for
`paritySubsampleMechanism`. -/
noncomputable def parityKeepProb (ε : ℝ) : I :=
  ⟨max 0 ((Real.exp ε - 1) / (Real.exp ε + 1)), by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    rw [div_le_one (by positivity)]
    linarith⟩

/-- For `ε ≥ 0`, `parityKeepProb ε = (exp ε - 1) / (exp ε + 1)`. -/
theorem parityKeepProb_val_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    (parityKeepProb ε : ℝ) = (Real.exp ε - 1) / (Real.exp ε + 1) :=
  max_eq_right (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (by positivity))

/-- For `ε ≤ 0`, `parityKeepProb ε = 0`. -/
theorem parityKeepProb_val_of_nonpos {ε : ℝ} (hε : ε ≤ 0) :
    (parityKeepProb ε : ℝ) = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hε))
    (by positivity))

/-- `parityKeepProb ε` is strictly less than `1` for every real `ε`. -/
theorem parityKeepProb_lt_one (ε : ℝ) : (parityKeepProb ε : ℝ) < 1 := by
  unfold parityKeepProb
  exact max_lt zero_lt_one ((div_lt_one (by positivity)).mpr (by linarith))

/-- For `ε ≥ 0`, the exact privacy parameter `log ((1 + p) / (1 - p))` at `p = parityKeepProb ε`
equals `ε`. -/
theorem log_one_add_div_one_sub_parityKeepProb {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log ((1 + (parityKeepProb ε : ℝ)) / (1 - (parityKeepProb ε : ℝ))) = ε := by
  rw [parityKeepProb_val_of_nonneg hε]
  have hden : Real.exp ε + 1 ≠ 0 := by positivity
  have hratio :
      (1 + (Real.exp ε - 1) / (Real.exp ε + 1)) / (1 - (Real.exp ε - 1) / (Real.exp ε + 1)) =
        Real.exp ε := by
    field_simp [hden]
    ring
  rw [hratio, Real.log_exp]

/-- Elementary lower bound `ε / (2 + ε) ≤ parityKeepProb ε` for all `ε ≥ 0`, following directly
from `1 + ε ≤ exp ε`. -/
theorem div_le_parityKeepProb {ε : ℝ} (hε : 0 ≤ ε) :
    ε / (2 + ε) ≤ (parityKeepProb ε : ℝ) := by
  rw [parityKeepProb_val_of_nonneg hε, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [Real.add_one_le_exp ε]

private noncomputable def abortOrConsistent {ι : Type*} [Fintype ι] {m : ℕ}
    (T : LabeledSample (ι → Bool) Bool m) : PMF (Option (Finset ι)) :=
  (Probability.PMF.uniformOfFintype Bool).bind fun pass =>
    if pass then uniformConsistentParity T else PMF.pure none

private theorem abortOrConsistent_apply {ι : Type*} [Fintype ι] {m : ℕ}
    (T : LabeledSample (ι → Bool) Bool m) (z : Option (Finset ι)) :
    abortOrConsistent T z =
      match z with
      | none => 2⁻¹ + 2⁻¹ * uniformConsistentParity T none
      | some s => 2⁻¹ * uniformConsistentParity T (some s) := by
  cases z <;>
    simp [abortOrConsistent, PMF.bind_apply, tsum_fintype,
      Probability.PMF.uniformOfFintype_apply, add_comm]

private theorem pi_coin_eq_bind_update {m : ℕ} (p : I) (i : Fin m) :
    Probability.PMF.pi (fun _ : Fin m => Probability.PMF.coin p) =
      (Probability.PMF.pi
          (Function.update (fun _ : Fin m => Probability.PMF.coin p) i (PMF.pure false))).bind
        fun keep => (Probability.PMF.coin p).map fun b => Function.update keep i b := by
  rw [← Probability.PMF.pi_bind_update (fun _ : Fin m => Probability.PMF.coin p) i]
  have hupd (b : Bool) :
      Probability.PMF.pi
          (Function.update (fun _ : Fin m => Probability.PMF.coin p) i (PMF.pure b)) =
        (Probability.PMF.pi
            (Function.update (fun _ : Fin m => Probability.PMF.coin p) i (PMF.pure false))).map
          fun keep => Function.update keep i b := by
    rw [show (fun keep : Fin m → Bool => Function.update keep i b) =
        (fun keep j => (if j = i then fun _ => b else id) (keep j)) from by
          funext keep j; by_cases hji : j = i <;> simp [hji],
      ← Probability.PMF.pi_map]
    congr 1; funext j; by_cases hji : j = i <;> simp [hji, PMF.map_id]
  conv_lhs => arg 2; ext b; rw [hupd b]
  pmf_swap

private theorem maskSample_update_bool {ι : Type*} {m : ℕ}
    (S : LabeledSample (ι → Bool) Bool m) (keep : Fin m → Bool) (i : Fin m) (b : Bool) :
    maskSample S (Function.update keep i b) =
      Function.update (maskSample S keep) i (if b then S i else (fun _ => false, false)) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [maskSample]
  · simp [maskSample, Function.update_of_ne hji]

private theorem paritySubsampleMechanism_split {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) (z : Option (Finset ι)) :
    paritySubsampleMechanism p S z =
      ∑ keep : Fin m → Bool,
        (Probability.PMF.pi (Function.update (fun _ : Fin m => Probability.PMF.coin p) i
          (PMF.pure false))) keep *
          (ENNReal.ofReal (1 - (p : ℝ)) *
            abortOrConsistent
              (Function.update (maskSample S keep) i (fun _ => false, false)) z +
          ENNReal.ofReal (p : ℝ) *
            abortOrConsistent (Function.update (maskSample S keep) i (S i)) z) := by
  have hcomm :
      paritySubsampleMechanism p S =
        (Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p).bind fun keep =>
          abortOrConsistent (maskSample S keep) := by
    rw [paritySubsampleMechanism_eq_bind, paritySubsampleCore_eq_bind]
    simp only [abortOrConsistent]
    pmf_swap
    cases ‹Bool› <;> simp
  rw [hcomm, pi_coin_eq_bind_update p i, PMF.bind_bind, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun keep _ => ?_
  congr 1
  simp only [PMF.bind_map, PMF.bind_apply, Function.comp_apply, tsum_fintype, Fintype.sum_bool,
    Probability.PMF.coin_apply, maskSample_update_bool, ↓reduceIte, Bool.false_eq_true, add_comm]

private theorem paritySubsampleMechanism_update_zero_split {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) (z : Option (Finset ι)) :
    paritySubsampleMechanism p (Function.update S i (fun _ => false, false)) z =
      ∑ keep : Fin m → Bool,
        (Probability.PMF.pi (Function.update (fun _ : Fin m => Probability.PMF.coin p) i
          (PMF.pure false))) keep *
          abortOrConsistent
            (Function.update (maskSample S keep) i (fun _ => false, false)) z := by
  rw [paritySubsampleMechanism_split p (Function.update S i (fun _ => false, false)) i z]
  refine Finset.sum_congr rfl fun keep _ => ?_
  have hmask :
      Function.update (maskSample (Function.update S i (fun _ => false, false)) keep) i
          (fun _ => false, false) =
        Function.update (maskSample S keep) i (fun _ => false, false) := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [maskSample, Function.update_of_ne hji]
  rw [Function.update_self, hmask, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2) p.property.1, sub_add_cancel,
    ENNReal.ofReal_one, one_mul]

/-- **Zeroed-row lower bound** ([Vadhan2016, §8.2, Claim 8.6 proof, eq. (9), p. 70]): replacing row
`i` with `(fun _ => false, false)` increases no output probability by more than `(1 - p)⁻¹`. -/
theorem one_sub_mul_le_paritySubsampleMechanism {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) (z : Option (Finset ι)) :
    ENNReal.ofReal (1 - (p : ℝ)) *
        paritySubsampleMechanism p (Function.update S i (fun _ => false, false)) z ≤
      paritySubsampleMechanism p S z := by
  rw [paritySubsampleMechanism_update_zero_split p S i z, paritySubsampleMechanism_split p S i z,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun keep _ => ?_
  rw [mul_left_comm]
  gcongr
  exact le_self_add

private theorem abortOrConsistent_step_le {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (T : LabeledSample (ι → Bool) Bool m) (i : Fin m) (z : Option (Finset ι)) :
    ENNReal.ofReal (1 - (p : ℝ)) *
        abortOrConsistent (Function.update T i (fun _ => false, false)) z +
      ENNReal.ofReal (p : ℝ) * abortOrConsistent T z ≤
      ENNReal.ofReal (1 + (p : ℝ)) *
        abortOrConsistent (Function.update T i (fun _ => false, false)) z := by
  set T₀ := Function.update T i (fun _ => false, false)
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have h1p : ENNReal.ofReal (1 - (p : ℝ)) + ENNReal.ofReal (p : ℝ) * 2 =
      ENNReal.ofReal (1 + (p : ℝ)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) (by positivity)]
    congr 1; ring
  have hle2 : abortOrConsistent T z ≤ 2 * abortOrConsistent T₀ z := by
    cases z with
    | none =>
      rw [abortOrConsistent_apply, abortOrConsistent_apply]
      dsimp only
      simp only [uniformConsistentParity_apply_none]
      by_cases h0 : (consistentParities T₀).Nonempty
      · have hle1 : (if (consistentParities T).Nonempty then (0 : ℝ≥0∞) else 1) ≤ 1 := by
          split_ifs <;> simp
        simp only [h0, ↓reduceIte, mul_zero, add_zero]
        calc (2⁻¹ : ℝ≥0∞) + 2⁻¹ * (if (consistentParities T).Nonempty then 0 else 1)
            ≤ 2⁻¹ + 2⁻¹ * 1 := by gcongr
          _ = 2 * 2⁻¹ := by rw [mul_one, two_mul]
      · have hT : ¬ (consistentParities T).Nonempty := by
          rintro ⟨s, hs⟩
          rw [consistentParities_eq_filter_update_zero T i, Finset.mem_filter] at hs
          exact h0 ⟨s, hs.1⟩
        simp only [h0, hT, ↓reduceIte, mul_one]
        exact le_mul_of_one_le_left zero_le one_le_two
    | some s =>
      rw [abortOrConsistent_apply, abortOrConsistent_apply]
      dsimp only
      by_cases hs : s ∈ consistentParities T
      · have hs₀ : s ∈ consistentParities T₀ :=
          (Finset.mem_filter.mp (consistentParities_eq_filter_update_zero T i ▸ hs)).1
        rw [uniformConsistentParity_apply_some_of_mem hs,
          uniformConsistentParity_apply_some_of_mem hs₀, ← mul_assoc, mul_comm (2 : ℝ≥0∞),
          mul_assoc]
        gcongr
        have hpos : (consistentParities T).card ≠ 0 := (Finset.card_pos.mpr ⟨s, hs⟩).ne'
        have hpos₀ : (consistentParities T₀).card ≠ 0 := (Finset.card_pos.mpr ⟨s, hs₀⟩).ne'
        rw [← ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _),
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _),
          ← ENNReal.mul_le_mul_iff_left (Nat.cast_ne_zero.mpr hpos₀) (ENNReal.natCast_ne_top _),
          one_mul, mul_assoc, mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos₀) (ENNReal.natCast_ne_top _),
          mul_one, mul_comm]
        exact_mod_cast card_consistentParities_update_zero_le_two_mul T i ⟨s, hs⟩
      · simp [uniformConsistentParity_apply_some_of_notMem hs]
  calc ENNReal.ofReal (1 - (p : ℝ)) * abortOrConsistent T₀ z +
          ENNReal.ofReal (p : ℝ) * abortOrConsistent T z
      ≤ ENNReal.ofReal (1 - (p : ℝ)) * abortOrConsistent T₀ z +
          ENNReal.ofReal (p : ℝ) * (2 * abortOrConsistent T₀ z) := by gcongr
    _ = (ENNReal.ofReal (1 - (p : ℝ)) + ENNReal.ofReal (p : ℝ) * 2) * abortOrConsistent T₀ z := by
        ring
    _ = ENNReal.ofReal (1 + (p : ℝ)) * abortOrConsistent T₀ z := by rw [h1p]

/-- **Zeroed-row upper bound** ([Vadhan2016, §8.2, Claim 8.6 proof, eq. (10), p. 70]): restoring
row `i` from `(fun _ => false, false)` to `(S i)` increases no output probability by more than a
factor `1 + p`. -/
theorem paritySubsampleMechanism_le_one_add_mul {ι : Type*} [Fintype ι] {m : ℕ}
    (p : I) (S : LabeledSample (ι → Bool) Bool m) (i : Fin m) (z : Option (Finset ι)) :
    paritySubsampleMechanism p S z ≤
      ENNReal.ofReal (1 + (p : ℝ)) *
        paritySubsampleMechanism p (Function.update S i (fun _ => false, false)) z := by
  rw [paritySubsampleMechanism_split p S i z,
    paritySubsampleMechanism_update_zero_split p S i z, Finset.mul_sum]
  refine Finset.sum_le_sum fun keep _ => ?_
  rw [mul_left_comm]
  gcongr
  have h := abortOrConsistent_step_le p (Function.update (maskSample S keep) i (S i)) i z
  simpa only [Function.update_idem] using h

/-- **Exact pure differential privacy of `paritySubsampleMechanism`** (exact refinement of
[Vadhan2016, §8.2, Claim 8.6, pp. 69–70]): for any keep probability `p < 1`,
`paritySubsampleMechanism p` is `(log ((1 + p) / (1 - p)), 0)`-differentially private under
`HammingAdjacent` over all worst-case neighboring labeled samples. -/
theorem differentiallyPrivate_paritySubsampleMechanism {ι : Type*} [Fintype ι] {m : ℕ}
    {p : I} (hp : (p : ℝ) < 1) :
    DifferentiallyPrivate HammingAdjacent (paritySubsampleMechanism (ι := ι) (m := m) p)
      (Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ)))) 0 := by
  have h1m : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p : 0 < 1 + (p : ℝ) := by linarith [p.property.1]
  refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hS z => ?_
  by_cases heq : S₁ = S₂
  · subst heq
    have hlog : 0 ≤ Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ))) :=
      Real.log_nonneg ((one_le_div h1m).mpr (by linarith [p.property.1]))
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hlog))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hzero_eq :
      Function.update S₁ i (fun _ => false, false) =
        Function.update S₂ i (fun _ => false, false) := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Function.update_of_ne hji, hS.eq_of_ne hi hji]
  have hup := paritySubsampleMechanism_le_one_add_mul p S₁ i z
  have hlo := one_sub_mul_le_paritySubsampleMechanism p S₂ i z
  rw [hzero_eq] at hup
  rw [Real.exp_log (div_pos h1p h1m)]
  calc paritySubsampleMechanism p S₁ z
      ≤ ENNReal.ofReal (1 + (p : ℝ)) *
          paritySubsampleMechanism p (Function.update S₂ i (fun _ => false, false)) z := hup
    _ = ENNReal.ofReal ((1 + (p : ℝ)) / (1 - (p : ℝ))) *
          (ENNReal.ofReal (1 - (p : ℝ)) *
            paritySubsampleMechanism p (Function.update S₂ i (fun _ => false, false)) z) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h1p.le h1m.le),
          div_mul_cancel₀ _ h1m.ne']
    _ ≤ ENNReal.ofReal ((1 + (p : ℝ)) / (1 - (p : ℝ))) * paritySubsampleMechanism p S₂ z := by
        gcongr

/-- Explicit elementary privacy bound `(2 * p / (1 - p), 0)`-DP for `paritySubsampleMechanism p`
when `p < 1` (quantifying the `2 * p + O(p²)` behavior remarked in [Vadhan2016, §8.2, p. 69]). -/
theorem differentiallyPrivate_paritySubsampleMechanism_two_div {ι : Type*} [Fintype ι] {m : ℕ}
    {p : I} (hp : (p : ℝ) < 1) :
    DifferentiallyPrivate HammingAdjacent (paritySubsampleMechanism (ι := ι) (m := m) p)
      (2 * (p : ℝ) / (1 - (p : ℝ))) 0 := by
  have h1m : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p : 0 < 1 + (p : ℝ) := by linarith [p.property.1]
  have hle : Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ))) ≤ 2 * (p : ℝ) / (1 - (p : ℝ)) := by
    calc Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ)))
        ≤ (1 + (p : ℝ)) / (1 - (p : ℝ)) - 1 := Real.log_le_sub_one_of_pos (div_pos h1p h1m)
      _ = 2 * (p : ℝ) / (1 - (p : ℝ)) := by field_simp [h1m.ne']; ring
  exact (differentiallyPrivate_paritySubsampleMechanism hp).mono hle le_rfl

/-- **Calibrated exact `(ε, 0)`-DP of `paritySubsampleMechanism`**: at keep probability
`parityKeepProb ε = (exp ε - 1) / (exp ε + 1)`, `paritySubsampleMechanism` is exact `(ε, 0)`-DP
for every `ε ≥ 0`. -/
theorem differentiallyPrivate_paritySubsampleMechanism_calibrated {ι : Type*} [Fintype ι] {m : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent
      (paritySubsampleMechanism (ι := ι) (m := m) (parityKeepProb ε)) ε 0 := by
  simpa only [log_one_add_div_one_sub_parityKeepProb hε] using
    differentiallyPrivate_paritySubsampleMechanism (ι := ι) (m := m) (parityKeepProb_lt_one ε)

private theorem sum_pi_coin_mul_measure_mem_consistentParities {ι : Type*} [Fintype ι] {m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) [IsProbabilityMeasure D]
    (p : I) {α : ℝ} (hα : 0 ≤ α) {s : Finset ι} (hlt : ENNReal.ofReal α < error D (parityOn s)) :
    ∑ keep : Fin m → Bool,
        (Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p) keep *
          Measure.pi (fun _ : Fin m => D)
            {S : LabeledSample (ι → Bool) Bool m | s ∈ consistentParities (maskSample S keep)} ≤
      (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m := by
  have hmeas (keep : Fin m → Bool) :
      Measure.pi (fun _ : Fin m => D)
          {S : LabeledSample (ι → Bool) Bool m | s ∈ consistentParities (maskSample S keep)} =
        ∏ j : Fin m, if keep j then 1 - error D (parityOn s) else 1 := by
    rw [show {S : LabeledSample (ι → Bool) Bool m | s ∈ consistentParities (maskSample S keep)} =
        Set.univ.pi fun j =>
          if keep j then {q : (ι → Bool) × Bool | parityOn s q.1 ≠ q.2}ᶜ else Set.univ from by
        ext S
        simp only [Set.mem_ofPred_eq, mem_consistentParities, maskSample_apply, Set.mem_pi,
          Set.mem_univ, true_implies]
        exact forall_congr' fun j => by cases keep j <;> simp [parityOn_const_false],
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ => by
      cases keep j <;> simp [prob_compl_eq_one_sub (Set.to_countable _).measurableSet, error]
  simp_rw [Probability.PMF.pi_apply, hmeas, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
    Probability.PMF.coin p b * if b = true then 1 - error D (parityOn s) else 1)]
  refine (Finset.prod_le_prod (g := fun _ => 1 - ENNReal.ofReal ((p : ℝ) * α))
    fun _ _ => ?_).trans_eq (by simp)
  rw [Fintype.sum_bool]
  simp only [Probability.PMF.coin_apply, ↓reduceIte, Bool.false_eq_true, mul_one, add_comm]
  have herr_ne : error D (parityOn s) ≠ ⊤ := measure_ne_top D _
  set e : ℝ := (error D (parityOn s)).toReal
  have he_le1 : e ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [error] using prob_le_one (μ := D))
  have hα_lt : α < e := (ENNReal.ofReal_lt_iff_lt_toReal hα herr_ne).mp hlt
  rw [(ENNReal.ofReal_toReal herr_ne).symm, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul p.property.1,
    ← ENNReal.ofReal_add (sub_nonneg.mpr p.property.2)
      (mul_nonneg p.property.1 (sub_nonneg.mpr he_le1)),
    ← ENNReal.ofReal_sub _ (mul_nonneg p.property.1 hα)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [p.property.1])

private theorem lintegral_paritySubsampleCore_bad_le {ι : Type*} [Fintype ι] {m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) [IsProbabilityMeasure D]
    (hD : D ∈ realizableDistributions (parityClass ι)) (p : I) (α : ℝ) :
    ∫⁻ S, (paritySubsampleCore p S).toOuterMeasure
        {o | o = none ∨ ∃ s, o = some s ∧ ENNReal.ofReal α < error D (parityOn s)}
      ∂(Measure.pi fun _ : Fin m => D) ≤
      ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m := by
  classical
  by_cases hα : α < 0
  · have hzero : ENNReal.ofReal ((p : ℝ) * α) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos p.property.1 hα.le)
    exact (lintegral_mono fun _ => Probability.PMF.toOuterMeasure_le_one _ _).trans (by
      simpa [hzero] using (show (1 : ℝ≥0∞) ≤ ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) by
        exact_mod_cast Nat.one_le_two_pow))
  push Not at hα
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hD
  set μ := Measure.pi fun _ : Fin m => D
  set π := Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p
  set Bad : Finset (Finset ι) := Finset.univ.filter fun s => ENNReal.ofReal α < error D (parityOn s)
  have hae : ∀ᵐ S ∂μ, ∀ j : Fin m, parityOn c (S j).1 = (S j).2 := by
    rw [ae_iff]
    change μ {S : LabeledSample (ι → Bool) Bool m | ∀ j, parityOn c (S j).1 = (S j).2}ᶜ = 0
    rw [prob_compl_eq_zero_iff (Set.to_countable _).measurableSet,
      measure_pi_forall_apply_eq_eq_pow D (Set.to_countable _).measurableSet, hc]
    simp
  calc ∫⁻ S, (paritySubsampleCore p S).toOuterMeasure _ ∂μ
      ≤ ∫⁻ S, ∑ s ∈ Bad, ∑ keep : Fin m → Bool,
          π keep * {S | s ∈ consistentParities (maskSample S keep)}.indicator 1 S ∂μ := by
        refine lintegral_mono_ae (hae.mono fun S hS => ?_)
        rw [paritySubsampleCore_eq_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype,
          Finset.sum_comm]
        refine Finset.sum_le_sum fun keep _ => ?_
        rw [← Finset.mul_sum]
        gcongr
        have hne : (consistentParities (maskSample S keep)).Nonempty :=
          ⟨c, mem_consistentParities.mpr fun j => by
            cases hk : keep j <;> simp [maskSample, hk, parityOn_const_false, hS j]⟩
        by_cases hex : ∃ s ∈ Bad, s ∈ consistentParities (maskSample S keep)
        · obtain ⟨s, hsBad, hsMem⟩ := hex
          refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
          have h1 : (1 : ℝ≥0∞) =
              {S | s ∈ consistentParities (maskSample S keep)}.indicator 1 S :=
            (Set.indicator_of_mem hsMem 1).symm
          exact h1.trans_le (Finset.single_le_sum
            (f := fun s' => {S | s' ∈ consistentParities (maskSample S keep)}.indicator
              (1 : LabeledSample (ι → Bool) Bool m → ℝ≥0∞) S)
            (fun _ _ => zero_le) hsBad)
        · push Not at hex
          rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff.mpr fun o => ?_]
          · exact zero_le
          · by_cases ho : o ∈
                {o | o = none ∨ ∃ s, o = some s ∧ ENNReal.ofReal α < error D (parityOn s)}
            · rw [Set.indicator_of_mem ho]
              rcases ho with rfl | ⟨s, rfl, hlt⟩
              · simp [uniformConsistentParity_apply_none, hne]
              · exact uniformConsistentParity_apply_some_of_notMem
                  (hex s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
            · exact Set.indicator_of_notMem ho _
    _ = ∑ s ∈ Bad, ∑ keep : Fin m → Bool,
          π keep * μ {S | s ∈ consistentParities (maskSample S keep)} := by
        simp_rw [lintegral_finsetSum _ fun _ _ => .of_discrete,
          lintegral_const_mul _ .of_discrete,
          lintegral_indicator_one (Set.to_countable _).measurableSet]
    _ ≤ ∑ _s ∈ Bad, (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m :=
        Finset.sum_le_sum fun s hs =>
          sum_pi_coin_mul_measure_mem_consistentParities D p hα (Finset.mem_filter.mp hs).2
    _ ≤ ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_le_univ Bad).trans_eq Fintype.card_finset

/-- **Single-round realizable failure bound** (matching [Vadhan2016, §8.2, p. 69]): on `m` i.i.d.
examples from any distribution realizable by `parityClass ι`, `paritySubsampleMechanism p` either
aborts (`none`) or outputs a parity with true error exceeding `α` with probability at most
`2⁻¹ + 2⁻¹ * 2 ^ |ι| * (1 - p * α) ^ m`. -/
theorem lintegral_paritySubsampleMechanism_bad_le {ι : Type*} [Fintype ι] {m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) [IsProbabilityMeasure D]
    (hD : D ∈ realizableDistributions (parityClass ι)) (p : I) (α : ℝ) :
    ∫⁻ S, (paritySubsampleMechanism p S).toOuterMeasure
        {o | o = none ∨ ∃ s, o = some s ∧ ENNReal.ofReal α < error D (parityOn s)}
      ∂(Measure.pi fun _ : Fin m => D) ≤
      2⁻¹ + 2⁻¹ * (((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m) := by
  set E : Set (Option (Finset ι)) :=
    {o | o = none ∨ ∃ s, o = some s ∧ ENNReal.ofReal α < error D (parityOn s)}
  have hS (S : LabeledSample (ι → Bool) Bool m) :
      (paritySubsampleMechanism p S).toOuterMeasure E =
        2⁻¹ + 2⁻¹ * (paritySubsampleCore p S).toOuterMeasure E := by
    rw [paritySubsampleMechanism_eq_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      Fintype.sum_bool]
    have hnone : (PMF.pure (none : Option (Finset ι))).toOuterMeasure E = 1 := by simp [E]
    simp [Probability.PMF.uniformOfFintype_apply, hnone, add_comm]
  simp_rw [hS]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ .of_discrete]
  gcongr
  exact lintegral_paritySubsampleCore_bad_le D hD p α

/-- **Amplified disjoint-block private parity learner**: splits `t * m` examples into `t` disjoint
blocks of size `m` via `finProdFinEquiv`, runs `paritySubsampleMechanism p` independently on each
block, and returns `parityOn (((List.finRange t).findSome? out).getD ∅)`. Always proper, preserves
exact pure DP with zero `t`-factor composition loss, and amplifies confidence exponentially in
`t`. -/
noncomputable def privateParityLearner {ι : Type*} [Fintype ι] (t m : ℕ) (p : I)
    (S : LabeledSample (ι → Bool) Bool (t * m)) : PMF ((ι → Bool) → Bool) :=
  (Probability.PMF.pi fun r : Fin t =>
    paritySubsampleMechanism p (fun j : Fin m => S (finProdFinEquiv (r, j)))).map
    fun out => parityOn (((List.finRange t).findSome? out).getD ∅)

/-- Specification equation for `privateParityLearner`. -/
theorem privateParityLearner_eq_map_pi {ι : Type*} [Fintype ι] (t m : ℕ) (p : I)
    (S : LabeledSample (ι → Bool) Bool (t * m)) :
    privateParityLearner t m p S =
      (Probability.PMF.pi fun r : Fin t =>
        paritySubsampleMechanism p (fun j : Fin m => S (finProdFinEquiv (r, j)))).map
        fun out => parityOn (((List.finRange t).findSome? out).getD ∅) := by
  rfl

/-- `privateParityLearner` is a proper learner: every hypothesis in its support is a parity
function in `parityClass ι`. -/
theorem privateParityLearner_support_subset {ι : Type*} [Fintype ι] (t m : ℕ) (p : I)
    (S : LabeledSample (ι → Bool) Bool (t * m)) :
    (privateParityLearner t m p S).support ⊆ parityClass ι := by
  intro h hh
  rw [privateParityLearner_eq_map_pi, PMF.mem_support_map_iff] at hh
  obtain ⟨out, _, rfl⟩ := hh
  exact ⟨((List.finRange t).findSome? out).getD ∅, rfl⟩

/-- **Zero-composition-loss pure DP of `privateParityLearner`**: because the `t` blocks are
disjoint, changing one labeled example affects at most one block, so `privateParityLearner t m p`
inherits the exact `(log ((1 + p) / (1 - p)), 0)`-DP of a single block for every `p < 1`. -/
theorem differentiallyPrivate_privateParityLearner {ι : Type*} [Fintype ι] (t m : ℕ)
    {p : I} (hp : (p : ℝ) < 1) :
    DifferentiallyPrivate HammingAdjacent (privateParityLearner (ι := ι) t m p)
      (Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ)))) 0 := by
  have h1m : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have hlog : 0 ≤ Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ))) :=
    Real.log_nonneg ((one_le_div h1m).mpr (by linarith [p.property.1]))
  have hsingle :=
    DifferentiallyPrivate.iff_apply_le.mp
      (differentiallyPrivate_paritySubsampleMechanism (ι := ι) (m := m) hp)
  have hpi :
      DifferentiallyPrivate HammingAdjacent
        (fun S : LabeledSample (ι → Bool) Bool (t * m) =>
          Probability.PMF.pi fun r : Fin t =>
            paritySubsampleMechanism p (fun j : Fin m => S (finProdFinEquiv (r, j))))
        (Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ)))) 0 := by
    refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hS out => ?_
    simp only [Probability.PMF.pi_apply]
    by_cases heq : S₁ = S₂
    · subst heq
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hlog))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp heq
    set r₀ : Fin t := (finProdFinEquiv.symm k).1
    have hrest :
        ∀ r ∈ Finset.univ.erase r₀,
          paritySubsampleMechanism p (fun j : Fin m => S₁ (finProdFinEquiv (r, j))) (out r) =
            paritySubsampleMechanism p (fun j : Fin m => S₂ (finProdFinEquiv (r, j))) (out r) := by
      intro r hr
      congr 2
      funext j
      refine hS.eq_of_ne hk fun hkj => Finset.ne_of_mem_erase hr ?_
      simpa [r₀] using congrArg (fun idx => (finProdFinEquiv.symm idx).1) hkj
    have hadj :
        HammingAdjacent (fun j : Fin m => S₁ (finProdFinEquiv (r₀, j)))
          (fun j : Fin m => S₂ (finProdFinEquiv (r₀, j))) := fun j₁ hj₁ j₂ hj₂ => by
      simpa using congrArg (fun idx => (finProdFinEquiv.symm idx).2) (hS hj₁ hj₂)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀),
      Finset.prod_congr rfl hrest, ← mul_assoc]
    gcongr
    exact hsingle hadj (out r₀)
  exact hpi.map fun out => parityOn (((List.finRange t).findSome? out).getD ∅)

/-- **Calibrated exact `(ε, 0)`-DP of `privateParityLearner`**: for every `ε ≥ 0`,
`privateParityLearner t m (parityKeepProb ε)` is exact `(ε, 0)`-differentially private under
`HammingAdjacent`. -/
theorem differentiallyPrivate_privateParityLearner_calibrated {ι : Type*} [Fintype ι] (t m : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (privateParityLearner (ι := ι) t m (parityKeepProb ε))
      ε 0 := by
  simpa only [log_one_add_div_one_sub_parityKeepProb hε] using
    differentiallyPrivate_privateParityLearner (ι := ι) t m (parityKeepProb_lt_one ε)

private theorem lintegral_block_eq {ι : Type*} [Finite ι] {t m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) [IsProbabilityMeasure D]
    (r₀ : Fin t) (f : LabeledSample (ι → Bool) Bool m → ℝ≥0∞) :
    ∫⁻ S, f (fun j : Fin m => S (finProdFinEquiv (r₀, j)))
      ∂(Measure.pi fun _ : Fin (t * m) => D) =
      ∫⁻ B, f B ∂(Measure.pi fun _ : Fin m => D) := by
  rw [← Measure.toPMF_toMeasure D, ← Probability.PMF.toMeasure_pi, ← Probability.PMF.toMeasure_pi]
  have hmap :
      ((Probability.PMF.pi fun _ : Fin (t * m) => D.toPMF).map
        fun S j => S (finProdFinEquiv (r₀, j))) =
        Probability.PMF.pi fun _ : Fin m => D.toPMF := by
    rw [show (fun (S : Fin (t * m) → (ι → Bool) × Bool) (j : Fin m) =>
          S (finProdFinEquiv (r₀, j))) =
        (fun blocks => blocks r₀) ∘ (fun S r j => S (finProdFinEquiv (r, j))) from rfl,
      ← PMF.map_comp, Probability.PMF.pi_map_finProdFinEquiv, Probability.PMF.pi_map_eval]
  rw [← hmap, ← _root_.PMF.toMeasure_map _ _ .of_discrete,
    lintegral_map .of_discrete .of_discrete]

private theorem toOuterMeasure_pi_findSome_le {ι : Type*} [Fintype ι] {t m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) (p : I) (α : ℝ) (S : LabeledSample (ι → Bool) Bool (t * m))
    (pass : Fin t → Bool) (r₀ : Fin t) (hr₀ : pass r₀ = true)
    (hlt_false : ∀ r : Fin t, r < r₀ → pass r = false) :
    (Probability.PMF.pi fun r : Fin t =>
      if pass r then paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r, j)))
      else PMF.pure none).toOuterMeasure
      {out | ENNReal.ofReal α < error D (parityOn (((List.finRange t).findSome? out).getD ∅))} ≤
    (paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r₀, j)))).toOuterMeasure
      {o | o = none ∨ ∃ s, o = some s ∧ ENNReal.ofReal α < error D (parityOn s)} := by
  set Q := Probability.PMF.pi fun r : Fin t =>
    if pass r then paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r, j)))
    else PMF.pure none
  have hmarg : Q.map (fun out => out r₀) =
      paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r₀, j))) := by simp [Q, hr₀]
  rw [← hmarg, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun out => ?_
  by_cases hsup : out ∈ Q.support
  · have hprev : ∀ r : Fin t, r < r₀ → out r = none := fun r hr => by
      simpa [hlt_false r hr] using (Probability.PMF.mem_support_pi_iff _ out).mp hsup r
    cases ho : out r₀ with
    | none =>
      rw [Set.indicator_of_mem (show out ∈ (fun out => out r₀) ⁻¹' _ by simp [ho])]
      exact Set.indicator_le_self _ _ _
    | some s =>
      have hsplit : List.finRange t =
          (List.finRange t).take r₀ ++ r₀ :: (List.finRange t).drop (r₀ + 1) := by
        rw [← List.singleton_append, ← List.append_assoc,
          show [r₀] = [(List.finRange t)[(r₀ : ℕ)]'(by simp)] by simp [List.getElem_finRange],
          List.take_append_getElem, List.take_append_drop]
      have hfirst : (List.finRange t).findSome? out = some s :=
        List.findSome?_eq_some_iff.mpr ⟨_, r₀, _, hsplit, ho, fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
          rw [List.length_take, List.length_finRange, Nat.lt_min] at hj
          exact hprev _ (by simpa [List.getElem_finRange, Fin.lt_def] using hj.1)⟩
      simp [Set.indicator_apply, hfirst, ho]
  · simp [Set.indicator_apply, show Q out = 0 by simpa [PMF.mem_support_iff] using hsup]

/-- **Exact multi-block realizable error bound**: on `t * m` i.i.d. examples from any distribution
in `realizableDistributions (parityClass ι)`, `privateParityLearner t m p` outputs a parity with
excess error exceeding `α` with expected probability at most
`(2 ^ t)⁻¹ + 2 ^ |ι| * (1 - p * α) ^ m`. -/
theorem lintegral_privateParityLearner_error_le {ι : Type*} [Fintype ι] {t m : ℕ}
    (D : Measure ((ι → Bool) × Bool)) [IsProbabilityMeasure D]
    (hD : D ∈ realizableDistributions (parityClass ι)) (p : I) (α : ℝ) :
    ∫⁻ S, (privateParityLearner t m p S).toOuterMeasure
        {h | optimalError D (parityClass ι) + ENNReal.ofReal α < error D h}
      ∂(Measure.pi fun _ : Fin (t * m) => D) ≤
      (2 ^ t : ℝ≥0∞)⁻¹ +
        ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m := by
  classical
  simp_rw [hD.optimalError_eq_zero, zero_add]
  set μ := Measure.pi fun _ : Fin (t * m) => D
  set B : ℝ≥0∞ := ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α)) ^ m
  have hdecomp (S : LabeledSample (ι → Bool) Bool (t * m)) :
      (privateParityLearner t m p S).toOuterMeasure {h | ENNReal.ofReal α < error D h} =
        ∑ pass : Fin t → Bool, (2 ^ t : ℝ≥0∞)⁻¹ *
          (Probability.PMF.pi fun r : Fin t =>
            if pass r then paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r, j)))
            else PMF.pure none).toOuterMeasure
            {out | ENNReal.ofReal α <
              error D (parityOn (((List.finRange t).findSome? out).getD ∅))} := by
    rw [privateParityLearner_eq_map_pi, PMF.toOuterMeasure_map_apply]
    have hpi := Probability.PMF.pi_bind (fun _ : Fin t => Probability.PMF.uniformOfFintype Bool)
      (fun r pass =>
        if pass then paritySubsampleCore p (fun j : Fin m => S (finProdFinEquiv (r, j)))
        else PMF.pure none)
    simp only [paritySubsampleMechanism_eq_bind, Probability.PMF.pi_uniformOfFintype] at hpi ⊢
    rw [hpi, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ => by
      simp [Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
  simp_rw [hdecomp]
  rw [lintegral_finsetSum _ fun _ _ => .of_discrete]
  refine (Finset.sum_le_sum
    (g := fun pass =>
      (if pass = fun _ => false then (2 ^ t : ℝ≥0∞)⁻¹ else 0) + (2 ^ t : ℝ≥0∞)⁻¹ * B)
    fun pass _ => ?_).trans_eq ?_
  · rw [lintegral_const_mul _ .of_discrete]
    by_cases hfalse : pass = fun _ => false
    · simp only [hfalse, ↓reduceIte]
      refine ((mul_le_mul_right ((lintegral_mono fun _ =>
          Probability.PMF.toOuterMeasure_le_one _ _).trans_eq (by simp)) _).trans_eq
        (mul_one _)).trans le_self_add
    · simp only [hfalse, ↓reduceIte, zero_add]
      gcongr
      set T := Finset.univ.filter fun r : Fin t => pass r = true
      have hTne : T.Nonempty := by
        by_contra h
        exact hfalse (funext fun r => Bool.eq_false_iff.mpr fun hr =>
          h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩)
      set r₀ : Fin t := T.min' hTne
      have hr₀ : pass r₀ = true := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
      have hlt_false : ∀ r : Fin t, r < r₀ → pass r = false := fun r hr =>
        Bool.eq_false_iff.mpr fun htrue =>
          (Finset.min'_le T r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩)).not_gt hr
      exact (lintegral_mono fun S =>
          toOuterMeasure_pi_findSome_le D p α S pass r₀ hr₀ hlt_false).trans
        ((lintegral_block_eq D r₀ _).trans_le (lintegral_paritySubsampleCore_bad_le D hD p α))
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (pow_ne_zero t two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      one_mul]

/-- **Coupled proper private PAC learning of parities at arbitrary keep probability `p < 1`**:
`privateParityLearner t m p` is a proper `(α_err, β_conf)`-accurate,
`(log ((1 + p) / (1 - p)), 0)`-differentially private PAC learner for `parityClass ι` over all
realizable distributions whenever `log (2 / β_conf) ≤ t * log 2` and
`|ι| * log 2 + log (2 / β_conf) ≤ p * α_err * m`.

Note: this is an information-theoretic Markov-kernel result; computational runtime and exact
sampling cost (as in [Vadhan2016, §8.2, Theorem 8.5]) are not modelled. -/
theorem isPrivatePACLearner_privateParityLearner {ι : Type*} [Fintype ι]
    {t m : ℕ} {p : I} (hp : (p : ℝ) < 1) {α_err β_conf : ℝ} (hβ : 0 < β_conf)
    (ht : Real.log (2 / β_conf) ≤ t * Real.log 2)
    (hm : Fintype.card ι * Real.log 2 + Real.log (2 / β_conf) ≤ (p : ℝ) * α_err * m) :
    IsPrivatePACLearner (privateParityLearner (ι := ι) t m p) (parityClass ι)
        (realizableDistributions (parityClass ι)) α_err β_conf
        (Real.log ((1 + (p : ℝ)) / (1 - (p : ℝ)))) 0 ∧
      ∀ S, (privateParityLearner (ι := ι) t m p S).support ⊆ parityClass ι := by
  refine ⟨⟨differentiallyPrivate_privateParityLearner t m hp, fun D _ hD =>
    ⟨Measurable.aemeasurable .of_discrete, ?_⟩⟩,
    privateParityLearner_support_subset t m p⟩
  by_cases htriv : 1 ≤ β_conf ∨ 1 ≤ α_err
  · exact lintegral_toOuterMeasure_gt_optimalError_le_of_one_le
      (privateParityLearner (ι := ι) t m p) (parityClass ι) D htriv
  push Not at htriv
  obtain ⟨hβ1, _⟩ := htriv
  have hlog2 : 0 < Real.log (2 / β_conf) := Real.log_pos ((one_lt_div hβ).mpr (by linarith))
  have hprod : 0 < (p : ℝ) * α_err * m := by
    have hcard0 : (0 : ℝ) ≤ Fintype.card ι * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    linarith
  have hα : 0 ≤ α_err := by
    by_contra hneg
    push Not at hneg
    have hle : (p : ℝ) * α_err * m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.property.1 hneg.le)
        (Nat.cast_nonneg m)
    linarith
  have hpow_le : (2 ^ t : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (β_conf / 2) := by
    have hr : (2 / β_conf) ≤ (2 : ℝ) ^ t := by
      rw [← Real.exp_log (div_pos two_pos hβ), ← Real.exp_log (pow_pos two_pos t), Real.log_pow]
      exact Real.exp_le_exp.mpr ht
    have hinv : ((2 : ℝ) ^ t)⁻¹ ≤ β_conf / 2 := by
      rw [inv_le_comm₀ (pow_pos two_pos t) (by positivity), inv_div]
      exact hr
    calc (2 ^ t : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ t)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (pow_pos two_pos t), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (β_conf / 2) := ENNReal.ofReal_le_ofReal hinv
  have hblock_le :
      ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α_err)) ^ m ≤
        ENNReal.ofReal (β_conf / 2) := by
    refine natCast_mul_one_sub_ofReal_pow_le (Nat.two_pow_pos _) (mul_nonneg p.property.1 hα)
      (by positivity) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, inv_div]
    exact hm
  calc ∫⁻ S, (privateParityLearner t m p S).toOuterMeasure _ ∂(Measure.pi fun _ : Fin (t * m) => D)
      ≤ (2 ^ t : ℝ≥0∞)⁻¹ +
          ((2 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (1 - ENNReal.ofReal ((p : ℝ) * α_err)) ^ m :=
        lintegral_privateParityLearner_error_le D hD p α_err
    _ ≤ ENNReal.ofReal (β_conf / 2) + ENNReal.ofReal (β_conf / 2) := add_le_add hpow_le hblock_le
    _ = ENNReal.ofReal β_conf := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Coupled proper `(ε, 0)`-differentially private PAC learning of parities**
(information-theoretic sample-complexity analogue of
[Vadhan2016, §8.2, Theorem 8.5 & Claim 8.6, pp. 68–70]): for any `ε ≥ 0` and `β_conf > 0`, the
calibrated learner `privateParityLearner t m (parityKeepProb ε)` is a proper `(α_err, β_conf)`-
accurate, exact `(ε, 0)`-differentially private PAC learner for `parityClass ι` over all realizable
distributions whenever `log (2 / β_conf) ≤ t * log 2` and
`(2 + ε) * (|ι| * log 2 + log (2 / β_conf)) ≤ ε * α_err * m`.

Note: computational runtime (Gaussian elimination and uniform affine-subspace sampling) and exact
sampling cost are not modelled; [Vadhan2016, Theorem 8.5]'s polynomial-time efficiency claim
remains open. -/
theorem isPrivatePACLearner_privateParityLearner_calibrated {ι : Type*} [Fintype ι]
    {t m : ℕ} {α_err β_conf ε : ℝ} (hβ : 0 < β_conf) (hε : 0 ≤ ε)
    (ht : Real.log (2 / β_conf) ≤ t * Real.log 2)
    (hm : (2 + ε) * (Fintype.card ι * Real.log 2 + Real.log (2 / β_conf)) ≤ ε * α_err * m) :
    IsPrivatePACLearner (privateParityLearner (ι := ι) t m (parityKeepProb ε)) (parityClass ι)
        (realizableDistributions (parityClass ι)) α_err β_conf ε 0 ∧
      ∀ S, (privateParityLearner (ι := ι) t m (parityKeepProb ε) S).support ⊆ parityClass ι := by
  have hlog : Real.log ((1 + (parityKeepProb ε : ℝ)) / (1 - (parityKeepProb ε : ℝ))) = ε :=
    log_one_add_div_one_sub_parityKeepProb hε
  by_cases htriv : 1 ≤ β_conf ∨ 1 ≤ α_err
  · exact ⟨⟨differentiallyPrivate_privateParityLearner_calibrated t m hε, fun D _ _ =>
      ⟨Measurable.aemeasurable .of_discrete,
        lintegral_toOuterMeasure_gt_optimalError_le_of_one_le
          (privateParityLearner (ι := ι) t m (parityKeepProb ε)) (parityClass ι) D htriv⟩⟩,
      privateParityLearner_support_subset t m (parityKeepProb ε)⟩
  push Not at htriv
  obtain ⟨hβ1, _⟩ := htriv
  have hlog2 : 0 < Real.log (2 / β_conf) := Real.log_pos ((one_lt_div hβ).mpr (by linarith))
  have h2ε : 0 < 2 + ε := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hprod : 0 < ε * α_err * m := by nlinarith
  have hα : 0 ≤ α_err := by
    by_contra hneg
    push Not at hneg
    have hle : ε * α_err * m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε hneg.le)
        (Nat.cast_nonneg m)
    linarith
  have hm_p :
      Fintype.card ι * Real.log 2 + Real.log (2 / β_conf) ≤
        (parityKeepProb ε : ℝ) * α_err * m := by
    have hdiv : Fintype.card ι * Real.log 2 + Real.log (2 / β_conf) ≤
        (ε / (2 + ε)) * α_err * m := by
      have hmul : (2 + ε) * (Fintype.card ι * Real.log 2 + Real.log (2 / β_conf)) ≤
          (2 + ε) * ((ε / (2 + ε)) * α_err * m) := by
        calc (2 + ε) * (Fintype.card ι * Real.log 2 + Real.log (2 / β_conf))
            ≤ ε * α_err * m := hm
          _ = (2 + ε) * ((ε / (2 + ε)) * α_err * m) := by field_simp [h2ε.ne']
      exact le_of_mul_le_mul_left hmul h2ε
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_parityKeepProb hε) hα) (Nat.cast_nonneg m))
  simpa only [hlog] using
    isPrivatePACLearner_privateParityLearner (ι := ι) (parityKeepProb_lt_one ε) hβ ht hm_p

end Cslib.Privacy
