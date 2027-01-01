/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Entropy.Continuity
public import Mathlib.Data.Set.Card
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label-invariant distribution properties, flattening, and approximate probability histograms

A property `P` of discrete distributions over a domain `α` is *label-invariant*
(`IsLabelInvariant`) when it is closed under pushforward along every domain permutation
`σ : Equiv.Perm α` [HermanRothblum2024, Section 3.1, Definition 3.5, printed p. 11 / PDF p. 13].
Classic examples include uniformity, support-size predicates (`p.support.ncard`), Shannon entropy
predicates, and distance-to-uniform predicates, as well as the `NearTo` and `FarFrom`
neighborhoods of any label-invariant property.

To compare distributions up to relabeling, we develop two complementary tools:

1. **Bucket flattening (`flattenByPartition`)**: averaging a distribution `p` uniformly inside
   each fiber of a partition map `B : α → ι` contracts statistical distance, reduces collision
   probability via an exact `ℓ₂` Pythagorean identity (`sum_sq_sub_flattenByPartition`), and
   satisfies the Cauchy-Schwarz flattening stability bound `dist_flattenByPartition_le`.
2. **`τ`-approximate probability histograms (`approxBucket`, `ApproxHistogram`,
   `approxHistogram`)**: partitioning domain probabilities into `numBuckets n τ = ⌈log_{1+τ}(n/τ)⌉`
   geometric buckets `(((1 + τ) ^ j)⁻¹, ((1 + τ) ^ (j - 1))⁻¹]` plus a light bucket `0` of mass at
   most `((1 + τ) ^ L)⁻¹ ≤ τ / n` [HermanRothblum2024, Section 3.1, Definition 3.6, printed p. 11 /
   PDF p. 13]. Flattening along `approxBucket p τ` moves `p` by at most `τ` in statistical distance
   (`dist_flattenByPartition_approxBucket_le`), and any two distributions with matching approximate
   histograms agree up to a domain permutation within statistical distance `τ`
   (`exists_perm_dist_le_of_same_approxHistogram`). As corollaries, `ApproxHistogram` controls
   label-invariant membership (`nearTo_of_same_approxHistogram`), support size up to `τ`-mass
   truncation (`heavyCount_approxHistogram_le_supportCard`, `nearTo_supportCard_le_heavyCount`),
   distance to uniform (`abs_dist_uniform_sub_estDistUniform_le`), and Shannon entropy via
   `Cslib.Probability.PMF.abs_entropy_sub_le`
   (`abs_entropy_sub_le_of_same_approxHistogram`).

The bucket-flattening and histogram-coupling theorems are independent, self-contained formalizations
of the foundational definitions in [HermanRothblum2024, Section 3.1, Definitions 3.5-3.7], with
[HermanRothblum2022] cited as background.

## Main definitions

* `Cslib.DistributionTesting.Interactive.IsLabelInvariant`: permutation invariance of a distribution
  property [HermanRothblum2024, Definition 3.5].
* `Cslib.DistributionTesting.Interactive.flattenByPartition`: distribution flattened uniformly over
  the fibers of a partition map `B : α → ι`.
* `Cslib.DistributionTesting.Interactive.numBuckets`, `approxBucket`, `ApproxHistogram`,
  `approxHistogram`, `ApproxHistogram.heavyCount`, `ApproxHistogram.estDistUniform`:
  `τ`-approximate geometric probability buckets and histograms [HermanRothblum2024, Definition 3.6].

## Main results

* `Cslib.DistributionTesting.Interactive.isLabelInvariant_uniform`, `isLabelInvariant_supportCard`,
  `isLabelInvariant_entropy`, `isLabelInvariant_dist_uniform`,
  `IsLabelInvariant.isLabelInvariant_nearTo`, `IsLabelInvariant.isLabelInvariant_farFrom`:
  closure API for label-invariant properties.
* `Cslib.DistributionTesting.Interactive.sum_sq_sub_flattenByPartition`,
  `dist_flattenByPartition_le`: Pythagorean `ℓ₂` identity and Cauchy-Schwarz flattening stability.
* `Cslib.DistributionTesting.Interactive.numBuckets_le`: `O(log(n / τ) / τ)` bucket count bound.
* `Cslib.DistributionTesting.Interactive.dist_flattenByPartition_approxBucket_le`: flattening along
  `τ`-approximate buckets moves `p` by at most `τ`.
* `Cslib.DistributionTesting.Interactive.exists_perm_dist_le_of_same_approxHistogram`:
  permutation-coupling theorem for matching approximate histograms.
* `Cslib.DistributionTesting.Interactive.nearTo_of_same_approxHistogram`,
  `heavyCount_approxHistogram_le_supportCard`, `nearTo_supportCard_le_heavyCount`,
  `abs_dist_uniform_sub_estDistUniform_le`,
  `abs_entropy_sub_le_of_same_approxHistogram`: label-invariant, support, uniformity, and entropy
  approximation corollaries.

## References

* [T. Herman, G. N. Rothblum, *Verifying the Unseen: Interactive Proofs for Label-Invariant
  Distribution Properties*, STOC 2022, pp. 1208-1219][HermanRothblum2022].
* [T. Herman, G. N. Rothblum, *How to Verify Any (Reasonable) Distribution Property:
  Computationally Sound Argument Systems for Distributions*, arXiv:2409.06594][HermanRothblum2024],
  Section 3.1, Definitions 3.5-3.7 and Remark 3.8 (printed pp. 11-12 / PDF pp. 13-14).

Reuses `CslibFrontier.Probability.Entropy.Continuity`, `CslibFrontier.Probability.PMF`, and
`CslibFrontier.Probability.PMF.Event` (authors: Karn Seth, Josha Dekker, Devon Tuma, Kexing Ying,
Renfei Zhou, Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF
open scoped BigOperators

universe u v w

variable {α : Type u} {β : Type v} {ι : Type w}

/-! ### Label-invariant distribution properties -/

/-- A distribution property `P` is *label-invariant* when it is invariant under pushing forward by
every permutation of the domain [HermanRothblum2024, Section 3.1, Definition 3.5]. -/
@[expose] def IsLabelInvariant (P : Set (PMF α)) : Prop :=
  ∀ p ∈ P, ∀ σ : Equiv.Perm α, p.map σ ∈ P

/-- Membership in a label-invariant property is unchanged by permuting labels. -/
theorem IsLabelInvariant.mem_map_iff {P : Set (PMF α)} (hP : IsLabelInvariant P)
    (p : PMF α) (σ : Equiv.Perm α) : p.map σ ∈ P ↔ p ∈ P :=
  ⟨fun h => by
      have hback := hP (p.map σ) h σ.symm
      rwa [PMF.map_comp, σ.symm_comp_self, PMF.map_id] at hback,
    fun h => hP p h σ⟩

/-- Every domain permutation fixes a label-invariant property setwise. -/
theorem IsLabelInvariant.image_map_eq {P : Set (PMF α)} (hP : IsLabelInvariant P)
    (σ : Equiv.Perm α) : (PMF.map σ) '' P = P := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hP q hq σ
  · intro hp
    refine ⟨p.map σ.symm, hP p hp σ.symm, ?_⟩
    rw [PMF.map_comp, σ.self_comp_symm, PMF.map_id]

/-- `FarFrom` a label-invariant property is invariant under domain permutations. -/
theorem IsLabelInvariant.farFrom_map_iff [Fintype α] {P : Set (PMF α)} (hP : IsLabelInvariant P)
    (p : PMF α) (σ : Equiv.Perm α) (ε : ℝ) :
    FarFrom (p.map σ) P ε ↔ FarFrom p P ε := by
  simpa only [hP.image_map_eq σ] using farFrom_map_equiv_iff σ p P ε

/-- `NearTo` a label-invariant property is invariant under domain permutations. -/
theorem IsLabelInvariant.nearTo_map_iff [Fintype α] {P : Set (PMF α)} (hP : IsLabelInvariant P)
    (p : PMF α) (σ : Equiv.Perm α) (ε : ℝ) :
    NearTo (p.map σ) P ε ↔ NearTo p P ε := by
  simpa only [hP.image_map_eq σ] using nearTo_map_equiv_iff σ p P ε

/-- The `ε`-neighborhood `NearTo · P ε` of a label-invariant property is label-invariant. -/
theorem IsLabelInvariant.isLabelInvariant_nearTo [Fintype α] {P : Set (PMF α)}
    (hP : IsLabelInvariant P) (ε : ℝ) : IsLabelInvariant {p | NearTo p P ε} :=
  fun p hp σ => (hP.nearTo_map_iff p σ ε).mpr hp

/-- The `ε`-far region `FarFrom · P ε` of a label-invariant property is label-invariant. -/
theorem IsLabelInvariant.isLabelInvariant_farFrom [Fintype α] {P : Set (PMF α)}
    (hP : IsLabelInvariant P) (ε : ℝ) : IsLabelInvariant {p | FarFrom p P ε} :=
  fun p hp σ => (hP.farFrom_map_iff p σ ε).mpr hp

/-- Uniformity is a label-invariant distribution property. -/
theorem isLabelInvariant_uniform [Fintype α] [Nonempty α] :
    IsLabelInvariant ({uniformOfFintype α} : Set (PMF α)) := by
  rintro p rfl σ
  simp [uniformOfFintype_map_equiv]

/-- Any property depending only on `p.support.ncard` is label-invariant. -/
theorem isLabelInvariant_supportCard (Q : ℕ → Prop) :
    IsLabelInvariant {p : PMF α | Q p.support.ncard} := by
  intro p hp σ
  simpa only [Set.mem_ofPred_eq, PMF.support_map,
    Set.ncard_image_of_injective p.support σ.injective] using hp

/-- Any property depending only on Shannon entropy `entropy p` is label-invariant. -/
theorem isLabelInvariant_entropy [Finite α] (Q : ℝ → Prop) :
    IsLabelInvariant {p : PMF α | Q (entropy p)} := by
  intro p hp σ
  simpa only [Set.mem_ofPred_eq, entropy_map_of_injective p σ.injective] using hp

/-- Any property depending only on statistical distance to uniform is label-invariant. -/
theorem isLabelInvariant_dist_uniform [Fintype α] [Nonempty α] (Q : ℝ → Prop) :
    IsLabelInvariant {p : PMF α | Q (dist p (uniformOfFintype α))} := by
  intro p hp σ
  have hd : dist (p.map σ) (uniformOfFintype α) = dist p (uniformOfFintype α) := by
    conv_lhs => rw [← uniformOfFintype_map_equiv σ]
    exact dist_map_of_injective p (uniformOfFintype α) σ.injective
  simpa only [Set.mem_ofPred_eq, hd] using hp

/-! ### Bucket-flattened distributions and Cauchy-Schwarz stability -/

/-- Flatten a distribution `p` uniformly across each fiber of a partition map `B : α → ι`:
draw `a ~ p`, then resample uniformly from `{x : α | B x = B a}`. -/
@[expose] noncomputable def flattenByPartition [Fintype α] (p : PMF α) (B : α → ι) : PMF α :=
  letI := Classical.decEq ι
  p.bind fun a => uniformOfFinset (Finset.univ.filter fun x => B x = B a)
    ((Finset.singleton_nonempty a).mono
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)))

/-- Closed-form mass of `flattenByPartition p B`: the average mass of `p` on the fiber of `B a`. -/
theorem flattenByPartition_apply_toReal [Fintype α] [DecidableEq ι] (p : PMF α) (B : α → ι)
    (a : α) :
    (flattenByPartition p B a).toReal =
      (∑ x ∈ Finset.univ.filter (fun x => B x = B a), (p x).toReal) /
        ((Finset.univ.filter (fun x => B x = B a)).card : ℝ) := by
  classical
  unfold flattenByPartition
  rw [bind_apply_toReal]
  refine (Finset.sum_congr
      (g := fun x => if B x = B a then
        (p x).toReal / ((Finset.univ.filter fun y => B y = B a).card : ℝ) else 0)
      rfl fun x _ => ?_).trans ?_
  · rw [uniformOfFinset_apply_toReal]
    split_ifs with hmem h h
    · rw [← div_eq_mul_inv]
      congr 3
      ext y
      simp [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact absurd hmem.symm h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact absurd h.symm hmem
    · simp
  · rw [← Finset.sum_filter, ← Finset.sum_div]

/-- Elements in the same fiber of `B` receive identical mass under `flattenByPartition p B`. -/
theorem flattenByPartition_eq_of_eq [Fintype α] (p : PMF α) (B : α → ι) {a b : α}
    (h : B a = B b) : flattenByPartition p B a = flattenByPartition p B b := by
  classical
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [flattenByPartition_apply_toReal, flattenByPartition_apply_toReal, h]

/-- `flattenByPartition p B` preserves the total mass of `p` on every fiber of `B`. -/
theorem sum_flattenByPartition_fiber [Fintype α] [DecidableEq ι] (p : PMF α) (B : α → ι) (i : ι) :
    ∑ a ∈ Finset.univ.filter (fun x => B x = i), (flattenByPartition p B a).toReal =
      ∑ a ∈ Finset.univ.filter (fun x => B x = i), (p a).toReal := by
  set F : Finset α := Finset.univ.filter fun x => B x = i
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  · have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_ne_zero
    have hconst : ∀ a ∈ F, (flattenByPartition p B a).toReal =
        (∑ x ∈ F, (p x).toReal) / (F.card : ℝ) := by
      intro a ha
      rw [flattenByPartition_apply_toReal, (Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

/-- Flattening along a fixed partition is a contraction in statistical distance. -/
theorem dist_flattenByPartition_le_dist [Fintype α] (p q : PMF α) (B : α → ι) :
    dist (flattenByPartition p B) (flattenByPartition q B) ≤ dist p q :=
  dist_bind_le p q _

/-- Pushing a flattened distribution forward along a bijection flattens the pushed distribution
along the transported partition. -/
theorem flattenByPartition_map_equiv [Fintype α] [Fintype β] (p : PMF α) (B : α → ι)
    (e : α ≃ β) :
    (flattenByPartition p B).map e = flattenByPartition (p.map e) (B ∘ e.symm) := by
  classical
  ext b
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  have hmap : ((flattenByPartition p B).map e b).toReal =
      (flattenByPartition p B (e.symm b)).toReal := by
    conv_lhs => rw [← e.apply_symm_apply b, map_apply_of_injective _ e.injective]
  rw [hmap, flattenByPartition_apply_toReal, flattenByPartition_apply_toReal]
  have hcard : (Finset.univ.filter fun y : β => B (e.symm y) = B (e.symm b)).card =
      (Finset.univ.filter fun x : α => B x = B (e.symm b)).card :=
    Finset.card_equiv e.symm fun y => by simp
  have hsum : ∑ y ∈ Finset.univ.filter (fun y : β => B (e.symm y) = B (e.symm b)),
      ((p.map e) y).toReal =
      ∑ x ∈ Finset.univ.filter (fun x : α => B x = B (e.symm b)), (p x).toReal := by
    refine Finset.sum_equiv e.symm (fun y => by simp) fun y _ => ?_
    conv_lhs => rw [← e.apply_symm_apply y, map_apply_of_injective _ e.injective]
  simp only [Function.comp_apply, hcard, hsum]

/-- Flattening along a constant partition recovers the uniform distribution on `α`. -/
@[simp] theorem flattenByPartition_const [Fintype α] [Nonempty α] (p : PMF α)
    (c : ι) : flattenByPartition p (fun _ => c) = uniformOfFintype α := by
  classical
  ext a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [flattenByPartition_apply_toReal]
  simp [uniformOfFintype_apply, sum_toReal, div_eq_mul_inv]

/-- **Pythagorean `ℓ₂` flattening identity**: the squared `ℓ₂` distance between `p` and
`flattenByPartition p B` equals the drop in collision probability. -/
theorem sum_sq_sub_flattenByPartition [Fintype α] (p : PMF α) (B : α → ι) :
    ∑ a, ((p a).toReal - (flattenByPartition p B a).toReal) ^ 2 =
      collisionProbability p - collisionProbability (flattenByPartition p B) := by
  classical
  have hcross : ∑ a, (p a).toReal * (flattenByPartition p B a).toReal =
      ∑ a, (flattenByPartition p B a).toReal ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := B) (t := Finset.univ.image B)
        (fun a _ => Finset.mem_image_of_mem B (Finset.mem_univ a)),
      ← Finset.sum_fiberwise_of_maps_to (g := B) (t := Finset.univ.image B)
        (fun a _ => Finset.mem_image_of_mem B (Finset.mem_univ a))]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hi
    set μ := (flattenByPartition p B a₀).toReal
    have hconst (a : α) (ha : a ∈ Finset.univ.filter fun x => B x = B a₀) :
        (flattenByPartition p B a).toReal = μ :=
      congrArg ENNReal.toReal (flattenByPartition_eq_of_eq p B (Finset.mem_filter.mp ha).2)
    have hfib : ∑ a ∈ Finset.univ.filter (fun x => B x = B a₀),
          (flattenByPartition p B a).toReal =
        ∑ a ∈ Finset.univ.filter (fun x => B x = B a₀), (p a).toReal :=
      sum_flattenByPartition_fiber p B (B a₀)
    calc ∑ a ∈ Finset.univ.filter (fun x => B x = B a₀),
            (p a).toReal * (flattenByPartition p B a).toReal
        = (∑ a ∈ Finset.univ.filter (fun x => B x = B a₀), (p a).toReal) * μ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a ha => by rw [hconst a ha]
      _ = (∑ a ∈ Finset.univ.filter (fun x => B x = B a₀),
            (flattenByPartition p B a).toReal) * μ := by rw [hfib]
      _ = ∑ a ∈ Finset.univ.filter (fun x => B x = B a₀),
            (flattenByPartition p B a).toReal ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a ha => by rw [hconst a ha, sq]
  rw [collisionProbability_eq_sum, collisionProbability_eq_sum]
  have hexp : ∑ a, ((p a).toReal - (flattenByPartition p B a).toReal) ^ 2 =
      ∑ a, (p a).toReal ^ 2 - 2 * ∑ a, (p a).toReal * (flattenByPartition p B a).toReal +
        ∑ a, (flattenByPartition p B a).toReal ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith [hexp, hcross]

/-- Flattening along any partition cannot increase collision probability. -/
theorem collisionProbability_flattenByPartition_le [Fintype α] (p : PMF α) (B : α → ι) :
    collisionProbability (flattenByPartition p B) ≤ collisionProbability p := by
  have h0 : 0 ≤ ∑ a, ((p a).toReal - (flattenByPartition p B a).toReal) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sum_sq_sub_flattenByPartition p B]

/-- **Cauchy-Schwarz flattening stability**: the statistical distance between `p` and
`flattenByPartition p B` is controlled by the drop in collision probability. -/
theorem dist_flattenByPartition_le [Fintype α] (p : PMF α) (B : α → ι) :
    dist p (flattenByPartition p B) ≤
      Real.sqrt (Fintype.card α *
        (collisionProbability p - collisionProbability (flattenByPartition p B))) / 2 := by
  rw [le_div_iff₀ two_pos]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := four_mul_dist_sq_le_card_mul_sum_sq p (flattenByPartition p B)
  rw [sum_sq_sub_flattenByPartition] at hcs
  nlinarith

/-! ### `τ`-approximate probability buckets and histograms -/

/-- Number of geometric buckets `L = ⌈log_{1+τ}(n / τ)⌉` for `τ`-approximate probability
histograms on a domain of size `n` [HermanRothblum2024, Definition 3.6]. -/
@[expose] noncomputable def numBuckets (n : ℕ) (τ : ℝ) : ℕ :=
  ⌈Real.log ((n : ℝ) / τ) / Real.log (1 + τ)⌉₊

/-- The lowest heavy-bucket threshold `((1 + τ) ^ L)⁻¹` is at most `τ / n`. -/
theorem inv_pow_numBuckets_le {n : ℕ} {τ : ℝ} (hn : 0 < n) (hτ : 0 < τ) :
    ((1 + τ) ^ numBuckets n τ)⁻¹ ≤ τ / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1τ : (1 : ℝ) < 1 + τ := by linarith
  have hlog : 0 < Real.log (1 + τ) := Real.log_pos h1τ
  have hpow_pos : (0 : ℝ) < (1 + τ) ^ numBuckets n τ := pow_pos (by linarith) _
  rw [inv_le_iff_one_le_mul₀' hpow_pos, ← div_le_iff₀ (div_pos hτ hnR), one_div_div]
  rcases le_or_gt ((n : ℝ) / τ) 1 with hle | hgt
  · exact hle.trans (one_le_pow₀ h1τ.le)
  · have hceil : Real.log ((n : ℝ) / τ) / Real.log (1 + τ) ≤ numBuckets n τ := Nat.le_ceil _
    have hlog_le : Real.log ((n : ℝ) / τ) ≤ Real.log ((1 + τ) ^ numBuckets n τ) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog).mp hceil
    exact (Real.log_le_log_iff (div_pos hnR hτ) hpow_pos).mp hlog_le

/-- `O(log(n / τ) / τ)` upper bound on the number of geometric buckets for `0 < τ ≤ 1`. -/
theorem numBuckets_le {n : ℕ} {τ : ℝ} (hn : 0 < n) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    numBuckets n τ ≤ ⌈2 * Real.log ((n : ℝ) / τ) / τ⌉₊ := by
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / τ) :=
    Real.log_nonneg ((one_le_div hτ0).mpr (hτ1.trans (Nat.one_le_cast.mpr hn)))
  have hlog_low : τ / 2 ≤ Real.log (1 + τ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1τ
    have hsub : 1 - (1 + τ)⁻¹ = τ / (1 + τ) := by
      field_simp
      ring
    have h2 : τ / 2 ≤ 1 - (1 + τ)⁻¹ := by
      rw [hsub]
      exact div_le_div_of_nonneg_left hτ0.le h1τ (by linarith)
    exact h2.trans h1
  unfold numBuckets
  refine Nat.ceil_mono ?_
  have hdiv : Real.log ((n : ℝ) / τ) / Real.log (1 + τ) ≤
      Real.log ((n : ℝ) / τ) / (τ / 2) :=
    div_le_div_of_nonneg_left hlog_nonneg (by positivity) hlog_low
  exact hdiv.trans_eq (by ring)

/-- Assign each domain element `a` to its `τ`-approximate geometric probability bucket in
`Fin (numBuckets |α| τ + 1)`: bucket `0` holds light elements with `(p a).toReal ≤ (1 + τ) ^ (-L)`,
and bucket `j ≥ 1` holds elements with `(1 + τ) ^ (-j) < (p a).toReal ≤ (1 + τ) ^ (-(j - 1))`
[HermanRothblum2024, Section 3.1, Definition 3.6]. For `τ ≤ 0`, defaults to `0`. -/
noncomputable def approxBucket [Fintype α] (p : PMF α) (τ : ℝ) (a : α) :
    Fin (numBuckets (Fintype.card α) τ + 1) :=
  letI := Classical.dec
  let L := numBuckets (Fintype.card α) τ
  if h : 0 < τ ∧ ((1 + τ) ^ L)⁻¹ < (p a).toReal then
    let j := Nat.find (⟨L, h.2⟩ : ∃ k, ((1 + τ) ^ k)⁻¹ < (p a).toReal)
    ⟨j, Nat.lt_succ_of_le (Nat.find_min' _ h.2)⟩
  else
    0

/-- For `0 < τ`, an element falls in the light bucket `0` iff its mass is at most
`((1 + τ) ^ L)⁻¹`. -/
theorem approxBucket_eq_zero_iff [Fintype α] (p : PMF α) {τ : ℝ} (hτ : 0 < τ) {a : α} :
    approxBucket p τ a = 0 ↔ (p a).toReal ≤ ((1 + τ) ^ numBuckets (Fintype.card α) τ)⁻¹ := by
  classical
  constructor
  · intro h0
    by_contra hgt
    push Not at hgt
    have hcond : 0 < τ ∧ ((1 + τ) ^ numBuckets (Fintype.card α) τ)⁻¹ < (p a).toReal := ⟨hτ, hgt⟩
    have hval : (approxBucket p τ a).val =
        Nat.find (⟨numBuckets (Fintype.card α) τ, hgt⟩ : ∃ k, ((1 + τ) ^ k)⁻¹ < (p a).toReal) := by
      simp only [approxBucket, dite_eq_left hcond]
    have hfind0 : Nat.find (⟨numBuckets (Fintype.card α) τ, hgt⟩ :
        ∃ k, ((1 + τ) ^ k)⁻¹ < (p a).toReal) = 0 := by
      rw [← hval, h0]
      rfl
    have hspec := Nat.find_spec (⟨numBuckets (Fintype.card α) τ, hgt⟩ :
      ∃ k, ((1 + τ) ^ k)⁻¹ < (p a).toReal)
    rw [hfind0, pow_zero, inv_one] at hspec
    exact hspec.not_ge (toReal_apply_le_one p a)
  · intro hle
    have hnot : ¬ (0 < τ ∧ ((1 + τ) ^ numBuckets (Fintype.card α) τ)⁻¹ < (p a).toReal) :=
      fun hc => hc.2.not_ge hle
    simp only [approxBucket, dite_eq_right hnot]

/-- Characterization of a positive `approxBucket` value via `Nat.find`. -/
private theorem approxBucket_pos_eq_find [Fintype α] (p : PMF α) {τ : ℝ} {a : α}
    (hpos : 0 < (approxBucket p τ a).val) :
    0 < τ ∧ ∃ h : ∃ k, ((1 + τ) ^ k)⁻¹ < (p a).toReal, (approxBucket p τ a).val = Nat.find h := by
  classical
  by_cases hcond : 0 < τ ∧ ((1 + τ) ^ numBuckets (Fintype.card α) τ)⁻¹ < (p a).toReal
  · refine ⟨hcond.1, ⟨numBuckets (Fintype.card α) τ, hcond.2⟩, ?_⟩
    simp only [approxBucket, dite_eq_left hcond]
  · simp only [approxBucket, dite_eq_right hcond, Fin.val_zero, lt_self_iff_false] at hpos

/-- Lower bound for heavy buckets (`j ≥ 1`): `((1 + τ) ^ j)⁻¹ < (p a).toReal`. -/
theorem lt_toReal_of_approxBucket_pos [Fintype α] (p : PMF α) {τ : ℝ} {a : α}
    (hpos : 0 < (approxBucket p τ a).val) :
    ((1 + τ) ^ (approxBucket p τ a).val)⁻¹ < (p a).toReal := by
  classical
  obtain ⟨_, h, hval⟩ := approxBucket_pos_eq_find p hpos
  rw [hval]
  exact Nat.find_spec h

/-- Upper bound for heavy buckets (`j ≥ 1`): `(p a).toReal ≤ ((1 + τ) ^ (j - 1))⁻¹`. -/
theorem toReal_le_of_approxBucket_pos [Fintype α] (p : PMF α) {τ : ℝ} {a : α}
    (hpos : 0 < (approxBucket p τ a).val) :
    (p a).toReal ≤ ((1 + τ) ^ ((approxBucket p τ a).val - 1))⁻¹ := by
  classical
  obtain ⟨_, h, hval⟩ := approxBucket_pos_eq_find p hpos
  rw [hval] at hpos ⊢
  exact not_lt.mp (Nat.find_min h (Nat.sub_lt hpos Nat.zero_lt_one))

/-- Permuting the domain transports `approxBucket` equivariantly. -/
@[simp, scoped grind =] theorem approxBucket_map_perm [Fintype α] (p : PMF α) (σ : Equiv.Perm α)
    (τ : ℝ) (a : α) : approxBucket (p.map σ) τ (σ a) = approxBucket p τ a := by
  classical
  have hm : ((p.map σ) (σ a)).toReal = (p a).toReal := by
    rw [map_apply_of_injective p σ.injective]
  simp only [approxBucket, hm]

/-- Pointwise mass difference between two values lying in the same `τ`-approximate bucket. -/
private theorem abs_sub_le_of_same_bucket {n : ℕ} {τ x y : ℝ} (hn : 0 < n) (hτ : 0 < τ)
    (j : Fin (numBuckets n τ + 1))
    (hx0 : j = 0 → 0 ≤ x ∧ x ≤ ((1 + τ) ^ numBuckets n τ)⁻¹)
    (hy0 : j = 0 → 0 ≤ y ∧ y ≤ ((1 + τ) ^ numBuckets n τ)⁻¹)
    (hxpos : 0 < j.val → ((1 + τ) ^ j.val)⁻¹ < x ∧ x ≤ ((1 + τ) ^ (j.val - 1))⁻¹)
    (hypos : 0 < j.val → ((1 + τ) ^ j.val)⁻¹ ≤ y ∧ y ≤ ((1 + τ) ^ (j.val - 1))⁻¹) :
    |x - y| ≤ if j.val = 0 then τ / (n : ℝ) else τ * x := by
  by_cases hj : j.val = 0
  · have hinv := inv_pow_numBuckets_le hn hτ
    obtain ⟨hx1, hx2⟩ := hx0 (Fin.ext hj)
    obtain ⟨hy1, hy2⟩ := hy0 (Fin.ext hj)
    rw [ite_eq_left hj, abs_sub_le_iff]
    constructor <;> linarith
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    obtain ⟨hx1, hx2⟩ := hxpos hjpos
    obtain ⟨hy1, hy2⟩ := hypos hjpos
    have h1τ : (0 : ℝ) < 1 + τ := by linarith
    have hpow : (1 + τ) ^ j.val = (1 + τ) ^ (j.val - 1) * (1 + τ) := by
      rw [← pow_succ, Nat.sub_add_cancel hjpos]
    have hgap : ((1 + τ) ^ (j.val - 1))⁻¹ - ((1 + τ) ^ j.val)⁻¹ =
        τ * ((1 + τ) ^ j.val)⁻¹ := by
      rw [hpow, mul_inv]
      field_simp [h1τ.ne', (pow_pos h1τ _).ne']
      ring
    rw [ite_eq_right hj, abs_sub_le_iff]
    constructor <;> nlinarith

/-- Summing per-bucket pointwise bounds over `α` gives `≤ 2 * τ`. -/
private theorem sum_le_two_mul_of_bucket_bound [Fintype α] (p : PMF α) {τ : ℝ} (hτ : 0 < τ)
    (e : α → ℝ)
    (he : ∀ a, e a ≤ if (approxBucket p τ a).val = 0 then τ / (Fintype.card α : ℝ)
      else τ * (p a).toReal) :
    ∑ a, e a ≤ 2 * τ := by
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩
  have hnR : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hn
  calc ∑ a, e a
      ≤ ∑ a, (τ / (Fintype.card α : ℝ) + τ * (p a).toReal) :=
        Finset.sum_le_sum fun a _ => (he a).trans (by
          split_ifs
          · exact le_add_of_nonneg_right (mul_nonneg hτ.le ENNReal.toReal_nonneg)
          · exact le_add_of_nonneg_left (div_nonneg hτ.le hnR.le))
    _ = 2 * τ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hnR.ne', ← Finset.mul_sum, sum_toReal, mul_one]
        ring

/-- **Geometric bucket flattening bound**: flattening `p` along its `τ`-approximate buckets moves
`p` by at most `τ` in statistical distance. -/
theorem dist_flattenByPartition_approxBucket_le [Fintype α] (p : PMF α) {τ : ℝ} (hτ : 0 < τ) :
    dist p (flattenByPartition p (approxBucket p τ)) ≤ τ := by
  classical
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩
  set B := approxBucket p τ
  have hsum : ∑ a, |(p a).toReal - (flattenByPartition p B a).toReal| ≤ 2 * τ := by
    refine sum_le_two_mul_of_bucket_bound p hτ _ fun a => ?_
    set F := Finset.univ.filter fun x => B x = B a
    have hFne : F.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
    have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
    have hflat : (flattenByPartition p B a).toReal = (∑ x ∈ F, (p x).toReal) / (F.card : ℝ) :=
      flattenByPartition_apply_toReal p B a
    refine abs_sub_le_of_same_bucket hn hτ (B a)
      (fun h0 => ⟨ENNReal.toReal_nonneg, (approxBucket_eq_zero_iff p hτ).mp h0⟩)
      (fun h0 => ⟨ENNReal.toReal_nonneg, by
        rw [hflat, div_le_iff₀ hFpos]
        refine (Finset.sum_le_sum fun x hx =>
          (approxBucket_eq_zero_iff p hτ).mp ((Finset.mem_filter.mp hx).2.trans h0)).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]⟩)
      (fun hpos => ⟨lt_toReal_of_approxBucket_pos p hpos, toReal_le_of_approxBucket_pos p hpos⟩)
      (fun hpos => ⟨by
        rw [hflat, le_div_iff₀ hFpos]
        refine le_of_eq_of_le (by rw [← mul_comm, ← nsmul_eq_mul, ← Finset.sum_const])
          (Finset.sum_le_sum fun x hx => ?_)
        have hBx : approxBucket p τ x = B a := (Finset.mem_filter.mp hx).2
        have hxpos : 0 < (approxBucket p τ x).val := by rwa [hBx]
        have hle := (lt_toReal_of_approxBucket_pos p hxpos).le
        rwa [hBx] at hle,
        by
          rw [hflat, div_le_iff₀ hFpos]
          refine (Finset.sum_le_sum
              (g := fun _ => ((1 + τ) ^ ((B a).val - 1))⁻¹) fun x hx => ?_).trans_eq ?_
          · have hBx : approxBucket p τ x = B a := (Finset.mem_filter.mp hx).2
            have hxpos : 0 < (approxBucket p τ x).val := by rwa [hBx]
            have hle := toReal_le_of_approxBucket_pos p hxpos
            rwa [hBx] at hle
          · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]⟩)
  rw [dist_eq]
  linarith

/-- A `τ`-approximate probability histogram on a domain of size `n` records the cardinality of each
of the `numBuckets n τ + 1` probability buckets [HermanRothblum2024, Section 3.1, Definition 3.6].
-/
@[ext]
structure ApproxHistogram (n : ℕ) (τ : ℝ) where
  /-- Number of domain elements falling in each bucket (`0` is light, `j ≥ 1` is geometric). -/
  counts : Fin (numBuckets n τ + 1) → ℕ
  /-- The bucket sizes sum to the domain size `n`. -/
  sum_counts : ∑ j, counts j = n

/-- Number of heavy (non-light) elements recorded in an approximate histogram. -/
@[expose] noncomputable def ApproxHistogram.heavyCount {n : ℕ} {τ : ℝ}
    (h : ApproxHistogram n τ) : ℕ :=
  n - h.counts 0

/-- Heavy count never exceeds the domain size. -/
theorem ApproxHistogram.heavyCount_le {n : ℕ} {τ : ℝ} (h : ApproxHistogram n τ) :
    h.heavyCount ≤ n :=
  Nat.sub_le n (h.counts 0)

scoped grind_pattern ApproxHistogram.heavyCount_le => h.heavyCount

/-- Estimate of statistical distance to the uniform distribution computed solely from an
approximate histogram using the lower endpoint `((1 + τ) ^ j)⁻¹` on each heavy bucket `j ≥ 1` and
`0` on the light bucket `0`. -/
@[expose] noncomputable def ApproxHistogram.estDistUniform {n : ℕ} {τ : ℝ}
    (h : ApproxHistogram n τ) : ℝ :=
  (∑ j : Fin (numBuckets n τ + 1),
    (h.counts j : ℝ) *
      |(if j.val = 0 then (0 : ℝ) else ((1 + τ) ^ j.val)⁻¹) - (n : ℝ)⁻¹|) / 2

/-- The `τ`-approximate probability histogram of a discrete distribution `p` on a finite domain `α`
[HermanRothblum2024, Section 3.1, Definition 3.6]. -/
noncomputable def approxHistogram [Fintype α] (p : PMF α) (τ : ℝ) :
    ApproxHistogram (Fintype.card α) τ where
  counts j := (Finset.univ.filter fun a => approxBucket p τ a = j).card
  sum_counts := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := approxBucket p τ) (s := Finset.univ)
        (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm

/-- Bucket counts of `approxHistogram p τ`. -/
@[simp, scoped grind =] theorem approxHistogram_counts [Fintype α] (p : PMF α) (τ : ℝ)
    (j : Fin (numBuckets (Fintype.card α) τ + 1)) :
    (approxHistogram p τ).counts j = (Finset.univ.filter fun a => approxBucket p τ a = j).card := by
  rw [approxHistogram]

/-- The approximate histogram is label-invariant under all domain permutations. -/
@[simp, scoped grind =] theorem approxHistogram_map_perm [Fintype α] (p : PMF α)
    (σ : Equiv.Perm α) (τ : ℝ) :
    approxHistogram (p.map σ) τ = approxHistogram p τ := by
  ext j
  simp only [approxHistogram_counts]
  refine Finset.card_equiv σ.symm fun a => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← approxBucket_map_perm p σ τ (σ.symm a), σ.apply_symm_apply]

/-! ### Permutation coupling and approximation corollaries -/

/-- **Fundamental permutation-coupling theorem**: two distributions with identical `τ`-approximate
probability histograms agree up to a domain permutation within statistical distance `τ`. -/
theorem exists_perm_dist_le_of_same_approxHistogram [Fintype α] {p q : PMF α} {τ : ℝ}
    (hτ : 0 < τ) (h : approxHistogram p τ = approxHistogram q τ) :
    ∃ σ : Equiv.Perm α, dist (p.map σ) q ≤ τ := by
  classical
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩
  have hfib (j : Fin (numBuckets (Fintype.card α) τ + 1)) :
      Fintype.card {a : α // approxBucket p τ a = j} =
        Fintype.card {a : α // approxBucket q τ a = j} := by
    have hj := congrArg (fun H => H.counts j) h
    simpa only [approxHistogram_counts, Fintype.card_subtype] using hj
  let eFib (j : Fin (numBuckets (Fintype.card α) τ + 1)) :
      {a : α // approxBucket p τ a = j} ≃ {a : α // approxBucket q τ a = j} :=
    Fintype.equivOfCardEq (hfib j)
  let σ : Equiv.Perm α :=
    ((Equiv.sigmaFiberEquiv (approxBucket p τ)).symm.trans
      (Equiv.sigmaCongrRight eFib)).trans (Equiv.sigmaFiberEquiv (approxBucket q τ))
  have hσ (a : α) : approxBucket q τ (σ a) = approxBucket p τ a :=
    (eFib (approxBucket p τ a) ⟨a, rfl⟩).property
  refine ⟨σ, ?_⟩
  have hdist : dist (p.map σ) q = (∑ a, |(p a).toReal - (q (σ a)).toReal|) / 2 := by
    rw [dist_eq, ← Equiv.sum_comp σ]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [map_apply_of_injective p σ.injective]
  have hsum : ∑ a, |(p a).toReal - (q (σ a)).toReal| ≤ 2 * τ :=
    sum_le_two_mul_of_bucket_bound p hτ _ fun a =>
      abs_sub_le_of_same_bucket hn hτ (approxBucket p τ a)
        (fun h0 => ⟨ENNReal.toReal_nonneg, (approxBucket_eq_zero_iff p hτ).mp h0⟩)
        (fun h0 => ⟨ENNReal.toReal_nonneg,
          (approxBucket_eq_zero_iff q hτ).mp ((hσ a).trans h0)⟩)
        (fun hpos => ⟨lt_toReal_of_approxBucket_pos p hpos, toReal_le_of_approxBucket_pos p hpos⟩)
        (fun hpos => by
          have hqpos : 0 < (approxBucket q τ (σ a)).val := by rwa [hσ a]
          exact ⟨by simpa only [hσ a] using (lt_toReal_of_approxBucket_pos q hqpos).le,
            by simpa only [hσ a] using toReal_le_of_approxBucket_pos q hqpos⟩)
  rw [hdist]
  linarith

/-- Any distribution sharing its `τ`-approximate histogram with a member of a label-invariant
property `P` is `τ`-near to `P`. -/
theorem nearTo_of_same_approxHistogram [Fintype α] {P : Set (PMF α)} (hP : IsLabelInvariant P)
    {p q : PMF α} (hq : q ∈ P) {τ : ℝ} (hτ : 0 < τ)
    (h : approxHistogram p τ = approxHistogram q τ) : NearTo p P τ := by
  obtain ⟨σ, hσ⟩ := exists_perm_dist_le_of_same_approxHistogram hτ h
  refine ⟨q.map σ.symm, hP q hq σ.symm, ?_⟩
  have hback : dist (p.map σ) q = dist p (q.map σ.symm) := by
    rw [← dist_map_of_injective (p.map σ) q σ.symm.injective, PMF.map_comp,
      σ.symm_comp_self, PMF.map_id]
  rwa [← hback]

/-- Every heavy element of `approxHistogram p τ` lies in `p.support`, so
`heavyCount ≤ p.support.ncard`. -/
theorem heavyCount_approxHistogram_le_supportCard [Fintype α] (p : PMF α) (τ : ℝ) :
    (approxHistogram p τ).heavyCount ≤ p.support.ncard := by
  classical
  set H : Finset α := Finset.univ.filter fun a => approxBucket p τ a ≠ 0
  have hcompl : (approxHistogram p τ).heavyCount = H.card := by
    rw [ApproxHistogram.heavyCount, approxHistogram_counts]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : α => approxBucket p τ a = 0)
    have heq : (Finset.univ.filter fun a => ¬ approxBucket p τ a = 0) = H := by
      ext a
      simp [H, ne_eq]
    rw [Finset.card_univ, heq] at h
    omega
  rw [hcompl, ← Set.ncard_coe_finset H]
  refine Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _)
  have hne : approxBucket p τ a ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  have hpos : 0 < (approxBucket p τ a).val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
  have hτ : 0 < τ := (approxBucket_pos_eq_find p hpos).1
  have hlt : 0 < (p a).toReal :=
    (inv_pos.mpr (pow_pos (by linarith) _)).trans (lt_toReal_of_approxBucket_pos p hpos)
  exact (PMF.mem_support_iff p a).mpr fun hzero => by simp [hzero] at hlt

/-- For `0 < τ < 1`, truncating `p` to the heavy elements of `approxHistogram p τ` moves `p` by at
most `τ`, witnessing `NearTo p {q | q.support.ncard ≤ (approxHistogram p τ).heavyCount} τ`. -/
theorem nearTo_supportCard_le_heavyCount [Fintype α] (p : PMF α) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    NearTo p {q | q.support.ncard ≤ (approxHistogram p τ).heavyCount} τ := by
  classical
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩
  have hnR : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hn
  set H : Finset α := Finset.univ.filter fun a => approxBucket p τ a ≠ 0
  have hHcard : H.card = (approxHistogram p τ).heavyCount := by
    rw [ApproxHistogram.heavyCount, approxHistogram_counts]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : α => approxBucket p τ a = 0)
    have heq : (Finset.univ.filter fun a => ¬ approxBucket p τ a = 0) = H := by
      ext a
      simp [H, ne_eq]
    rw [Finset.card_univ, heq] at h
    omega
  have hcompl : (p.toOuterMeasure (H : Set α)ᶜ).toReal ≤ τ := by
    rw [toOuterMeasure_apply_toReal]
    refine (Finset.sum_le_sum fun a _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hnR.ne'])
    split_ifs with ha
    · have h0 : approxBucket p τ a = 0 := by simpa [H] using ha
      exact ((approxBucket_eq_zero_iff p hτ0).mp h0).trans (inv_pow_numBuckets_le hn hτ0)
    · exact div_nonneg hτ0.le hnR.le
  have hpos : 0 < (p.toOuterMeasure (H : Set α)).toReal := by
    linarith [toOuterMeasure_toReal_add_compl p (H : Set α)]
  have hevent : ∃ a ∈ (H : Set α), a ∈ p.support :=
    (toOuterMeasure_toReal_pos_iff p (H : Set α)).mp hpos
  refine ⟨p.filter (H : Set α) hevent, ?_, ?_⟩
  · calc (p.filter (H : Set α) hevent).support.ncard
        ≤ (H : Set α).ncard :=
          Set.ncard_le_ncard (fun a ha => ((PMF.mem_support_filter_iff hevent).mp ha).1)
            H.finite_toSet
      _ = (approxHistogram p τ).heavyCount := by rw [Set.ncard_coe_finset, hHcard]
  · rwa [dist_filter]

/-- `ApproxHistogram.estDistUniform` approximates `dist p (uniformOfFintype α)` within `τ`. -/
theorem abs_dist_uniform_sub_estDistUniform_le [Fintype α] [Nonempty α] (p : PMF α) {τ : ℝ}
    (hτ : 0 < τ) :
    |dist p (uniformOfFintype α) - (approxHistogram p τ).estDistUniform| ≤ τ := by
  classical
  have hn : 0 < Fintype.card α := Fintype.card_pos
  let v : α → ℝ := fun a =>
    if (approxBucket p τ a).val = 0 then 0 else ((1 + τ) ^ (approxBucket p τ a).val)⁻¹
  have hest : (approxHistogram p τ).estDistUniform =
      (∑ a, |v a - (Fintype.card α : ℝ)⁻¹|) / 2 := by
    unfold ApproxHistogram.estDistUniform
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := approxBucket p τ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [approxHistogram_counts, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => by simp only [v, (Finset.mem_filter.mp ha).2]
  have hdist : dist p (uniformOfFintype α) =
      (∑ a, |(p a).toReal - (Fintype.card α : ℝ)⁻¹|) / 2 := by
    simp [dist_eq, uniformOfFintype_apply]
  have hsum : ∑ a, |(p a).toReal - v a| ≤ 2 * τ := by
    refine sum_le_two_mul_of_bucket_bound p hτ _ fun a =>
      abs_sub_le_of_same_bucket hn hτ (approxBucket p τ a)
        (fun h0 => ⟨ENNReal.toReal_nonneg, (approxBucket_eq_zero_iff p hτ).mp h0⟩)
        (fun h0 => by
          simp only [v, h0, Fin.val_zero, ↓reduceIte]
          exact ⟨le_rfl, inv_nonneg.mpr (pow_nonneg (by linarith) _)⟩)
        (fun hpos => ⟨lt_toReal_of_approxBucket_pos p hpos, toReal_le_of_approxBucket_pos p hpos⟩)
        (fun hpos => by
          have hne : (approxBucket p τ a).val ≠ 0 := hpos.ne'
          simp only [v, ite_eq_right hne]
          exact ⟨le_rfl,
            inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ 1))⟩)
  have hdiff : |(∑ a, |(p a).toReal - (Fintype.card α : ℝ)⁻¹|) -
      (∑ a, |v a - (Fintype.card α : ℝ)⁻¹|)| ≤ 2 * τ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans hsum)
    simpa only [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub ((p a).toReal - (Fintype.card α : ℝ)⁻¹)
        (v a - (Fintype.card α : ℝ)⁻¹)
  rw [hdist, hest, ← sub_div, abs_div, abs_two]
  linarith

/-- Two distributions with matching `τ`-approximate histograms have distances to uniform within `τ`.
-/
theorem abs_dist_uniform_sub_le_of_same_approxHistogram [Fintype α] [Nonempty α] {p q : PMF α}
    {τ : ℝ} (hτ : 0 < τ) (h : approxHistogram p τ = approxHistogram q τ) :
    |dist p (uniformOfFintype α) - dist q (uniformOfFintype α)| ≤ τ := by
  obtain ⟨σ, hσ⟩ := exists_perm_dist_le_of_same_approxHistogram hτ h
  have hperm : dist (p.map σ) (uniformOfFintype α) = dist p (uniformOfFintype α) := by
    conv_lhs => rw [← uniformOfFintype_map_equiv σ]
    exact dist_map_of_injective p (uniformOfFintype α) σ.injective
  rw [← hperm]
  exact (abs_dist_sub_le (p.map σ) q (uniformOfFintype α)).trans hσ

/-- Two distributions with identical `τ`-approximate histograms have Shannon entropies within
`τ * log₂ |α| + condEntropyModulus τ`. -/
theorem abs_entropy_sub_le_of_same_approxHistogram [Fintype α] {p q : PMF α} {τ : ℝ} (hτ : 0 < τ)
    (h : approxHistogram p τ = approxHistogram q τ) :
    |entropy p - entropy q| ≤ τ * Real.logb 2 (Fintype.card α) + condEntropyModulus τ := by
  obtain ⟨σ, hσ⟩ := exists_perm_dist_le_of_same_approxHistogram hτ h
  rw [← entropy_map_of_injective p σ.injective]
  exact abs_entropy_sub_le hσ

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity and boundary witness for `IsLabelInvariant`: uniformity on `Bool` is
label-invariant, whereas the singleton `{PMF.pure false}` is not. -/
private example :
    IsLabelInvariant ({uniformOfFintype Bool} : Set (PMF Bool)) ∧
      ¬ IsLabelInvariant ({PMF.pure false} : Set (PMF Bool)) := by
  refine ⟨isLabelInvariant_uniform, fun h => ?_⟩
  have hswap := h (PMF.pure false) rfl (Equiv.swap false true)
  have heq : (PMF.pure false).map (Equiv.swap false true) = PMF.pure true := by
    simp
  rw [heq, Set.mem_singleton_iff] at hswap
  have happly := congrArg (fun μ : PMF Bool => μ true) hswap
  simp at happly

/-- Boundary witness for support cardinality, `flattenByPartition`, and `approxHistogram` on `Bool`:
a point mass has support `1`, flattens to uniform under the constant partition, and shares its
approximate histogram with the opposite point mass. -/
private example :
    (PMF.pure false).support.ncard = 1 ∧
      flattenByPartition (PMF.pure false) (fun _ : Bool => ()) = uniformOfFintype Bool ∧
      approxHistogram (PMF.pure false) (1 / 2) = approxHistogram (PMF.pure true) (1 / 2) := by
  refine ⟨by simp, flattenByPartition_const _ (), ?_⟩
  have h : (PMF.pure false).map (Equiv.swap false true) = PMF.pure true := by simp
  rw [← h, approxHistogram_map_perm]

end Cslib.DistributionTesting.Interactive
