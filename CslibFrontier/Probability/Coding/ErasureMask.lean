/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ErasureDistance
public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.ErasureChannel
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Data.Fintype.Powerset

/-!
# The distribution of erasure masks

A fixed mask determines an observation from a transmitted word. In a
memoryless erasure channel, the mass of a mask is a product of the erasure
and retention probabilities. Summing masks by cardinality gives the
binomial law for the number of erased positions.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability
open scoped unitInterval

variable {ι A : Type*} [Fintype ι]

/-- The observation obtained by erasing exactly the positions in `J`. -/
def erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) (i : ι) : Option A :=
  if i ∈ J then none else some (x i)

omit [Fintype ι] in
/-- A masked coordinate is erased and every other coordinate is preserved. -/
theorem erasureObservation_apply [DecidableEq ι] (J : Finset ι) (x : ι → A) (i : ι) :
    erasureObservation J x i = (if i ∈ J then none else some (x i)) := by
  simp only [erasureObservation]

omit [Fintype ι] in
/-- The transmitted word agrees with its observation under any erasure mask. -/
theorem erasureAgrees_erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) :
    erasureAgrees x (erasureObservation J x) := by
  rw [erasureAgrees_iff]
  intro i a ha
  by_cases hi : i ∈ J
  · simp [erasureObservation_apply, hi] at ha
  · simpa [erasureObservation_apply, hi] using ha

/-- For a fixed transmitted word, the probability of erasing precisely `J`
is `p^|J| (1-p)^(n-|J|)`, with `p=1-η`. -/
theorem erasureChannel_toOuterMeasure_exact_mask [Finite A]
    (η : I) (x : ι → A) (J : Finset ι) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | ∀ i, y i = none ↔ i ∈ J}).toReal =
        (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) := by
  classical
  have hpi := PMF.toOuterMeasure_pi_forall (erasureChannel η ∘ x)
    (fun i => {z | z = none ↔ i ∈ J})
  simp only [Set.mem_ofPred_eq] at hpi
  rw [hpi, ENNReal.toReal_prod]
  have hp (i : ι) :
      (((erasureChannel η ∘ x) i).toOuterMeasure {z | z = none ↔ i ∈ J}).toReal =
        if i ∈ J then 1 - η.val else η.val := by
    change ((erasureChannel η (x i)).toOuterMeasure _).toReal = _
    rw [erasureChannel, _root_.PMF.toOuterMeasure_map_apply]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, show (fun b : Bool => if b then some (x i) else none) ⁻¹'
        {z | z = none ↔ i ∈ J} = {false} by
          ext b
          cases b <;> simp [hi]]
      exact (congrArg ENNReal.toReal (_root_.PMF.toOuterMeasure_apply_singleton _ _)).trans
        (PMF.coin_apply_toReal η false)
    · rw [ite_eq_right hi, show (fun b : Bool => if b then some (x i) else none) ⁻¹'
        {z | z = none ↔ i ∈ J} = {true} by
          ext b
          cases b <;> simp [hi]]
      exact (congrArg ENNReal.toReal (_root_.PMF.toOuterMeasure_apply_singleton _ _)).trans
        (PMF.coin_apply_toReal η true)
  rw [prod_congr rfl fun i _ => hp i, prod_ite, prod_const, prod_const,
    filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, card_univ_sdiff]

/-- The fixed-mask observation has exactly its prescribed erasure positions. -/
theorem erasedCoordinates_erasureObservation [DecidableEq ι] (J : Finset ι) (x : ι → A) :
    erasedCoordinates (erasureObservation J x) = J := by
  ext i
  by_cases hi : i ∈ J <;> simp [erasureObservation_apply, hi]

/-- Specifying the erased coordinates and the surviving symbols determines
the entire observation. -/
theorem erasedCoordinates_eq_and_erasureAgrees_iff [DecidableEq ι] (J : Finset ι) (x : ι → A)
    (y : ι → Option A) :
    erasedCoordinates y = J ∧ erasureAgrees x y ↔ y = erasureObservation J x := by
  constructor
  · rintro ⟨hJ, ha⟩
    funext i
    by_cases hi : i ∈ J
    · rw [erasureObservation_apply, ite_eq_left hi]
      exact (mem_erasedCoordinates y i).1 (hJ ▸ hi)
    · rw [erasureObservation_apply, ite_eq_right hi]
      cases he : y i with
      | none => exact (hi (hJ ▸ (mem_erasedCoordinates y i).2 he)).elim
      | some a => rw [(erasureAgrees_iff.mp ha) _ _ he]
  · rintro rfl
    exact ⟨erasedCoordinates_erasureObservation J x, erasureAgrees_erasureObservation J x⟩

open Classical in
/-- A fixed erasure mask produces exactly one observation on the channel's support.
An additional condition therefore either keeps all the mass of that mask or none. -/
theorem erasureChannel_toOuterMeasure_exact_mask_and [DecidableEq ι] [Finite A]
    (η : I) (x : ι → A) (J : Finset ι) (P : (ι → Option A) → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | (∀ i, y i = none ↔ i ∈ J) ∧ P y}).toReal =
        if P (erasureObservation J x) then
          (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) else 0 := by
  classical
  let μ := PMF.pi (erasureChannel η ∘ x)
  let E : Set (ι → Option A) := {y | ∀ i, y i = none ↔ i ∈ J}
  have hy (y : ι → Option A) (hμ : y ∈ μ.support) (hJ : y ∈ E) :
      y = erasureObservation J x := by
    apply (erasedCoordinates_eq_and_erasureAgrees_iff J x y).mp
    exact ⟨Finset.ext fun i => (mem_erasedCoordinates y i).trans (hJ i),
      erasureAgrees_of_mem_support η hμ⟩
  by_cases hP : P (erasureObservation J x)
  · rw [ite_eq_left hP, ← erasureChannel_toOuterMeasure_exact_mask η x J]
    congr 1
    refine PMF.toOuterMeasure_congr_on_support μ fun y hμ => ?_
    exact ⟨And.left, fun hJ => ⟨hJ, hy y hμ hJ ▸ hP⟩⟩
  · rw [ite_eq_right hP, ← ENNReal.toReal_zero]
    congr 1
    rw [← μ.toOuterMeasure.empty]
    refine PMF.toOuterMeasure_congr_on_support μ fun y hμ => ?_
    exact ⟨fun h => (hP (hy y hμ h.1 ▸ h.2)).elim, False.elim⟩

open Classical in
/-- The total probability of an event is the sum of its probabilities on the
individual erasure masks. -/
theorem erasureChannel_toOuterMeasure_sum_masks [Finite A]
    (η : I) (x : ι → A) (P : (ι → Option A) → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | P y}).toReal =
      ∑ J : Finset ι, if P (erasureObservation J x) then
        (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card) else 0 := by
  classical
  let μ := PMF.pi (erasureChannel η ∘ x)
  let E (J : Finset ι) : Set (ι → Option A) := {y | (∀ i, y i = none ↔ i ∈ J) ∧ P y}
  have heq (y : ι → Option A) (J : Finset ι) :
      y ∈ E J ↔ erasedCoordinates y = J ∧ P y := by
    simp only [E, Set.mem_ofPred_eq, Finset.ext_iff, mem_erasedCoordinates]
  have hdisj : ((univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint E := by
    intro J _ K _ hne
    refine Set.disjoint_left.mpr fun y hJ hK => hne ?_
    exact ((heq y J).mp hJ).1.symm.trans ((heq y K).mp hK).1
  have hcover : {y | P y} = ⋃ J ∈ (univ : Finset (Finset ι)), E J := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_univ, exists_true_left, heq]
    exact ⟨fun h => ⟨erasedCoordinates y, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  change (μ.toOuterMeasure {y | P y}).toReal = _
  rw [hcover, PMF.toOuterMeasure_biUnion_finset μ univ hdisj, ENNReal.toReal_sum]
  · exact sum_congr rfl fun J _ => erasureChannel_toOuterMeasure_exact_mask_and η x J P
  · intro J _
    exact PMF.toOuterMeasure_ne_top μ (E J)

open Classical in
/-- The number of erased positions has the binomial law. -/
theorem erasureChannel_toOuterMeasure_erasureCount [Finite A]
    (η : I) (x : ι → A) (P : ℕ → Prop) :
    ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | P (erasedCoordinates y).card}).toReal =
      ∑ k ∈ range (Fintype.card ι + 1) with P k,
        ((Fintype.card ι).choose k : ℝ) * (1 - η.val) ^ k * η.val ^ (Fintype.card ι - k) := by
  classical
  rw [erasureChannel_toOuterMeasure_sum_masks]
  simp only [erasedCoordinates_erasureObservation]
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (Fintype.card ι + 1))
      (fun J _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ J)))]
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have hshell :
      (univ.filter fun J : Finset ι => J.card = k) = (univ : Finset ι).powersetCard k := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  rw [hshell]
  by_cases hk : P k
  · rw [ite_eq_left hk, sum_congr rfl (g := fun _ => (1 - η.val) ^ k *
      η.val ^ (Fintype.card ι - k)) fun J hJ => by
        rw [(mem_powersetCard.mp hJ).2, ite_eq_left hk],
      sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [ite_eq_right hk]
    exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2, ite_eq_right hk]

end Cslib.Code
