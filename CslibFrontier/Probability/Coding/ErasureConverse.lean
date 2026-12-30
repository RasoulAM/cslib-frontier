/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.ErasureMask
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting successful decisions under erasures

For a fixed erasure mask, any decoder can recover at most one codeword
per possible observation. The channel's independent mask law gives the
probability of that observation pattern.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability
open scoped unitInterval

variable {ι A : Type*} [Fintype ι]

/-- Under a fixed erasure mask a decoder can succeed on at most
`q^(n−|J|)` codewords, the counting step of [Roth2006], Problem 4.32(1),
pp. 134–135. -/
theorem card_filter_erasureObservation_decode_eq_le [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (C.filter fun x => D (erasureObservation J x) = some x).card ≤
      Fintype.card A ^ (Fintype.card ι - J.card) := by
  classical
  let S : Finset ι := univ \ J
  have hinj : Set.InjOn S.restrict
      (C.filter fun x => D (erasureObservation J x) = some x : Set (ι → A)) := by
    intro x hx y hy h
    have hxy : erasureObservation J x = erasureObservation J y := by
      funext i
      by_cases hi : i ∈ J
      · simp only [erasureObservation_apply, ite_eq_left hi]
      · have hS : i ∈ S := mem_sdiff.mpr ⟨mem_univ _, hi⟩
        simp only [erasureObservation_apply, ite_eq_right hi, Option.some.injEq]
        exact congrFun h ⟨i, hS⟩
    exact Option.some.inj (((mem_filter.mp hx).2.symm.trans (congrArg D hxy)).trans
      (mem_filter.mp hy).2)
  have h := card_le_card_of_injOn S.restrict (t := univ) (fun _ _ => mem_univ _) hinj
  rwa [card_univ, Fintype.card_fun, Fintype.card_coe, show S.card = _ from card_univ_sdiff J] at h

/-- The number of words on which a decoder fails under a fixed mask is at least
the size of the code minus the number of possible observations. -/
private theorem sub_card_le_card_filter_erasureObservation_decode_ne [DecidableEq ι] [Fintype A]
    [DecidableEq A] (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    C.card - Fintype.card A ^ (Fintype.card ι - J.card) ≤
      (C.filter fun x => D (erasureObservation J x) ≠ some x).card := by
  have h := card_filter_erasureObservation_decode_eq_le C J D
  have hp := card_filter_add_card_filter_not (s := C) (fun x => D (erasureObservation J x) = some x)
  exact Nat.sub_le_of_le_add
    (hp.symm.trans_le ((Nat.add_le_add_right h _).trans_eq (Nat.add_comm _ _)))

private theorem sub_pow_le_card_failures [DecidableEq ι] [Fintype A] [DecidableEq A]
    (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤
      ((C.filter fun x => D (erasureObservation J x) ≠ some x).card : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast Nat.sub_le_iff_le_add.mp
    (sub_card_le_card_filter_erasureObservation_decode_ne C J D)

open Classical in
/-- For a fixed mask of positive probability, the sum over codewords of the
conditional decoding failure probabilities is bounded by the difference between
the code size and the number of possible observations. This is the fixed-mask
bound in [Roth2006], Problem 4.32(2), p. 135. -/
theorem sub_pow_le_sum_erasureChannel_conditional_exact_mask_decode_ne [Fintype A]
    (η : I) (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A))
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤
      ∑ x ∈ C,
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | (∀ i, y i = none ↔ i ∈ J) ∧ D y ≠ some x}).toReal /
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | ∀ i, y i = none ↔ i ∈ J}).toReal := by
  classical
  calc
    _ ≤ ((C.filter fun x => D (erasureObservation J x) ≠ some x).card : ℝ) :=
      sub_pow_le_card_failures C J D
    _ = _ := by
      rw [← sum_boole]
      refine sum_congr rfl fun x _ => ?_
      rw [erasureChannel_toOuterMeasure_exact_mask_and η x J (fun y => D y ≠ some x),
        erasureChannel_toOuterMeasure_exact_mask]
      split_ifs <;> simp [hJ.ne']

open Classical in
/-- Some transmitted word has joint decoding failure and tail probability
at least the tail probability multiplied by the fixed-mask counting bound.
The tail consists of observations with at least `t` erasures. -/
private theorem exists_mul_erasureTail_le_channel_joint_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (t : ℕ)
    (D : (ι → Option A) → Option (ι → A)) :
    ∃ x ∈ C,
      (1 - (Fintype.card A : ℝ) ^ (Fintype.card ι - t) / C.card) *
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | t ≤ (erasedCoordinates y).card}).toReal ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | t ≤ (erasedCoordinates y).card ∧ D y ≠ some x}).toReal := by
  classical
  let w (J : Finset ι) := (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)
  let S := (univ : Finset (Finset ι)).filter fun J => t ≤ J.card
  let T := ∑ J ∈ S, w J
  let F (x : ι → A) := ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
    {y | t ≤ (erasedCoordinates y).card ∧ D y ≠ some x}).toReal
  let N : ℝ := (Fintype.card A : ℝ) ^ (Fintype.card ι - t)
  have hT (x : ι → A) :
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure {y | t ≤ (erasedCoordinates y).card}).toReal =
        T := by
    rw [erasureChannel_toOuterMeasure_sum_masks]
    simp only [erasedCoordinates_erasureObservation, T, S, sum_filter, w]
  have hF (x : ι → A) : F x = ∑ J ∈ S, if D (erasureObservation J x) ≠ some x then w J else 0 := by
    dsimp only [F]
    rw [erasureChannel_toOuterMeasure_sum_masks]
    simp only [erasedCoordinates_erasureObservation, S, sum_filter, w, ite_and]
  have hsum : (C.card - N) * T ≤ ∑ x ∈ C, F x := by
    simp only [hF, sum_comm (s := C) (t := S), T, mul_sum]
    refine sum_le_sum fun J hJ => ?_
    have htJ := (mem_filter.mp hJ).2
    have hpow : (Fintype.card A : ℝ) ^ (Fintype.card ι - J.card) ≤ N :=
      pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A)) (Nat.sub_le_sub_left htJ _)
    have hle := (sub_le_sub_left hpow (C.card : ℝ)).trans (sub_pow_le_card_failures C J D)
    have hw : 0 ≤ w J := mul_nonneg (pow_nonneg (sub_nonneg.mpr η.property.2) _)
      (pow_nonneg η.property.1 _)
    refine (mul_le_mul_of_nonneg_right hle hw).trans_eq ?_
    rw [← sum_boole, sum_mul]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC
  have havg : ∃ x ∈ C, (1 - N / C.card) * T ≤ F x := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty hC h
    rw [sum_const, nsmul_eq_mul] at hlt
    have heq : (C.card : ℝ) * ((1 - N / C.card) * T) = (C.card - N) * T := by
      field_simp
    rw [heq] at hlt
    exact hsum.not_gt hlt
  obtain ⟨x, hx, hbound⟩ := havg
  exact ⟨x, hx, hT x ▸ hbound⟩

open Classical in
/-- There are `q^(n - |J|)` possible observations erasing exactly `J`. -/
theorem card_filter_erasedCoordinates_eq [Fintype A] (J : Finset ι) :
    (univ.filter fun y : ι → Option A => erasedCoordinates y = J).card =
      Fintype.card A ^ (Fintype.card ι - J.card) := by
  classical
  let S : Finset ι := univ \ J
  let f (a : S → A) (i : ι) := if hi : i ∈ S then some (a ⟨i, hi⟩) else none
  have hf (a : S → A) : erasedCoordinates (f a) = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [f, S, hi]
  have hcard : (univ : Finset (S → A)).card =
      (univ.filter fun y : ι → Option A => erasedCoordinates y = J).card := by
    refine card_bij (fun a _ => f a) (fun a _ => mem_filter.mpr ⟨mem_univ _, hf a⟩) ?_ ?_
    · intro a _ b _ hab
      funext i
      exact Option.some.inj (by simpa only [f, dite_eq_left i.property] using congrFun hab i.val)
    · intro y hy
      obtain ⟨_, hy⟩ := mem_filter.mp hy
      have hsome (i : S) : (y i.val).isSome := by
        rw [Option.isSome_iff_ne_none]
        intro hn
        exact (mem_sdiff.mp i.property).2 (hy ▸ (mem_erasedCoordinates y i.val).2 hn)
      refine ⟨fun i => (y i.val).get (hsome i), mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp only [f, dite_eq_left hi, Option.some_get]
      · dsimp only [f]
        rw [dite_eq_right hi]
        refine ((mem_erasedCoordinates y i).1 (hy ▸ ?_)).symm
        exact Classical.byContradiction (fun h => hi (mem_sdiff.mpr ⟨mem_univ _, h⟩))
  rw [← hcard, card_univ, Fintype.card_fun, Fintype.card_coe, card_univ_sdiff J]

open Classical in
/-- Summing the numbers of compatible words minus one over observations with the
same erasure mask gives the code size minus the number of observations.
The subtraction is in `ℤ` so that observations with no compatible codeword
contribute `-1`, as in [Roth2006], Problem 4.32(1), p. 134. -/
theorem sum_sub_one_card_erasureAgrees_eq [Fintype A]
    (C : Finset (ι → A)) (J : Finset ι) :
    (∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) =
      (C.card : ℤ) - (Fintype.card A : ℤ) ^ (Fintype.card ι - J.card) := by
  classical
  let Y := univ.filter fun y : ι → Option A => erasedCoordinates y = J
  change (∑ y ∈ Y, (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) = _
  rw [sum_sub_distrib, sum_const, nsmul_one, card_filter_erasedCoordinates_eq J, Nat.cast_pow]
  congr 1
  simp_rw [← sum_boole]
  rw [sum_comm]
  have h (x : ι → A) : (∑ y ∈ Y, if erasureAgrees x y then (1 : ℤ) else 0) = 1 := by
    have hm : erasureObservation J x ∈ Y :=
      mem_filter.mpr ⟨mem_univ _, erasedCoordinates_erasureObservation J x⟩
    rw [sum_eq_single_of_mem _ hm]
    · simp only [((erasedCoordinates_eq_and_erasureAgrees_iff J x _).mpr rfl).2, ite_true]
    · intro y hy hne
      refine ite_eq_right fun ha => hne ?_
      exact (erasedCoordinates_eq_and_erasureAgrees_iff J x y).mp ⟨(mem_filter.mp hy).2, ha⟩
  simp only [h, sum_const, nsmul_one]

open Classical in
/-- For each observed word a decoder can correctly choose at most one compatible
codeword. Summing over an erasure mask proves the lower bound of [Roth2006],
Problem 4.32(1), p. 134. -/
theorem sum_sub_one_card_erasureAgrees_le_sum_card_decode_ne [Fintype A]
    (C : Finset (ι → A)) (J : Finset ι) (D : (ι → Option A) → Option (ι → A)) :
    (∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      (((C.filter fun x => erasureAgrees x y).card : ℤ) - 1)) ≤
    ∑ y ∈ univ.filter (fun y : ι → Option A => erasedCoordinates y = J),
      ((C.filter fun x => erasureAgrees x y ∧ D y ≠ some x).card : ℤ) := by
  classical
  refine sum_le_sum fun y _ => ?_
  let Cy := C.filter fun x => erasureAgrees x y
  have hcard : (Cy.filter fun x => D y = some x).card ≤ 1 := by
    refine card_le_one.mpr fun x hx z hz => ?_
    exact Option.some.inj (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hz).2)
  have h := card_filter_add_card_filter_not (s := Cy) (fun x => D y = some x)
  rw [← filter_filter]
  change (Cy.card : ℤ) - 1 ≤ ((Cy.filter fun x => D y ≠ some x).card : ℤ)
  change _ + (Cy.filter fun x => D y ≠ some x).card = Cy.card at h
  omega


private theorem pow_card_sub_le_rpow [Fintype A] [Nonempty A] {t : ℕ} {θ : ℝ}
    (ht : θ * Fintype.card ι ≤ (t : ℝ)) (htn : t ≤ Fintype.card ι) :
    (Fintype.card A : ℝ) ^ (Fintype.card ι - t) ≤
      (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) := by
  rw [← Real.rpow_natCast, Nat.cast_sub htn]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := A)) ?_
  linarith [mul_comm θ (Fintype.card ι : ℝ)]

open Classical in
/-- For a mask erasing at least a fraction `θ` of the positions, the sum of
conditional decoding failure probabilities satisfies [Roth2006],
Problem 4.32(2), p. 135. -/
theorem sub_rpow_le_sum_erasureChannel_conditional_exact_mask_decode_ne
    [Fintype A] [Nonempty A] (η : I) (C : Finset (ι → A)) (J : Finset ι) (θ : ℝ)
    (D : (ι → Option A) → Option (ι → A)) (hθ : θ * Fintype.card ι ≤ (J.card : ℝ))
    (hJ : 0 < (1 - η.val) ^ J.card * η.val ^ (Fintype.card ι - J.card)) :
    (C.card : ℝ) - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) ≤
      ∑ x ∈ C,
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | (∀ i, y i = none ↔ i ∈ J) ∧ D y ≠ some x}).toReal /
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | ∀ i, y i = none ↔ i ∈ J}).toReal :=
  (sub_le_sub_left (pow_card_sub_le_rpow (A := A) (ι := ι) hθ (card_le_univ J)) _).trans
    (sub_pow_le_sum_erasureChannel_conditional_exact_mask_decode_ne η C J D hJ)

open Classical in
/-- The joint decoding failure and erasure-tail lower bound for a real
threshold. It also applies when the conditioning event has zero mass. -/
theorem exists_mul_erasureTail_real_le_channel_joint_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (θ : ℝ)
    (D : (ι → Option A) → Option (ι → A)) :
    ∃ x ∈ C,
      (1 - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) / C.card) *
        ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
          {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ) ∧ D y ≠ some x}).toReal := by
  classical
  by_cases hθ : θ * Fintype.card ι ≤ Fintype.card ι
  swap
  · obtain ⟨x, hx⟩ := hC
    have hempty : {y : ι → Option A | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy =>
        hθ (hy.trans (Nat.cast_le.mpr (card_le_univ _)))
    refine ⟨x, hx, ?_⟩
    have hz : (PMF.pi (erasureChannel η ∘ x)).toOuterMeasure ∅ = 0 :=
      (PMF.pi (erasureChannel η ∘ x)).toOuterMeasure.empty
    rw [hempty, hz, ENNReal.toReal_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  let t := ⌈θ * (Fintype.card ι : ℝ)⌉₊
  have ht : θ * Fintype.card ι ≤ (t : ℝ) := Nat.le_ceil _
  have htn : t ≤ Fintype.card ι := Nat.ceil_le.mpr hθ
  obtain ⟨x, hx, hbound⟩ := exists_mul_erasureTail_le_channel_joint_decode_ne η C hC t D
  refine ⟨x, hx, ?_⟩
  simp only [t, Nat.ceil_le] at hbound
  refine le_trans ?_ hbound
  have hp := pow_card_sub_le_rpow (A := A) (ι := ι) ht htn
  gcongr

open Classical in
/-- For a positive-probability erasure tail containing observations with at least
a fraction `θ` of their coordinates erased, some codeword has conditional
failure probability at least the bound of [Roth2006], Problem 4.32(3), p. 135. -/
theorem exists_le_erasureChannel_conditional_tail_real_decode_ne [Fintype A]
    [Nonempty A] (η : I) (C : Finset (ι → A)) (hC : C.Nonempty) (θ : ℝ)
    (D : (ι → Option A) → Option (ι → A))
    (x₀ : ι → A) (hT : 0 < ((PMF.pi (erasureChannel η ∘ x₀)).toOuterMeasure
      {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal) :
    ∃ x ∈ C,
      1 - (Fintype.card A : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - θ)) / C.card ≤
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ) ∧ D y ≠ some x}).toReal /
      ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal := by
  classical
  obtain ⟨x, hx, hbound⟩ := exists_mul_erasureTail_real_le_channel_joint_decode_ne η C hC θ D
  have hm : 0 < ((PMF.pi (erasureChannel η ∘ x)).toOuterMeasure
      {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal := by
    let P (k : ℕ) := θ * (Fintype.card ι : ℝ) ≤ (k : ℝ)
    rwa [erasureChannel_toOuterMeasure_erasureCount η x P,
      ← erasureChannel_toOuterMeasure_erasureCount η x₀ P]
  exact ⟨x, hx, (le_div_iff₀ hm).2 hbound⟩

open Classical in
-- Empty compatibility fibers make a negative contribution to the signed sum.
example :
    (∑ y ∈ univ.filter (fun y : Fin 1 → Option Bool => erasedCoordinates y = ∅),
      ((((∅ : Finset (Fin 1 → Bool)).filter fun x => erasureAgrees x y).card : ℤ) - 1)) = -2 := by
  convert sum_sub_one_card_erasureAgrees_eq (∅ : Finset (Fin 1 → Bool)) (∅ : Finset (Fin 1)) using 1
  · congr 1
    ext y
    simp
  · norm_num

open Classical in
-- A fully erased one-bit word has a positive-probability conditioning event.
example (x : Fin 1 → Bool) :
    0 < ((PMF.pi (erasureChannel (0 : I) ∘ x)).toOuterMeasure
      {y | (1 : ℝ) * Fintype.card (Fin 1) ≤
        ((erasedCoordinates y).card : ℝ)}).toReal := by
  rw [erasureChannel_toOuterMeasure_erasureCount (0 : I) x
    (fun k : ℕ => (1 : ℝ) * Fintype.card (Fin 1) ≤ (k : ℝ))]
  norm_num [Finset.sum_filter, Finset.sum_range_succ]

end Cslib.Code
