/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ErasureDistance

/-!
# Binary decoding with errors and erasures

The two completions that fill every erasure with zero or fill every erasure with one
have a total distance of `2e + s` from the transmitted word. A decoder for errors alone
can be invoked on these completions. Testing its first answer against the unerased
observations determines whether to use the second
[GuruswamiRudraSudan2025, Exercise 1.8, p. 25].

## Main definitions

* `Cslib.Code.erasedCoordinates`: positions tagged with `none`.
* `Cslib.Code.decodeBinaryErasures`: reduction to at most two invocations of an error decoder.

## Main results

* `Cslib.Code.hammingDist_fill_binary_add`: complementary completions split the distance budget.
* `Cslib.Code.decodeBinaryErasures_eq`: correctness of the reduction from Exercise 1.8(2).
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positions explicitly erased in a received word. -/
def erasedCoordinates {α : Type*} (y : ι → Option α) : Finset ι :=
  univ.filter fun i => (y i).isNone

omit [DecidableEq ι] in
/-- An erased coordinate carries the value `none`. -/
@[simp] theorem mem_erasedCoordinates {α : Type*} (y : ι → Option α) (i : ι) :
    i ∈ erasedCoordinates y ↔ y i = none := by
  cases hy : y i <;> simp [erasedCoordinates, hy]

/-- Across the all-zero and all-one fillings, an erased coordinate contributes once,
an unerased wrong bit twice and an unerased correct bit zero times. -/
theorem hammingDist_fill_binary_add (y : ι → Option Bool) (x : ι → Bool) :
    hammingDist x (fun i => (y i).getD false) + hammingDist x (fun i => (y i).getD true) =
      2 * #(disagreementsOutside (erasedCoordinates y) (fun i => (y i).getD false) x) +
        #(erasedCoordinates y) := by
  unfold hammingDist disagreementsOutside
  simp only [two_mul, card_filter, ← sum_add_distrib]
  rw [erasedCoordinates, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases hy : y i <;> cases hx : x i <;> simp [*]

/-- Count unerased disagreements by testing each optional received bit once. -/
def receivedErrorCount {α : Type*} [DecidableEq α] (y : ι → Option α) (x : ι → α) : ℕ :=
  #{i | (y i).isSome ∧ y i ≠ some (x i)}

omit [DecidableEq ι] in
/-- The count is a sum of one indicator per received coordinate. -/
theorem receivedErrorCount_eq_sum {α : Type*} [DecidableEq α] (y : ι → Option α) (x : ι → α) :
    receivedErrorCount y x = ∑ i, if (y i).isSome ∧ y i ≠ some (x i) then 1 else 0 :=
  card_filter _ _

/-- The direct discrepancy count agrees with the erased-coordinate model, independently of
how the erased positions are filled. -/
theorem receivedErrorCount_eq {α : Type*} [DecidableEq α] (y : ι → Option α)
    (x w : ι → α) (hw : ∀ i, (y i).isSome → y i = some (w i)) :
    receivedErrorCount y x = #(disagreementsOutside (erasedCoordinates y) w x) := by
  unfold receivedErrorCount disagreementsOutside
  congr 1
  ext i
  cases hy : y i with
  | none => simp [hy]
  | some a =>
    have hi : (y i).isSome := by simp [hy]
    have he := hw i hi
    rw [hy] at he
    have ha := Option.some.inj he
    simp [hy, ha]

/-- Run the error decoder on the zero filling and keep its answer if at most `e` unerased
bits disagree. Otherwise run the decoder on the one filling. -/
def decodeBinaryErasures {C : Set (ι → Bool)} (D : (ι → Bool) → C)
    (e : ℕ) (y : ι → Option Bool) : C :=
  let z i := (y i).getD false
  let a := D z
  if receivedErrorCount y a.val ≤ e then a
  else D (fun i => (y i).getD true)

omit [DecidableEq ι] in
/-- The first decoder output is retained exactly under the unerased-disagreement test. -/
theorem decodeBinaryErasures_eq_ite {C : Set (ι → Bool)} (D : (ι → Bool) → C)
    (e : ℕ) (y : ι → Option Bool) :
    decodeBinaryErasures D e y =
      if receivedErrorCount y (D (fun i => (y i).getD false)).val ≤ e
      then D (fun i => (y i).getD false)
      else D (fun i => (y i).getD true) := by simp only [decodeBinaryErasures]

/-- The two-fill decoder recovers the transmitted codeword if there are at most `e`
unerased errors, `2e + s < d`, and the supplied error decoder works when twice the
error count is less than `d` [GuruswamiRudraSudan2025, Exercise 1.8(2)]. -/
theorem decodeBinaryErasures_eq {C : Set (ι → Bool)} {d e : ℕ}
    {D : (ι → Bool) → C}
    (hD : ∀ (x : C) w, 2 * hammingDist x.val w < d → D w = x)
    (hC : (d : ℕ∞) ≤ minDist C) {y : ι → Option Bool} {x : C}
    (hbudget : 2 * e + #(erasedCoordinates y) < d)
    (hx : #(disagreementsOutside (erasedCoordinates y) (fun i => (y i).getD false) x.val) ≤ e) :
    decodeBinaryErasures D e y = x := by
  unfold decodeBinaryErasures
  dsimp only
  rw [receivedErrorCount_eq y _ (fun i => (y i).getD false) (fun i hi => by
    cases hy : y i <;> simp_all)]
  split
  next ha =>
    apply Subtype.ext
    refine eq_of_errors_and_erasures_lt_minDist (a := e) (b := e) ?_ (D _).property
      x.property ha hx
    have h : #(erasedCoordinates y) + (e + e) < d := by omega
    exact (Nat.cast_lt.mpr h).trans_le hC
  next ha =>
    have hzero : ¬ 2 * hammingDist x.val (fun i => (y i).getD false) < d := by
      intro h
      rw [hD x _ h] at ha
      exact ha hx
    apply hD
    have := hammingDist_fill_binary_add y x.val
    omega

end Cslib.Code
