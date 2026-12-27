/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity.Complete
public import CslibFrontier.Foundations.Data.Code.ErrorCorrection
public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parity and repetition codes

Binary parity detection and blockwise majority decoding [GuruswamiRudraSudan2025,
equations (1.2)–(1.3), Algorithm 1.3.1, and Propositions 1.3.9–1.3.10, pp. 6, 10–12].
The repetition encoder uses one row of copies for each message coordinate.

## Main definitions

* `Cslib.Code.parityDetector`: accepts exactly the words of even parity.
* `Cslib.Code.repetitionEncode`: the linear row-by-row repetition encoder.
* `Cslib.Code.repetitionDecodeThree`: majority decoding for rows of length three.

## Main results

* `Cslib.Code.parityDetector_eq_true_iff`: correctness of the detector, including odd errors.
* `Cslib.Code.minDist_range_parityComplete`: the binary parity code has distance two.
* `Cslib.Code.repetitionDecodeThree_eq`: the repetition decoder corrects one error.
-/

public section

namespace Cslib.Code

open BitString Finset

/-- Algorithm 1.3.1 of [GuruswamiRudraSudan2025]: exclusive-or the received bits and
accept the word if the result is zero. -/
def parityDetector {n : ℕ} (y : BitString n) : Bool :=
  !parity n y

/-- The detector accepts exactly the even parity completions of words one bit shorter. -/
theorem parityDetector_eq_true_iff_mem_range {n : ℕ} {y : BitString (n + 1)} :
    parityDetector y = true ↔ y ∈ Set.range (parityComplete false) := by
  rw [parityDetector, Bool.not_eq_true']
  refine ⟨fun hy => ?_, ?_⟩
  · let b := (parityCompleteEquiv false n).symm ⟨y, by simp [hy]⟩
    exact ⟨b, congrArg Subtype.val ((parityCompleteEquiv false n).apply_symm_apply _)⟩
  · rintro ⟨x, rfl⟩
    exact parity_parityComplete false x

/-- An even-parity transmission is accepted exactly when the error count is even
[GuruswamiRudraSudan2025, Proposition 1.3.10]. -/
theorem parityDetector_eq_true_iff {n : ℕ} {x y : BitString n} (hx : parity n x = false) :
    parityDetector y = true ↔ Even (hammingDist x y) := by
  have h := xor_parity_eq_decide_odd_hammingDist x y
  rw [hx, Bool.false_xor] at h
  rw [parityDetector, h, Bool.not_eq_true', decide_eq_false_iff_not, Nat.even_iff]
  omega

/-- The parity encoder preserves binary vector addition and scalar multiplication
[GuruswamiRudraSudan2025, Exercise 1.13]. -/
def parityEncode (n : ℕ) : BitString n →ₗ[Bool] BitString (n + 1) where
  toFun := parityComplete false
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [parityComplete, Bool.false_xor, Pi.add_apply, Fin.snoc_last, parity, parityOn_add,
        Bool.add_eq_xor]
    · simp only [parityComplete, Pi.add_apply, Fin.snoc_castSucc]
  map_smul' b x := by
    cases b
    · change parityComplete false (0 : BitString n) = 0
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [parityComplete, Fin.snoc_last, Bool.false_xor, parity, parityOn_eq_sum,
          Pi.zero_apply, sum_const_zero]
      · simp only [parityComplete, Fin.snoc_castSucc, Pi.zero_apply]
    · change parityComplete false x = parityComplete false x
      rfl

/-- The linear parity encoder appends the even-parity completion bit. -/
theorem parityEncode_apply {n : ℕ} (x : BitString n) :
    parityEncode n x = parityComplete false x := by
  simp only [parityEncode, LinearMap.coe_mk, AddHom.coe_mk]

/-- For a positive message length the parity code has distance exactly two. -/
theorem minDist_range_parityComplete {n : ℕ} (hn : 0 < n) :
    minDist (Set.range (@parityComplete false n)) = 2 := by
  refine le_antisymm ?_ (le_minDist_iff.mpr ?_)
  · let i : Fin n := ⟨0, hn⟩
    let x : BitString n := 0
    let y : BitString n := Function.update x i true
    have hxy : hammingDist x y = 1 :=
      hammingDist_eq_one_iff.mpr ⟨i, by simp [x, y, show (0 : Bool) = false from rfl],
        fun j hj => by simp [y, hj]⟩
    have h := hammingDist_parityComplete false x y
    rw [hxy] at h
    exact (minDist_le_hammingDist (Set.mem_range_self x) (Set.mem_range_self y)
      (hammingDist_pos.mp (by omega))).trans_eq (by exact_mod_cast h)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hxy := hammingDist_pos.mpr (fun h : x = y => hne (congrArg _ h))
    rw [hammingDist_parityComplete]
    exact_mod_cast (by omega : 2 ≤ hammingDist x y + hammingDist x y % 2)

/-- Appending the parity bit preserves all `2^n` messages. -/
theorem card_range_parityEncode (n : ℕ) :
    Nat.card (Set.range (parityEncode n)) = 2 ^ n := by
  change Nat.card (Set.range (fun x => parityEncode n x)) = _
  simp_rw [parityEncode_apply]
  rw [Nat.card_range_of_injective (parityComplete_injective false n), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- A single binary parity bit gives rate `n / (n + 1)` [GuruswamiRudraSudan2025, §1.2]. -/
theorem rate_range_parityEncode (n : ℕ) :
    rate (Set.range (parityEncode n)) = (n : ℝ) / (n + 1) := by
  rw [rate, card_range_parityEncode, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_two_pow, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- The parity code detects one error but cannot correct one error
[GuruswamiRudraSudan2025, Exercise 1.1]. -/
theorem parityCode_detectsErrors_one {n : ℕ} (hn : 0 < n) :
    DetectsErrors (Set.range (@parityComplete false n)) 1 ∧
      ¬CorrectsErrors (Set.range (@parityComplete false n)) 1 := by
  rw [detectsErrors_iff, correctsErrors_iff ⟨_, Set.mem_range_self 0⟩,
    minDist_range_parityComplete hn]
  decide

/-- A binary repetition encoder repeats each message bit on a row of `r` coordinates.
It is linear, as requested in [GuruswamiRudraSudan2025, Exercise 1.13]. -/
def repetitionEncode (ι : Type*) (r : ℕ) : (ι → Bool) →ₗ[Bool] (ι × Fin r → Bool) where
  toFun x i := x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every copy in a row is the original message bit. -/
theorem repetitionEncode_apply {ι : Type*} {r : ℕ} (x : ι → Bool) (i : ι × Fin r) :
    repetitionEncode ι r x i = x i.1 := by
  simp only [repetitionEncode, LinearMap.coe_mk, AddHom.coe_mk]

/-- Reading the first copy of every bit recovers the message when there is a copy. -/
theorem repetitionEncode_injective {ι : Type*} {r : ℕ} (hr : 0 < r) :
    Function.Injective (repetitionEncode ι r) :=
  fun _ _ h => funext fun i => congrFun h (i, ⟨0, hr⟩)

/-- Repetition with a positive repeat count preserves all messages. -/
theorem card_range_repetitionEncode (ι : Type*) [Fintype ι] {r : ℕ} (hr : 0 < r) :
    Nat.card (Set.range (repetitionEncode ι r)) = 2 ^ Fintype.card ι := by
  classical
  rw [Nat.card_range_of_injective (repetitionEncode_injective hr), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]

/-- Repeating each symbol `r` times gives rate `1 / r` [GuruswamiRudraSudan2025, §1.2]. -/
theorem rate_range_repetitionEncode (ι : Type*) [Fintype ι] [Nonempty ι]
    {r : ℕ} (hr : 0 < r) : rate (Set.range (repetitionEncode ι r)) = 1 / (r : ℝ) := by
  have hι : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [rate, card_range_repetitionEncode ι hr, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_two_pow, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

/-- Majority decoding of the length-three rows. -/
def repetitionDecodeThree {ι : Type*} (y : ι × Fin 3 → Bool) (i : ι) : Bool :=
  majority 3 (fun j => y (i, j))

open scoped BigOperators in
/-- Distances are multiplied by the repetition factor. -/
theorem hammingDist_repetitionEncode {ι : Type*} [Fintype ι] (r : ℕ) (x y : ι → Bool) :
    hammingDist (repetitionEncode ι r x) (repetitionEncode ι r y) = r * hammingDist x y := by
  rw [ForMathlib.hammingDist_prod_type]
  simp only [repetitionEncode, LinearMap.coe_mk, AddHom.coe_mk, hammingDist, card_filter,
    Nat.mul_one, Nat.mul_zero, Finset.mul_sum, mul_ite]
  exact sum_congr rfl fun i _ => by
    by_cases hi : x i = y i <;> simp [hi]

/-- For positive message length and positive repeat count, the repetition code has
minimum distance equal to the repeat count. -/
theorem minDist_range_repetitionEncode {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℕ} (hr : 0 < r) :
    minDist (Set.range (repetitionEncode ι r)) = (r : ℕ∞) := by
  classical
  refine le_antisymm ?_ (le_minDist_iff.mpr ?_)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    let x : ι → Bool := fun _ => false
    let y := Function.update x i true
    have hxy : hammingDist x y = 1 :=
      hammingDist_update_of_ne (by decide : x i ≠ true)
    have hne := (repetitionEncode_injective (ι := ι) hr).ne
      (hammingDist_pos.mp (hxy.symm ▸ Nat.zero_lt_one))
    refine (minDist_le_hammingDist (Set.mem_range_self x) (Set.mem_range_self y) hne).trans_eq ?_
    simp only [hammingDist_repetitionEncode, hxy, mul_one]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    have hd := hammingDist_pos.mpr (fun h : x = y => hne (congrArg _ h))
    rw [hammingDist_repetitionEncode, Nat.cast_le]
    exact Nat.le_mul_of_pos_right _ hd

/-- Row-wise majority corrects a corruption with at most one substitution in each
three-bit row [GuruswamiRudraSudan2025, §1.3.1]. -/
theorem repetitionDecodeThree_eq_of_block {ι : Type*} {x : ι → Bool} {y : ι × Fin 3 → Bool}
    (h : ∀ i, hammingDist (fun _ : Fin 3 => x i) (fun j => y (i, j)) ≤ 1) :
    repetitionDecodeThree y = x := by
  have majority_eq : ∀ (b : Bool) (w : Fin 3 → Bool),
      hammingDist (fun _ => b) w ≤ 1 → majority 3 w = b := by decide
  exact funext fun i => majority_eq _ _ (h i)

/-- With at most one error in the whole received word, each row has at most one error and
its majority recovers the transmitted bit [GuruswamiRudraSudan2025, Proposition 1.3.9]. -/
theorem repetitionDecodeThree_eq {ι : Type*} [Fintype ι] {x : ι → Bool} {y : ι × Fin 3 → Bool}
    (h : hammingDist (repetitionEncode ι 3 x) y ≤ 1) : repetitionDecodeThree y = x := by
  classical
  apply repetitionDecodeThree_eq_of_block
  intro i
  rw [ForMathlib.hammingDist_prod_type] at h
  exact (single_le_sum (f := fun k => hammingDist (fun j => repetitionEncode ι 3 x (k, j))
    (fun j => y (k, j))) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

/-- The length-three repetition code admits a decoder for every one-error channel. -/
theorem correctsErrors_repetitionEncode_three (ι : Type*) [Fintype ι] :
    CorrectsErrors (Set.range (repetitionEncode ι 3)) 1 := by
  refine correctsErrors_iff_exists_decoder.mpr
    ⟨fun y => ⟨repetitionEncode ι 3 (repetitionDecodeThree y), Set.mem_range_self _⟩, ?_⟩
  rintro ⟨_, x, rfl⟩ y h
  exact Subtype.ext (congrArg (repetitionEncode ι 3) (repetitionDecodeThree_eq h))

end Cslib.Code
