/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.Data.Code.Linear

/-!
# Binary long code parameters

Evaluating at all Boolean functions realizes every binary code without repeated
coordinates as a puncturing [GuruswamiRudraSudan2025, Exercise 2.35].
-/

public section

namespace Cslib.BitString

variable {ι κ : Type*}

/-- A code on the same labels is obtained by retaining one evaluation per distinct column. -/
theorem exists_puncture_longCode (encode : ι → κ → Bool)
    (h : ∀ i j, (∀ x, encode x i = encode x j) → i = j) :
    ∃ e : κ ↪ (ι → Bool), Code.puncture (Set.range (longCode (ι := ι))) e = Set.range encode := by
  refine ⟨⟨fun i x => encode x i, fun i j hij => h i j (congrFun hij)⟩, ?_⟩
  ext w
  rw [Code.mem_puncture]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩

/-- The maximal length with no repeated columns is the number of Boolean functions on labels. -/
theorem card_le_two_pow_of_distinct_columns [Fintype ι] [Fintype κ]
    (encode : ι → κ → Bool) (h : ∀ i j, (∀ x, encode x i = encode x j) → i = j) :
    Fintype.card κ ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨e, _⟩ := exists_puncture_longCode encode h
  simpa [Fintype.card_fun] using Fintype.card_le_of_embedding e

theorem longCode_injective : Function.Injective (longCode (ι := ι)) := by
  classical
  intro a b h
  simpa using congrFun h (fun i => decide (a = i))

variable [Fintype ι] [DecidableEq ι]

/-- Any two distinct dictators disagree on exactly half the truth table. -/
theorem two_mul_hammingDist_longCode {a b : ι} (h : a ≠ b) :
    2 * hammingDist (longCode a) (longCode b) = 2 ^ Fintype.card ι := by
  rw [longCode_eq_hadamardCode, longCode_eq_hadamardCode]
  apply two_mul_hammingDist_hadamardCode
  intro he
  exact h (longCode_injective (by rw [longCode_eq_hadamardCode, longCode_eq_hadamardCode, he]))

theorem minDist_range_longCode [Nontrivial ι] :
    Code.minDist (Set.range (longCode (ι := ι))) = (2 ^ (Fintype.card ι - 1) : ℕ) := by
  have hd {a b : ι} (h : a ≠ b) :
      hammingDist (longCode a) (longCode b) = 2 ^ (Fintype.card ι - 1) := by
    have he := two_mul_hammingDist_longCode h
    rw [← Nat.sub_add_cancel (Fintype.card_pos (α := ι)), pow_succ, mul_comm _ 2] at he
    exact Nat.eq_of_mul_eq_mul_left two_pos he
  obtain ⟨a, b, h⟩ := exists_pair_ne ι
  refine le_antisymm ?_ (Code.le_minDist_iff.mpr ?_)
  · rw [← hd h]
    exact Code.minDist_le_hammingDist ⟨a, rfl⟩ ⟨b, rfl⟩ (longCode_injective.ne h)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hd fun he => hxy (congrArg longCode he)]

end Cslib.BitString
