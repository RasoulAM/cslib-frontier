/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Classes.Toda.FormulaAmplification
import CslibFrontier.Computability.Complexity.Classes.Toda.RandomParitySAT

/-! Concrete Parity-P, Valiant–Vazirani, counting, formula-amplification, and random-parity-SAT
tests for Toda's theorem. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Toda

open Cslib Cslib.Complexity Cslib.Complexity.Toda Cslib.Logic.PL Finset Turing.MultiTapeTM
open Cslib.BitString.LinearHash

/-! ### Parity-P and class operators -/

example : {w : List Bool | w.headD false = true} ∈ ParityP encBits := by
  refine mem_ParityP.2 ⟨0, fun x => x.1.headD false, by fun_prop, fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_zero]
  cases w with
  | nil => simp [acceptCount]
  | cons b w => cases b <;> simp [acceptCount]

example : {w : List Bool | w.headD false = true} ∈
    ParityOp encBits (P (encProd encBits encBits)) := by
  refine mem_ParityOp.2 ⟨1, {x | (x.1.headD false && x.2.headD false) = true},
    ⟨fun x => x.1.headD false && x.2.headD false, by fun_prop, fun _ => Iff.rfl⟩, fun w => ?_⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_one]
  cases w with
  | nil => simp [acceptCount]
  | cons b w =>
    cases b
    · simp [acceptCount]
    · simp only [List.headD_cons, acceptCount, List.ofFn_succ, List.ofFn_zero, Bool.true_and,
        Bool.decide_eq_true, true_iff]
      decide

example : acceptCount (succVerifier fun x : Unit × List Bool => x.2.headD false) () 3 = 3 := by
  rw [acceptCount_succVerifier]
  decide

/-! ### Valiant–Vazirani, counting, and oracle boundaries -/

example : hashZero 1 2 [true, false, true] [true, false] = true ∧
    hashZero 1 2 [true, false, true] [false, true] = false ∧
    hashZero 0 2 [] [true, true] = true ∧
    Odd (1 + ∏ j : Fin 3, (1 + ![2, 3, 4] j)) ∧
    ∑ i ∈ range 5, (-2 : ℤ) ^ i * ((5 : ℕ).choose (i + 1) : ℤ) = 1 ∧
    BitString.wordLt [false, true] [true, false] = true ∧
    BitString.wordLt [true, false] [true, false] = false ∧
    (parityCoeff 3 0, parityCoeff 3 1, parityCoeff 3 2) = (1, 6, 4) := by decide

/-- A short block uses its actual witness width to locate the affine offset. -/
example : trialVerifier (fun (_ : Unit × List Bool) => true) () [] [] 2 1
    [true, true, false] [true] = true := by decide

example : ((univ.filter fun w : Fin (0 + 1 + ((0 + 1) + (0 + (0 + 1) * 1)) + 1 + 1) → Bool =>
    sharpTest (fun _ z => z.headD false) 0 1 (List.ofFn w) = true).card).testBit (0 + 1) =
      true :=
  (testBit_card_filter_sharpTest (fun _ z => z.headD false) 0 1).trans (by decide)

/-- The empty word is not a pair code, so it may receive either oracle answer. -/
example {β : Type} (enc : β ↪ List Bool) (f : β → ℕ) :
    AnswersBits enc f (bitGraph enc f ∪ {[]}) := by
  intro b i
  have hne : encProd enc encNat (b, i) ≠ [] := by
    intro h
    have := length_encProd (enc₁ := enc) (enc₂ := encNat) (b, i)
    rw [h] at this
    simp only [List.length_nil] at this
    lia
  simpa only [Set.mem_union, Set.mem_singleton_iff, hne, or_false] using
    answersBits_bitGraph enc f b i

example : AnswersBits encBits (fun _ => 0) ∅ := fun _ _ => by simp

/-! ### Formula amplification and random parity SAT -/

example : (QBF.or (.var 0) (.var 1) : QBF ℕ).modelCount = 3 ∧
    (QBF.not (.and (.var 0) (.var 0)) : QBF ℕ).modelCount = 1 ∧
    (QBF.and (.var 0) (.not (.var 0)) : QBF ℕ).modelCount = 0 := by decide

example : ∃ T : QBF ℕ × ℕ → CNF ℕ,
    (SharpSAT (T (.or (.var 0) (.var 1), 2)) : ZMod 8) = -1 ∧
      (SharpSAT (T (.and (.var 0) (.not (.var 0)), 2)) : ZMod 8) = 0 := by
  obtain ⟨T, -, hT⟩ := Toda.exists_formulaAmplification
  exact ⟨T, (hT _ (by simp) 2).1 (by decide), (hT _ (by simp) 2).2 (by decide)⟩

open Classical in
example : ∃ (ρ : Polynomial ℕ) (A : PrenexQBF × List Bool → CNF ℕ),
    BoundedErrorAt encPrenexQBF ρ (fun x => decide (A x ∈ ParitySAT)) ⟨[[0]], .var 0⟩ true ∧
      BoundedErrorAt encPrenexQBF ρ (fun x => decide (A x ∈ ParitySAT))
        ⟨[[0]], .and (.var 0) (.not (.var 0))⟩ false := by
  obtain ⟨ρ, A, -, h⟩ := Toda.exists_boundedError_ParitySAT_alternation 1 true
  refine ⟨ρ, A, ?_, ?_⟩
  · have he : (PrenexQBF.formula true ⟨[[0]], .var 0⟩).eval (fun _ => false) = true := by decide
    simpa [he] using h ⟨[[0]], .var 0⟩ (by decide)
  · have he : (PrenexQBF.formula true ⟨[[0]], .and (.var 0) (.not (.var 0))⟩).eval
        (fun _ => false) = false := by decide
    simpa [he] using h ⟨[[0]], .and (.var 0) (.not (.var 0))⟩ (by decide)

end CslibFrontierTests.Toda
