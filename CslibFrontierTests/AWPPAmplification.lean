/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.AWPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.APP
import CslibFrontier.Computability.Complexity.Classes.AWPP.Lowness
import CslibFrontier.Computability.Complexity.Classes.AWPP.OracleWeights
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! # Concrete AWPP amplification and PP-lowness boundary clients -/

open Cslib.Complexity Turing.MultiTapeTM

@[expose] public section

namespace Cslib.Complexity.Tests.UniformAWPP

def language : Set (List Bool) := {w | w.headD false = true}

private def numerator (w : List Bool) : ℤ := if w.headD false then 3 else 1

private theorem numerator_gap : numerator ∈ GapP encBits := by
  have h : ComputableInPolyTime
      (fun w : List Bool => if w.headD false then (3 : ℕ) else 1) encBits encNat :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encNat)
      (fun b : Bool => if b then 3 else 1)).comp
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)
  convert SharpP.natCast_mem_GapP (mem_SharpP_of_polyTime h) using 1
  ext w
  simp only [numerator]
  split_ifs <;> rfl

private theorem witness (w : List Bool) :
    (0 ≤ numerator w ∧ numerator w ≤ (2 : ℤ) ^ (2 : Polynomial ℕ).eval w.length) ∧
    (w ∈ language → 2 * (2 : ℤ) ^ (2 : Polynomial ℕ).eval w.length ≤ 3 * numerator w) ∧
    (w ∉ language → 3 * numerator w ≤ (2 : ℤ) ^ (2 : Polynomial ℕ).eval w.length) := by
  cases w with
  | nil => norm_num [numerator, language]
  | cons b w => cases b <;> norm_num [numerator, language]

private theorem language_mem : language ∈ AWPP encBits :=
  ⟨numerator, numerator_gap, 2, witness⟩

example : [true] ∈ language ∧ [false] ∉ language := by simp [language]

/-- The original witness has genuine error one quarter on both sides. -/
example : numerator [true] = 3 ∧ numerator [false] = 1 := by decide

/-- One GapP witness simultaneously achieves a varying exponential error bound, giving error at
most `1 / 4` on the length-1 inputs `[true]` and `[false]`. -/
example : ∃ G ∈ GapP encBits, ∃ P : Polynomial ℕ,
    (∀ w : List Bool,
      let D := (2 : ℤ) ^ P.eval w.length
      (0 ≤ G w ∧ G w ≤ D) ∧
        (w ∈ language → (2 : ℤ) ^ (w.length + 1) * (D - G w) ≤ D) ∧
        (w ∉ language → (2 : ℤ) ^ (w.length + 1) * G w ≤ D)) ∧
    4 * ((2 : ℤ) ^ P.eval 1 - G [true]) ≤ (2 : ℤ) ^ P.eval 1 ∧
    4 * G [false] ≤ (2 : ℤ) ^ P.eval 1 := by
  obtain ⟨G, hG, P, h⟩ := exists_AWPP_gap_errorExponent language_mem (fun w => w.length + 1)
    (PolyBounded.self.add (.const 1))
  refine ⟨G, hG, P, h, ?_, ?_⟩
  · simpa [language] using (h [true]).2.1 (by simp [language])
  · simpa [language] using (h [false]).2.2 (by simp [language])

/-- A possibly noncomputable requested rate is handled by a fixed dominating polynomial. -/
example (S : Set (List Bool)) : ∃ G ∈ GapP encBits, ∃ P : Polynomial ℕ, ∀ w : List Bool,
    let D := (2 : ℤ) ^ P.eval w.length
    let r := @ite ℕ (w ∈ S) (Classical.propDecidable _) w.length 0
    (0 ≤ G w ∧ G w ≤ D) ∧
      (w ∈ language → (2 : ℤ) ^ r * (D - G w) ≤ D) ∧
      (w ∉ language → (2 : ℤ) ^ r * G w ≤ D) := by
  classical
  apply exists_AWPP_gap_errorExponent language_mem
  exact PolyBounded.self.mono fun w => by
    simp only [encBits_apply]
    split_ifs <;> lia

/-- Zero requested exponent permits the empty majority experiment and its constant zero output,
while one half-width gives a two-trial majority weight of `g ^ 2 = 9`. -/
example : AWPPAmplification.majorityPolynomial 3 4 0 = 0 ∧
    AWPPAmplification.majorityPolynomial 3 4 1 = 9 := by
  decide

/-- A denominator of one is allowed, forcing the exact accepting endpoint `1` at `e = 2`. -/
example : AWPPAmplification.majorityPolynomial 1 1 12 = 1 := by
  have hb := AWPPAmplification.majorityPolynomial_bounds
    (g := 1) (m := 0) (e := 2) (by norm_num) (by norm_num)
  have h1 : AWPPAmplification.majorityPolynomial 1 1 12 ≤ 1 := by simpa using hb.1.2
  have h2 : 4 * (1 - AWPPAmplification.majorityPolynomial 1 1 12) ≤ 1 := by
    simpa using hb.2.1 (by norm_num)
  lia

/-- One APP witness handles the empty word at the diagonal and separates yes and no words at
padding length `9`, with error `2⁻¹⁰` there rather than the length-one error `2⁻²`. -/
example : language ∈ PP encBits ∧
    ∃ f ∈ GapP (encProd encBits encUnary), ∃ d ∈ GapP encUnary,
      (0 < d 0 ∧ 2 * f ([], 0) ≤ d 0) ∧
      0 < d 9 ∧ 1024 * (d 9 - f ([true], 9)) ≤ d 9 ∧ 1024 * f ([false], 9) ≤ d 9 := by
  have hAPP := AWPP_subset_APP language_mem
  obtain ⟨f, hf, d, hd, h⟩ := hAPP (Polynomial.X + 1)
  obtain ⟨h0, _, _, hn0⟩ := h [] 0 (by simp [encBits_apply])
  obtain ⟨h9, _, hy9, _⟩ := h [true] 9 (by simp [encBits_apply])
  obtain ⟨_, _, _, hn9⟩ := h [false] 9 (by simp [encBits_apply])
  refine ⟨APP_subset_PP hAPP, f, hf, d, hd, ⟨h0, ?_⟩, h9, ?_, ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      zero_add, pow_one] using hn0 (by simp [language])
  · simpa [Polynomial.eval_add] using hy9 (by simp [language])
  · simpa [Polynomial.eval_add] using hn9 (by simp [language])

end Cslib.Complexity.Tests.UniformAWPP

namespace CslibFrontierTests.AWPPLowness

open Cslib.Complexity Turing.MultiTapeTM

/-- The empty language has the zero GapP witness and denominator one. -/
theorem empty_mem : (∅ : Set (List Bool)) ∈ AWPP encBits := by
  refine ⟨0, GapP.zero_mem, 0, fun w => ?_⟩
  norm_num

/-- The universal language has the constant-one GapP witness and denominator one. -/
theorem univ_mem : (Set.univ : Set (List Bool)) ∈ AWPP encBits := by
  refine ⟨1, GapP.one_mem, 0, fun w => ?_⟩
  norm_num

/-- Both endpoint `AWPP` oracles collapse `PPWithOracle` to `PP`, so their relativized `PP`
classes coincide across both `encBits` and `encBool`. -/
example :
    (PPWithOracle (∅ : Set (List Bool)) encBits = PP encBits ∧
      PPWithOracle (Set.univ : Set (List Bool)) encBits = PP encBits ∧
      PPWithOracle (∅ : Set (List Bool)) encBits =
        PPWithOracle (Set.univ : Set (List Bool)) encBits) ∧
    (PPWithOracle (∅ : Set (List Bool)) encBool = PP encBool ∧
      PPWithOracle (Set.univ : Set (List Bool)) encBool = PP encBool ∧
      PPWithOracle (∅ : Set (List Bool)) encBool =
        PPWithOracle (Set.univ : Set (List Bool)) encBool) := by
  have h0b := PPWithOracle_eq_PP_of_mem_AWPP empty_mem encBits
  have h1b := PPWithOracle_eq_PP_of_mem_AWPP univ_mem encBits
  have h0 := PPWithOracle_eq_PP_of_mem_AWPP empty_mem encBool
  have h1 := PPWithOracle_eq_PP_of_mem_AWPP univ_mem encBool
  exact ⟨⟨h0b, h1b, h0b.trans h1b.symm⟩, ⟨h0, h1, h0.trans h1.symm⟩⟩

/-- A nonempty AWPP oracle admits weights even when every query is truncated to the empty word
and the requested error exponent is zero. Bounds still cover arbitrary replay words. -/
example : ∃ H ∈ GapP (encProd encBits encBits), ∃ R : List Bool → ℕ,
    ComputableInPolyTime R encBits encUnary ∧ ∀ a w,
      let D := (2 : ℤ) ^ R a
      (0 ≤ H (a, w) ∧ H (a, w) ≤ D) ∧ D - H (a, w) ≤ D := by
  obtain ⟨H, hH, R, hR, hb⟩ := exists_AWPP_queryWeights univ_mem
    (T := fun _ : List Bool => 0) (e := fun _ : List Bool => 0)
    (.const 0) (.const 0)
  refine ⟨H, hH, R, hR, fun a w => ⟨(hb a w).1, ?_⟩⟩
  simpa only [pow_zero, one_mul] using (hb a w).2.1 (Set.mem_univ _)

end CslibFrontierTests.AWPPLowness
