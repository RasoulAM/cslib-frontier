/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.PolyTime.ParityFactorEval
import CslibFrontier.Logics.Propositional.CNF.ParityTests
meta import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate

/-!
# Tests for Beigel–Tarui parity amplifiers, factor-jet evaluation, and greedy parity tests

Covers base-`h` polynomial decompositions and degree/congruence checks, concrete
`parityLinearCoeffs` and `evalParityFactorJet` evaluations with `fun_prop` polytime synthesis, and
greedy parity-test counting and execution.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.ParityAmplifier

section AmplifierPolynomial

open Finset Polynomial

private theorem parityAmplifier_two_decomp :
    parityAmplifier 2 = (1 - X) + hPoly * (2 * X - 1) := by
  rw [parityAmplifier_two, hPoly]
  ring

private theorem div_mod_parityAmplifier_two :
    parityAmplifier 2 /ₘ hPoly = 2 * X - 1 ∧ parityAmplifier 2 %ₘ hPoly = 1 - X := by
  apply div_modByMonic_unique (2 * X - 1) (1 - X) monic_hPoly
  refine ⟨parityAmplifier_two_decomp.symm, ?_⟩
  rw [degree_eq_natDegree monic_hPoly.ne_zero, natDegree_hPoly]
  refine (degree_sub_le 1 X).trans_lt ?_
  rw [degree_one, degree_X]
  decide

example : parityBaseDigit 2 0 = 1 - X ∧ parityBaseDigit 2 1 = 2 * X - 1 := by
  refine ⟨div_mod_parityAmplifier_two.2, ?_⟩
  change (parityAmplifier 2 /ₘ hPoly) %ₘ hPoly = 2 * X - 1
  rw [div_mod_parityAmplifier_two.1, (modByMonic_eq_self_iff monic_hPoly).mpr]
  rw [degree_eq_natDegree monic_hPoly.ne_zero, natDegree_hPoly]
  refine degree_le_natDegree.trans_lt ?_
  rw [Nat.cast_lt]
  have h1 : (2 * X - 1 : ℤ[X]).natDegree ≤ max (2 * X : ℤ[X]).natDegree (1 : ℤ[X]).natDegree :=
    natDegree_sub_le (2 * X) 1
  have h2 : (2 * X : ℤ[X]).natDegree ≤ (2 : ℤ[X]).natDegree + (X : ℤ[X]).natDegree :=
    natDegree_mul_le
  rw [natDegree_ofNat, natDegree_X] at h2
  rw [natDegree_one] at h1
  omega

example :
    sumCoeffsBelow 2 (∏ i ∈ (∅ : Finset (Fin 0)), parityFactor 2 (![] i)) ≡ 1 [ZMOD (2 : ℤ) ^ 2] ∧
    sumCoeffsBelow 2 (∏ i : Fin 2, parityFactor 2 (![(4 : ℤ), -2] i)) ≡ 1 [ZMOD (2 : ℤ) ^ 2] ∧
    sumCoeffsBelow 2 (∏ i : Fin 2, parityFactor 2 (![(4 : ℤ), 3] i)) ≡ 0 [ZMOD (2 : ℤ) ^ 2] ∧
    (sumCoeffsBelow 2
      (∏ i ∈ (univ : Finset (Fin 2)),
        parityFactor 2 (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ))).totalDegree ≤ 4 := by
  refine ⟨by simpa only [prod_empty] using
      sumCoeffsBelow_prod_parityFactor_modEq (∅ : Finset (Fin 0)) 2 ![], ?_, ?_, ?_⟩
  · have h := sumCoeffsBelow_prod_parityFactor_modEq (univ : Finset (Fin 2)) 2 ![(4 : ℤ), -2]
    have hrhs : (∏ i : Fin 2, if Even (![(4 : ℤ), -2] i) then (1 : ℤ) else 0) = 1 := by
      rw [Fin.prod_univ_two]
      have h0 : Even (![(4 : ℤ), -2] 0) := ⟨2, by decide⟩
      have h1 : Even (![(4 : ℤ), -2] 1) := ⟨-1, by decide⟩
      simp only [h0, h1, ↓reduceIte, mul_one]
    rwa [hrhs] at h
  · have h := sumCoeffsBelow_prod_parityFactor_modEq (univ : Finset (Fin 2)) 2 ![(4 : ℤ), 3]
    have hrhs : (∏ i : Fin 2, if Even (![(4 : ℤ), 3] i) then (1 : ℤ) else 0) = 0 := by
      rw [Fin.prod_univ_two]
      have h1 : ¬Even (![(4 : ℤ), 3] 1) := by decide
      simp only [h1, ↓reduceIte, mul_zero]
    rwa [hrhs] at h
  · have h := totalDegree_sumCoeffsBelow_prod_parityFactor_le
      (I := (univ : Finset (Fin 2))) 2
      (y := fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ)) (d := 1)
      (fun i _ => by rw [MvPolynomial.totalDegree_X])
    simpa only [card_univ, Fintype.card_fin] using h

end AmplifierPolynomial

section FactorEval

open Cslib Turing.MultiTapeTM

example :
    parityLinearCoeffs 0 = [] ∧
      parityLinearCoeffs 1 = [(1, -1)] ∧
      parityLinearCoeffs 2 = [(1, -1), (-1, 2)] ∧
      parityLinearCoeffs 3 = [(1, -1), (-1, 2), (3, -6)] ∧
      parityLinearCoeffs 4 = [(1, -1), (-1, 2), (3, -6), (-10, 20)] ∧
    ([1, 2, 3, 4].all fun ℓ =>
      ([-3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).all fun y =>
        decide (evalParityAmplifier ℓ y % ((2 : ℤ) ^ ℓ) = if y % 2 = 0 then 1 else 0)) = true ∧
    evalParityFactorJet 0 3 6 [12, -3, 5] = [] ∧
      evalParityFactorJet 3 0 6 [12, -3, 5] = [[], [], []] ∧
      evalParityFactorJet 3 2 6 [12] = [[-216, 1296], [0, 0], [0, 0]] ∧
      evalParityFactorJet 1 1 0 [1] = [[-1]] ∧
      evalParityFactorJet 2 2 0 [1, 2] = [[0, 2], [0, 12]] ∧
    evalParityFactorJet 3 3 6 [12, -3, 5] =
      [[-7776, 46656, -279936], [3888, -50544, 513216], [-6480, 101736, -1222776]] ∧
    ((evalParityFactorJet 3 3 6 [12, -3, 5]).getD 0 []).sum = 6 ^ 5 * evalParityAmplifier 3 2 ∧
      evalParityAmplifier 3 2 = -31 ∧ Int.emod (evalParityAmplifier 3 2) 8 = 1 ∧
    (evalParityFactorJet 3 3 6 [12, -3, 5]).map List.sum = [-241056, 466560, -1127520] := by
  decide +kernel

example :
    IsTableShape 3 3 (evalParityFactorJet 3 3 6 [12, -3, 5]) ∧
      rowEntry (evalParityFactorJet 3 3 6 [12, -3, 5]) 2 1 = 101736 ∧
      rowEntry (evalParityFactorJet 3 3 6 [12, -3, 5]) 2 4 = 0 ∧
      jetL1Norm (evalParityFactorJet 3 3 6 [12, -3, 5]) = 2233008 ∧
      jetL1Norm (evalParityFactorJet 3 3 6 [12, -3, 5]) ≤
        3 * 2 ^ (7 * 3 ^ 2) * (polyNorm1 ([12, -3, 5].take 3) + (6 : ℤ).natAbs + 2) ^ (2 * 3 - 1) ∧
    ((Polynomial.parityBaseDigit 3 2).coeff 0, (Polynomial.parityBaseDigit 3 2).coeff 1) =
        (3, -6) ∧
      ((Polynomial.parityBaseDigit 3 5).coeff 0, (Polynomial.parityBaseDigit 3 5).coeff 1) =
        (0, 0) ∧
      (Polynomial.ofCoeffList [12, -3, 5]).coeffNorm1 = 20 ∧
    ((Cslib.BitString.parityFactorCleared 3 (Polynomial.C 6)
        (Polynomial.ofCoeffList [12, -3, 5])).coeff 1).coeff 2 = 101736 ∧
      ((Cslib.BitString.parityFactorCleared 3 (Polynomial.C 6)
        (Polynomial.ofCoeffList [12, -3, 5])).coeff 4).coeff 2 = 0 :=
  ⟨isTableShape_evalParityFactorJet 3 3 6 [12, -3, 5], rfl, rfl, rfl,
   jetL1Norm_evalParityFactorJet_le 3 3 6 [12, -3, 5],
   (getD_parityLinearCoeffs_eq_parityBaseDigit 3 2).symm,
   (getD_parityLinearCoeffs_eq_parityBaseDigit 3 5).symm,
   Polynomial.coeffNorm1_ofCoeffList [12, -3, 5],
   (evalParityFactorJet_entry_eq_parityFactorCleared (J := 3) (by decide) 3 1 6 [12, -3, 5]).symm,
   (evalParityFactorJet_entry_eq_parityFactorCleared (J := 3) (by decide) 3 4 6 [12, -3, 5]).symm⟩

example :
    ComputableInPolyTime (fun n : ℕ => parityLinearCoeffs (2 * n + 1))
      encUnary (encList (encProd encIntBin encIntBin)) := by
  fun_prop

example :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℤ × List ℤ) =>
        let A := evalParityFactorJet (p.1.1 + 1) (p.1.2 + 1) p.2.1
          (polyAdd (truncZJet (p.1.1 + 1) p.2.2)
            (powZJet (p.1.1 + 1) (mulZJet (p.1.1 + 1) p.2.2 p.2.2) p.1.2))
        rowEntry (convJet (p.1.1 + 1) (p.1.2 + 1) A A) p.1.1 p.1.2)
      (encProd (encProd encUnary encUnary) (encProd encIntBin (encList encIntBin)))
      encIntBin := by
  fun_prop

-- Encoded words unchanged from the former right-nested binary-integer tuple encoding.
example (r : DivModByHResult) :
    encDivModByHResult r =
      encProd (encList encIntBin) (encProd encIntBin encIntBin)
        (r.quot, (r.remConst, r.remLin)) :=
  rfl

-- Computable `divModByH` evaluation and exposed `DecidableEq` across all fields.
example :
    let r : DivModByHResult := divModByH [5, -2, 3, 1]
    divModByH [] = { quot := [], remConst := 0, remLin := 0 } ∧
      r = { quot := [4, 1, 0, 0], remConst := 5, remLin := 2 } ∧
      r = ⟨[4, 1, 0, 0], 5, 2⟩ ∧
      r ≠ { r with quot := [4, 1] } ∧
      r ≠ { r with remConst := 4 } ∧
      r ≠ { r with remLin := 3 } ∧
      divModByH (parityPolyCoeffs 2) =
        { quot := [-1, 2, 0, 0, 0, 0, 0], remConst := 1, remLin := -1 } := by
  decide

-- Boundary, short/long, negative-coefficient, and inequality witnesses for `mulZJet`/`powZJet`.
example :
    mulZJet 0 [1, 2, 3] [4, 5] = [] ∧
      mulZJet 1 [] [3] = [0] ∧
      mulZJet 1 [3, 5] [-7, 9] = [-21] ∧
      mulZJet 4 [] [1, 2, 3] = [0, 0, 0, 0] ∧
      mulZJet 5 [1, -2, 3] [4, 0, -5, 6, 7, 8] = [4, -8, 7, 16, -20] ∧
      mulZJet 6 [-3, 2, -1] [5, -4] = [-15, 22, -13, 4, 0, 0] ∧
      powZJet 0 [1, 2] 0 = [] ∧
      powZJet 0 [1, 2] 5 = [] ∧
      powZJet 1 [] 0 = [1] ∧
      powZJet 1 [] 3 = [0] ∧
      powZJet 1 [-3, 5] 0 = [1] ∧
      powZJet 1 [-3, 5] 1 = [-3] ∧
      powZJet 1 [-3, 5] 5 = [-243] ∧
      powZJet 4 [] 0 = [1, 0, 0, 0] ∧
      powZJet 4 [] 1 = [0, 0, 0, 0] ∧
      powZJet 4 [1, -1] 0 = [1, 0, 0, 0] ∧
      powZJet 4 [1, -1] 1 = [1, -1, 0, 0] ∧
      powZJet 4 [1, -1] 5 = [1, -5, 10, -10] ∧
      powZJet 5 [2, -3, 1] 7 = [128, -1344, 6496, -19152, 38472] ∧
      powZJet 3 [1, 2, 3, 4, 5] 1 = [1, 2, 3] ∧
      powZJet 3 [1, 2, 3, 4, 5] 4 = [1, 8, 36] ∧
      powZJet 4 [] 0 ≠ [] ∧
      powZJet 4 [1, -1] 1 ≠ [1, -1] ∧
      mulZJet 3 [1, 2, 3, 4] [1, 1] ≠ polyMul [1, 2, 3, 4] [1, 1] := by
  decide

-- Exact equality of `mulZJetImpl` and `powZJetImpl` with the mathematical specs on concrete inputs.
example :
    mulZJetImpl 5 [1, -2, 3] [4, 0, -5, 6, 7, 8] = [4, -8, 7, 16, -20] ∧
      powZJetImpl 4 [] 0 = [1, 0, 0, 0] ∧
      powZJetImpl 4 [1, -1] 1 = [1, -1, 0, 0] ∧
      powZJetImpl 5 [2, -3, 1] 7 = [128, -1344, 6496, -19152, 38472] := by
  rw [← mulZJet_eq_mulZJetImpl, ← powZJet_eq_powZJetImpl]
  decide

-- Compiled `@[csimp]` runtime checks: boundary cases, higher-order partial applications,
-- large-exponent repeated squaring, and `O(J^2)` jet/polynomial multiplication.
#guard
  mulZJet 0 [1, 2, 3] [4, 5] == [] &&
    mulZJet 1 [3, 5] [-7, 9] == [-21] &&
    mulZJet 5 [1, -2, 3] [4, 0, -5, 6, 7, 8] == mulZJetImpl 5 [1, -2, 3] [4, 0, -5, 6, 7, 8] &&
    mulZJet 6 [-3, 2, -1] [5, -4] == [-15, 22, -13, 4, 0, 0]
#guard
  powZJet 0 [1, 2, 3] 1000000 == [] &&
    powZJet 1 [-1, 7] 1000000 == [1] &&
    powZJet 1 [-1, 7] 1000001 == [-1] &&
    powZJet 4 [] 0 == [1, 0, 0, 0] &&
    powZJet 4 [] 1 == [0, 0, 0, 0] &&
    powZJet 3 [1, 1] 100000 == [1, 100000, 4999950000] &&
    powZJet 3 [1, -1] 1000000 == [1, -1000000, 499999500000] &&
    powZJet 5 [2, -3, 1] 7 == powZJetImpl 5 [2, -3, 1] 7
#guard
  let mulU := mulZJet 5 [1, -2, 3]
  let powU := powZJet 4 [1, -1]
  [[], [1], [4, 0, -5, 6, 7, 8]].map mulU ==
      [[0, 0, 0, 0, 0], [1, -2, 3, 0, 0], [4, -8, 7, 16, -20]] &&
    [0, 1, 2, 5].map powU ==
      [[1, 0, 0, 0], [1, -1, 0, 0], [1, -2, 1, 0], [1, -5, 10, -10]]
#guard
  let u := List.replicate 800 (1 : ℤ)
  let prod := mulZJet 800 u u
  prod.length == 800 && prod.getLastD 0 == 800
#guard
  let y := List.replicate 800 (1 : ℤ)
  let scaled := polyMul [2] y
  let half := List.replicate 400 (1 : ℤ)
  let sq := polyMul half half
  scaled.length == 801 && scaled.headD 0 == 2 && scaled.getD 799 0 == 2 &&
    scaled.getLastD 0 == 0 && sq.length == 800 && sq.getD 399 0 == 400 && sq.getLastD 0 == 0

end FactorEval

section GreedyParityTests

open Finset Cslib.BitString Cslib.Logic.PL

private def andFormula : CNF (Fin 2) := [[(0, true)], [(1, true)]]

example :
    testRow (m := 3) ![(0, true), (2, true), (0, true)] = ![false, false, true] ∧
    testParity (m := 3) ![(0, true), (2, true), (0, true)] ![true, true, true] = true ∧
    #{γ : Fin 1 → Fin 2 × Bool | testParity γ ![true, false] = true} = 1 ∧
    4 * #{γ : Fin 1 → Fin 4 × Bool | testParity γ ![true, false, false, false] = true} <
      (2 * 4) ^ 1 ∧
    andFormula.violations ![true, false] ⟨0, by decide⟩ = false ∧
    andFormula.violations ![true, false] ⟨1, by decide⟩ = true ∧
    andFormula.violations ![true, true] = 0 := by
  decide

example :
    (2 * 4) ^ 2 ≤
      4 * #{γ : Fin 2 → Fin 4 × Bool | testParity γ ![true, true, false, false] = true} ∧
    numPassing andFormula.violations [] = 1 + 3 :=
  ⟨pow_le_four_mul_card_testParity_eq_true _ (by decide) (by decide),
    by rw [numPassing_eq]; decide⟩

private def unitFormula : CNF (Fin 1) := [[(0, true)]]
private def unitList : Fin 1 → Fin unitFormula.length × Bool := fun _ => (⟨0, by decide⟩, true)
private def unitRows (i : ℕ) : List (Fin unitFormula.length → Bool) :=
  List.replicate i (testRow unitList)

private theorem accepts_unitRows (i : ℕ) (σ : Fin 1 → Bool) :
    PassesTests unitFormula.violations (unitRows i ++ [testRow unitList]) σ ↔
      testRow unitList ⬝ᵥ unitFormula.violations σ = false := by
  simp only [PassesTests, unitRows, List.mem_append, List.mem_replicate, List.mem_singleton]
  constructor
  · exact fun h => h _ (Or.inr rfl)
  · rintro h r (⟨-, rfl⟩ | rfl) <;> exact h

private theorem numPassing_unitRows (i : ℕ) :
    numPassing unitFormula.violations (unitRows i ++ [testRow unitList]) = 1 := by
  simp only [numPassing, accepts_unitRows]
  decide

example : numPassing unitFormula.violations (unitRows (3 * Fintype.card (Fin 1))) = 1 := by
  rw [CNF.numPassing_greedy unitFormula (P := 1) (by decide) le_rfl unitRows
    (fun σ _ h => by
      have : σ = ![false] := by funext i; fin_cases i; simpa [unitFormula, CNF.eval,
        Clause.eval, Literal.eval] using h
      subst this
      decide)
    (fun _ => unitList) (fun i => List.replicate_succ' ..)
    (fun i γ' => by
      rw [numPassing_unitRows, numPassing_eq]
      exact le_add_of_le_left (by decide))]
  decide

end GreedyParityTests

end CslibFrontierTests.ParityAmplifier
