/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.FunctionHiding
public import CslibFrontierTests.Crypto.SubExpSXDH

/-!
# Dual Pairing Vector Space and Function-Hiding IPFE tests

Concrete boundary witnesses, end-to-end decryption checks, rejection witnesses, rank-bounded matrix
factorization checks, and client-ergonomics tests across `module` boundaries for
`CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE`:

1. **Concrete DPVS pairing with dual basis (`dpvsPairWord_dualBasis`)** in dimension `6` (`ℓ = 2`)
   over `biDecodablePrimePairing` at `d7` using the non-identity orthogonal basis `slotSwapGL 7 2`.
2. **End-to-end `fhIPFEDecGT` and `fhIPFEDec` correctness** on `biDecodablePrimePairing` at `d7`
   (positive inner product `2`, negative `-2`, zero `0`, and `fhIPFEDec_correct_valMinAbs`).
3. **Rejection witnesses**:
   - out-of-range inner product (`outBound = 1`, inner product `3` -> `none`);
   - wrong-length key/ciphertext vectors (`sk.length ≠ 6` -> `none`);
   - non-canonical / malformed bit-string word `[false]` -> `none`;
   - non-subgroup order-2 torsion word on `cofactor2PairingFamily` -> `none`.
4. **Concrete `factorInnerProdMatrix` round-trip** on a `3 × 3` rank-2 matrix over `ZMod 7`.
5. **Client ergonomics and non-vacuity**: instantiates `SubExpSXDH.fhIPFE_subExpIndSecure`,
   `SubExpSXDH.fhIPFE_subExpSimSecure`, strict-PPT/poly-time certificates, and confirms
   `¬ SubExpSXDH constPrimePairingSetup`.

## References

* Builds on in-repo `cslib-frontier` foundations
  (https://github.com/cslib-community/cslib-frontier, commit
  `9b99f55d34c2c21db2bed0531f4c37d5aced45f1`, Apache-2.0).
-/

public section

namespace CslibFrontierTests.Crypto.FunctionHidingIPFE

open Cslib Cslib.Crypto Cslib.Crypto.AdvancedEnc.IPFE Cslib.Probability Turing.MultiTapeTM
open Cslib.Complexity.ZModLinAlg CslibFrontierTests.Crypto.Pairing
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.SubExpSXDH
open scoped Matrix

/-! ### Concrete DPVS dual-basis pairing witness in dimension `6` (`ℓ = 2`) -/

private theorem dotProduct_concrete_pos :
    dotProduct (toZModVec 7 2 [2, 1]) (toZModVec 7 2 [1, 0]) = (2 : ℤ) := by
  simp only [dotProduct, Fin.sum_univ_two, toZModVec_apply]
  decide
private theorem dotProduct_concrete_neg :
    dotProduct (toZModVec 7 2 [2, 1]) (toZModVec 7 2 [6, 0]) = (-2 : ℤ) := by
  simp only [dotProduct, Fin.sum_univ_two, toZModVec_apply]
  decide
private theorem dotProduct_concrete_zero :
    dotProduct (toZModVec 7 2 [2, 1]) (toZModVec 7 2 [3, 1]) = (0 : ℤ) := by
  simp only [dotProduct, Fin.sum_univ_two, toZModVec_apply]
  decide
private theorem dotProduct_concrete_oor :
    dotProduct (toZModVec 7 2 [3, 0]) (toZModVec 7 2 [1, 0]) = (3 : ℤ) := by
  simp only [dotProduct, Fin.sum_univ_two, toZModVec_apply]
  decide

/-- Concrete dimension-6 DPVS pairing under the non-identity basis `slotSwapGL 7 2` recovers the
inner product `2 • gT` in `ZMod 7`. -/
theorem dpvsPairWord_slotSwap_d7 :
    let B := slotSwapGL 7 2
    let u := toZModVec 7 (2 * 2 + 2) (fhIPFEKeyVec 2 [2, 1] 5)
    let v := toZModVec 7 (2 * 2 + 2) (fhIPFEEncVec 2 [1, 0] 4)
    fhIPFEDecGT biDecodablePrimePairing d7 2
      (List.ofFn fun i => biDecodablePrimePairing.G₀.encode d7 ((B.val *ᵥ u) i • 1))
      (List.ofFn fun i => biDecodablePrimePairing.G₁.encode d7 ((dualMat B *ᵥ v) i • 1)) =
      some (biDecodablePrimePairing.GT.encode d7 ((2 : ZMod 7) • 1)) := by
  dsimp only
  rw [fhIPFEDecGT, dpvsPairWord_dualBasis, dotProduct_fhIPFEKeyVec_fhIPFEEncVec,
    dotProduct_concrete_pos]
  rfl

/-! ### End-to-end `fhIPFEDecGT` and `fhIPFEDec` correctness on `biDecodablePrimePairing` at `d7` -/

/-- Exact `GT` decryption recovers `2 • gT` for `x = [2, 1]`, `y = [1, 0]` in `ZMod 7`. -/
example {κ : ℕ} {msk : FHIPFEMsk biDecodablePrimePairing} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc biDecodablePrimePairing κ 2 d7)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen biDecodablePrimePairing κ msk [2, 1])).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc biDecodablePrimePairing κ msk [1, 0])).support) :
    fhIPFEDecGT biDecodablePrimePairing d7 2 sk ct =
      some (biDecodablePrimePairing.GT.encode d7 ((2 : ZMod 7) • 1)) := by
  rw [fhIPFEDecGT_correct biDecodablePrimePairing hmsk hsk hct, dotProduct_concrete_pos]
  rfl

/-- Positive inner product `2` recovered by `fhIPFEDec` with `outBound = 3` (`2 * 3 < 7`). -/
example {κ : ℕ} {msk : FHIPFEMsk biDecodablePrimePairing} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc biDecodablePrimePairing κ 2 d7)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen biDecodablePrimePairing κ msk [2, 1])).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc biDecodablePrimePairing κ msk [1, 0])).support) :
    fhIPFEDec biDecodablePrimePairing d7 2 3 sk ct = some 2 :=
  fhIPFEDec_correct biDecodablePrimePairing hmsk hsk hct (by decide) (by norm_num)
    dotProduct_concrete_pos

/-- Negative inner product `-2` recovered by `fhIPFEDec` via `ZMod.valMinAbs`. -/
example {κ : ℕ} {msk : FHIPFEMsk biDecodablePrimePairing} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc biDecodablePrimePairing κ 2 d7)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen biDecodablePrimePairing κ msk [2, 1])).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc biDecodablePrimePairing κ msk [6, 0])).support) :
    fhIPFEDec biDecodablePrimePairing d7 2 3 sk ct = some (-2) := by
  have h := fhIPFEDec_correct_valMinAbs biDecodablePrimePairing hmsk hsk hct (outBound := 3)
    (by decide) (by
      rw [dotProduct_concrete_neg]
      decide)
  rw [dotProduct_concrete_neg] at h
  exact h.trans (by decide)

/-- Zero inner product `0` (`2 * 3 + 1 * 1 ≡ 0 (mod 7)`) recovered by `fhIPFEDec`. -/
example {κ : ℕ} {msk : FHIPFEMsk biDecodablePrimePairing} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc biDecodablePrimePairing κ 2 d7)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen biDecodablePrimePairing κ msk [2, 1])).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc biDecodablePrimePairing κ msk [3, 1])).support) :
    fhIPFEDec biDecodablePrimePairing d7 2 3 sk ct = some 0 :=
  fhIPFEDec_correct biDecodablePrimePairing hmsk hsk hct (by decide) (by norm_num)
    dotProduct_concrete_zero

/-! ### Rejection witnesses: out-of-range, wrong-length, malformed, and non-subgroup inputs -/

/-- Out-of-range inner product `3` returns `none` when `outBound = 1` in `ZMod 7`. -/
example {κ : ℕ} {msk : FHIPFEMsk biDecodablePrimePairing} {sk ct : List (List Bool)}
    (hmsk : msk ∈ (ProbComp.eval (fhIPFESetupGivenDesc biDecodablePrimePairing κ 2 d7)).support)
    (hsk : sk ∈ (ProbComp.eval (fhIPFEKeyGen biDecodablePrimePairing κ msk [3, 0])).support)
    (hct : ct ∈ (ProbComp.eval (fhIPFEEnc biDecodablePrimePairing κ msk [1, 0])).support) :
    fhIPFEDec biDecodablePrimePairing d7 2 1 sk ct = none :=
  fhIPFEDec_eq_none_of_gt biDecodablePrimePairing hmsk hsk hct dotProduct_concrete_oor
    (by decide) (by decide)

/-- Wrong-length key vector (`sk.length = 2 ≠ 6`) is rejected with `none`. -/
example (ct : List (List Bool)) :
    fhIPFEDec biDecodablePrimePairing d7 2 3 [[true], [true]] ct = none :=
  fhIPFEDec_eq_none_of_length_ne biDecodablePrimePairing (Or.inl (by decide))

/-- Non-canonical bit string `[false]` in a key coordinate is rejected with `none`. -/
example (ct : List (List Bool)) :
    fhIPFEDec biDecodablePrimePairing d7 2 3
      ([false] :: List.replicate 5 (biDecodablePrimePairing.G₀.encode d7 0)) ct = none := by
  cases h : fhIPFEDec biDecodablePrimePairing d7 2 3
      ([false] :: List.replicate 5 (biDecodablePrimePairing.G₀.encode d7 0)) ct with
  | none => rfl
  | some z =>
    obtain ⟨_, u, _, hsk, _, _⟩ := fhIPFEDec_sound biDecodablePrimePairing h
    have h0 := congrArg (fun l => l.getD 0 []) hsk
    rw [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by decide : 0 < 2 * 2 + 2), Option.getD_some] at h0
    have hdec := congrArg (primeDecode d7) h0
    rw [primeDecode_encode] at hdec
    have hnone : primeDecode d7 [false] = none := by decide
    rw [hnone] at hdec
    cases hdec

/-- Cofactor-2 non-subgroup order-2 torsion word in a ciphertext coordinate is rejected with `none`
on `cofactor2PairingFamily`. -/
example (d : Cofactor2OddPrime) (sk : List (List Bool)) :
    fhIPFEDec cofactor2PairingFamily d 0 0 sk
      [cofactor2TorsionWord d, cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)] = none := by
  cases h : fhIPFEDec cofactor2PairingFamily d 0 0 sk
      [cofactor2TorsionWord d, cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)] with
  | none => rfl
  | some z =>
    obtain ⟨_, _, v, _, hct, _⟩ := fhIPFEDec_sound cofactor2PairingFamily h
    have h0 := congrArg (fun l => l.getD 0 []) hct
    rw [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by decide : 0 < 2 * 0 + 2), Option.getD_some] at h0
    have his := congrArg (fun w => cofactor2PairingFamily.isElem₁ (d, w)) h0
    have hfalse := (cofactor2TorsionWord_spec d).2
    have htrue : cofactor2PairingFamily.isElem₁
        (d, cofactor2PairingFamily.G₁.encode d (v ⟨0, by decide⟩)) = true :=
      cofactor2PairingFamily.G₁Dec.isElem_encode d (v ⟨0, by decide⟩)
    rw [hfalse, htrue] at his
    cases his

/-! ### Concrete rank-2 `factorInnerProdMatrix` round-trip over `ZMod 7` -/

/-- `factorInnerProdMatrix` computes an explicit dimension-2 factorization realizing the exact
`3 × 3` inner-product matrix of three rank-2 vectors over `ZMod 7`. -/
theorem factorInnerProdMatrix_d7_rank2 :
    let X : List (List ℕ) := [[1, 2], [3, 4], [4, 6]]
    let Y : List (List ℕ) := [[1, 0], [0, 1], [2, 3]]
    let M := innerProdMatrix 7 2 X Y
    let p := factorInnerProdMatrix 7 2 3 M
    M = [[1, 2, 1], [3, 4, 4], [4, 6, 5]] ∧
      p = ([[1, 0], [3, 5], [4, 5]], [[1, 0], [2, 1], [1, 3]]) ∧
      innerProdMatrix 7 2 p.1 p.2 = M := by
  decide +kernel

/-! ### Client ergonomics and `SubExpSXDH` non-vacuity across `module` boundaries -/

/-- `constPrimePairingSetup` refutes `SubExpSXDH`, confirming non-vacuity of the premise. -/
example : ¬ SubExpSXDH constPrimePairingSetup :=
  not_subExpSXDH_constPrimePairingSetup

/-- End-to-end client instantiation of `SubExpSXDH.fhIPFE_subExpIndSecure`,
`SubExpSXDH.fhIPFE_subExpSimSecure`, and the scheme strict-PPT/poly-time certificates. -/
example (S : PrimePairingSetup) (h : SubExpSXDH S) :
    (∃ d > 0, ∀ {ℓ qK qC : ℕ → ℕ} (X₀ Y₀ X₁ Y₁ : ℕ → List (List ℕ)),
      PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
      (∀ κ, (X₀ κ).length = qK κ) → (∀ κ, (X₁ κ).length = qK κ) →
      (∀ κ, (Y₀ κ).length = qC κ) → (∀ κ, (Y₁ κ).length = qC κ) →
      (∀ κ (i : Fin (qK κ)) (j : Fin (qC κ)),
        dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₀ κ).getD i.val []))
          (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₀ κ).getD j.val [])) =
        dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₁ κ).getD i.val []))
          (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₁ κ).getD j.val []))) →
      SubExpCircuitIndistinguishableWithExp d
        (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
        (fhIPFEViewEnsemble S ℓ X₀ Y₀) (fhIPFEViewEnsemble S ℓ X₁ Y₁)) ∧
    (∃ d > 0, ∀ {ℓ qK qC : ℕ → ℕ} (X Y : ℕ → List (List ℕ)),
      PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
      (∀ κ, (X κ).length = qK κ) → (∀ κ, (Y κ).length = qC κ) →
      SubExpCircuitIndistinguishableWithExp d
        (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 2) qK qC)
        (fhIPFEViewEnsemble S ℓ X Y)
        (fhIPFESimEnsemble S ℓ qC
          (fun κ => innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ)))) ∧
    IsPPTOn (encProd encUnary encUnary) (encFHIPFEMsk S.P) (fun ⟨κ, ℓ⟩ => fhIPFESetup S κ ℓ) ∧
    IsPPTOn (encProd (encProd encUnary (encFHIPFEMsk S.P)) (encList encNat)) encElemVec
      (fun ⟨⟨κ, msk⟩, x⟩ => fhIPFEKeyGen S.P κ msk x) ∧
    IsPPTOn (encProd (encProd encUnary (encFHIPFEMsk S.P)) (encList encNat)) encElemVec
      (fun ⟨⟨κ, msk⟩, y⟩ => fhIPFEEnc S.P κ msk y) ∧
    ComputableInPolyTime
      (fun ⟨⟨⟨d, ℓ⟩, B⟩, ⟨sk, ct⟩⟩ => fhIPFEDec S.P d ℓ B sk ct)
      (encProd (encProd (encProd S.P.G₀.encDesc encUnary) encUnary)
        (encProd encElemVec encElemVec)) (encSilentOption encIntBin) ∧
    IsPPTOn (encProd (encProd (encProd encUnary encUnary) encUnary) encMatNat)
      (encDPVSView S.P.G₀) (fun ⟨⟨⟨κ, ℓ⟩, qC⟩, M⟩ => fhIPFESimComp S κ ℓ qC M) :=
  ⟨SubExpSXDH.fhIPFE_subExpIndSecure h, SubExpSXDH.fhIPFE_subExpSimSecure h,
    isPPTOn_fhIPFESetup S, isPPTOn_fhIPFEKeyGen S.P, isPPTOn_fhIPFEEnc S.P,
    computableInPolyTime_fhIPFEDec S.P ((ComputableInPolyTime.fst _ _).fst'.fst')
      ((ComputableInPolyTime.fst _ _).fst'.snd') ((ComputableInPolyTime.fst _ _).snd')
      ((ComputableInPolyTime.snd _ _).fst') ((ComputableInPolyTime.snd _ _).snd'),
    isPPTOn_fhIPFESimComp S⟩

end CslibFrontierTests.Crypto.FunctionHidingIPFE
