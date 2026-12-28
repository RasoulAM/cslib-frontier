/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.RNS
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.CiphertextNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Pure-RNS Leveled BGV

Thin BGV-specific layer over
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean` providing native
residue-list realizations, exact algebraic agreement theorems, and uniform `@[fun_prop]`
`ComputableInPolyTime` certificates for pure-RNS leveled BGV multiply-and-switch and decryption
over `RNSBasis k`:

1. **Combined multiply-and-switch** (`bgvRNSMulModSwitchResidues`): composes
   `RLWE.rnsMulRelinResidues` and `RLWE.bgvRNSModDownCtResidues`, matching `BGV.rnsMulModSwitch`
   whenever `d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k))` (covering `k = 0`, `d = 0`,
   `t = 0`, and all `B.init.Q ∣ t` unconditionally).
2. **Unconditional CRT-lifted decryption** (`bgvRNSDecryptResidues`): computes limbwise phases,
   CRT-lifts via `RLWE.rnsDecodePoly`, center-lifts modulo `qs.prod`, and reduces modulo `t` (using
   `Int.natAbs` at `t = 0` to match `ZMod.val` on `ZMod 0`), agreeing unconditionally with
   `BGV.rnsDecrypt` via `BGV.rnsDecrypt_eq` for all `k, d, t : ℕ` (including even `B.Q` midpoints).
3. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli, plaintext modulus `t`, and residues in binary `encNat` (only
   polynomial degree `d` uses unary `encUnary`), plus closed non-vacuity and boundary witnesses.

## Scope

This module supplies only the BGV-specific native realizations matching `BGV.rnsMulModSwitch` and
`BGV.rnsDecrypt` in `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean`. Scheme-generic RNS
encodings, projections, limbwise arithmetic, relinearization, and prime-dropping modulus switching
live in `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean`. It makes no
security claim, hardness assumption, or NTT optimization claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvRNSMulModSwitchResidues`: native combined pure-RNS BGV multiplication,
  relinearization, and prime-dropping modulus switch.
* `Cslib.Crypto.RLWE.BGV.bgvRNSDecryptResidues`: native pure-RNS BGV decryption via CRT lifting.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvRNSMulModSwitchResidues_eq`: exact agreement with
  `BGV.rnsMulModSwitch`.
* `Cslib.Crypto.RLWE.BGV.bgvRNSDecryptResidues_eq`: unconditional agreement with `BGV.rnsDecrypt`
  for all `k, d, t : ℕ` (including `k = 0`, `d = 0`, `t = 0`, `t = 1`, and even `B.Q` midpoints).
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvRNSMulModSwitchResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvRNSDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time certificates.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83–105, Springer, 2019.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native BGV RNS Multiply-and-Switch and Decryption -/

/-- Native combined pure-RNS BGV multiplication, relinearization, and prime-dropping modulus
switch realizing `BGV.rnsMulModSwitch`. -/
@[expose] def bgvRNSMulModSwitchResidues (d t : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  bgvRNSModDownCtResidues qs t (rnsMulRelinResidues d qs rlk ct₁ ct₂)

/-- Native pure-RNS BGV decryption realizing `BGV.rnsDecrypt`: computes limbwise phases, CRT-lifts
via `RLWE.rnsDecodePoly`, center-lifts modulo `qs.prod`, and reduces modulo `t` (using `Int.natAbs`
at `t = 0` to match `ZMod.val` on `ZMod 0`). -/
@[expose] def bgvRNSDecryptResidues (d t : ℕ) (qs : List ℕ) (s : List (List ℕ))
    (rct : List (List ℕ) × List (List ℕ)) : List ℕ :=
  let ph := (qs.zip (s.zip (rct.1.zip rct.2))).map fun (q, s_i, a_i, b_i) =>
    subResidues q b_i (negacyclicMulResidues d q a_i s_i)
  let Q := qs.prod
  (rnsDecodePoly d qs ph).map fun r =>
    let z := valMinAbsResidue Q r
    if t = 0 then z.natAbs else (z % (t : ℤ)).toNat

/-- `bgvRNSMulModSwitchResidues` computes exact residue tables of `BGV.rnsMulModSwitch` whenever
`d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k))`. -/
theorem bgvRNSMulModSwitchResidues_eq {k d t : ℕ} (B : RNSBasis (k + 1))
    (hcop_t : d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k)))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    bgvRNSMulModSwitchResidues d t (List.ofFn B.q) (rnsRelinKeyResidues B rlk)
        (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B.init (rnsMulModSwitch t B rlk rct₁ rct₂) := by
  rw [bgvRNSMulModSwitchResidues, rnsMulRelinResidues_eq, bgvRNSModDownCtResidues_eq B hcop_t]
  rfl

/-- `bgvRNSDecryptResidues` agrees unconditionally with
`polyResidues (BGV.rnsDecrypt t B s rct).coeffs` for all `k, d, t : ℕ` (including `k = 0`, `d = 0`,
`t = 0`, `t = 1`, and even-`B.Q` midpoints). -/
theorem bgvRNSDecryptResidues_eq {k d t : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bgvRNSDecryptResidues d t (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      polyResidues (rnsDecrypt t B s rct).coeffs := by
  have hph :
      (((List.ofFn B.q).zip ((rnsPolyResidues B s).zip
          ((rnsCtResidues B rct).1.zip (rnsCtResidues B rct).2))).map
        fun (q, s_i, a_i, b_i) => subResidues q b_i (negacyclicMulResidues d q a_i s_i)) =
        List.ofFn fun i : Fin k => polyResidues ((rct i).phase (s i)).coeffs := by
    simp only [rnsPolyResidues, rnsCtResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
    have hmul : negacyclicMulResidues d (B.q i) (polyResidues (rct i).mask.coeffs)
        (polyResidues (s i).coeffs) = polyResidues ((rct i).mask * s i).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (B.q_pos i) (rct i).mask.coeffs (s i).coeffs
    rw [Function.comp_apply, hmul, subResidues_polyResidues]
    rfl
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  dsimp only [bgvRNSDecryptResidues]
  rw [rnsDecrypt_eq, hph, rnsDecodePoly_eq, hQ, polyResidues, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  dsimp only [Function.comp_apply, decrypt, Ciphertext.phase]
  rw [valMinAbsResidue_val]
  cases t with
  | zero =>
    simp only [↓reduceIte, zero_mul, sub_zero, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
      coeffs_centerLiftPoly]
    rfl
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, sub_zero, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, coeffs_centerLiftPoly, ← ZMod.val_intCast, Int.toNat_natCast]

/-! ### 2. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bgvRNSMulModSwitchResidues` is computable in uniform polynomial time with unary `d` and binary
moduli, plaintext modulus `t`, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSMulModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {qs : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => bgvRNSMulModSwitchResidues (d x) (t x) (qs x) (rlk x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  realize_ppt [bgvRNSMulModSwitchResidues]

/-- `bgvRNSDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
moduli, plaintext modulus `t`, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {qs : α → List ℕ} {s : α → List (List ℕ)}
    {rct : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => bgvRNSDecryptResidues (d x) (t x) (qs x) (s x) (rct x))
      enc (encList encNat) := by
  have hph : ComputableInPolyTime
      (fun x => rnsDecodePoly (d x) (qs x)
        (((qs x).zip ((s x).zip ((rct x).1.zip (rct x).2))).map fun (q, s_i, a_i, b_i) =>
          subResidues q b_i (negacyclicMulResidues (d x) q a_i s_i)))
      enc (encList encNat) := by realize_ppt
  have hQ : ComputableInPolyTime (fun x : α × ℕ => (qs x.1).prod) (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_prod.comp (hqs.comp (ComputableInPolyTime.fst enc encNat))
  have hz : ComputableInPolyTime (fun x : α × ℕ => valMinAbsResidue (qs x.1).prod x.2)
      (encProd enc encNat) encIntBin :=
    ComputableInPolyTime.valMinAbsResidue hQ (ComputableInPolyTime.snd enc encNat)
  have hcoeff : ComputableInPolyTime
      (fun x : α × ℕ =>
        let z := valMinAbsResidue (qs x.1).prod x.2
        if t x.1 = 0 then z.natAbs else (z % (t x.1 : ℤ)).toNat)
      (encProd enc encNat) encNat := by
    have ht0 : ComputableInPolyTime (fun x : α × ℕ => decide (t x.1 = 0))
        (encProd enc encNat) encBool := by realize_ppt
    have htrue := ComputableInPolyTime.intBin_natAbs.comp hz
    have hfalse := ComputableInPolyTime.intBin_emodNat' hz
      (ht.comp (ComputableInPolyTime.fst enc encNat))
    refine (ht0.ite' htrue hfalse).of_enc_eq fun x => ?_
    by_cases h : t x.1 = 0
    · simp [h]
    · simp [h]
  exact ComputableInPolyTime.mapWith hcoeff ComputableInPolyTime.id' hph

/-! ### 3. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `RNSBasis 2` (`[17, 19]`, `Q = 323`), `d = 2`, `t = 5`, nonzero secret
-- `s = ![1, -1]`, nonzero masks/messages/error exercising multiply-and-switch and unconditional
-- decryption matching `BGV.rnsDecrypt`.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
    let rct₁ := rnsEncrypt 5 B (fun _ => castPoly s) (fun _ => Negacyclic.ofCoeffs ![3, 4]) 1 m₁
    let rct₂ := rnsEncrypt 5 B (fun _ => castPoly s) (fun _ => Negacyclic.ofCoeffs ![5, 2]) 1 m₂
    let rlk := rnsRelinKeyOfErr B (fun _ => castPoly s)
      (fun _ _ => Negacyclic.ofCoeffs ![2, 3]) (fun _ => (5 : ℤ) • (1 : Negacyclic ℤ 2))
    let qs := List.ofFn B.q
    let sr := rnsPolyResidues B fun _ => castPoly s
    let c1 := rnsCtResidues B rct₁
    let c2 := rnsCtResidues B rct₂
    let rlkr := rnsRelinKeyResidues B rlk
    bgvRNSMulModSwitchResidues 2 5 qs rlkr c1 c2 =
        rnsCtResidues B.init (rnsMulModSwitch 5 B rlk rct₁ rct₂) ∧
      bgvRNSDecryptResidues 2 5 qs sr c1 = polyResidues m₁.coeffs := by
  intro B s m₁ m₂ rct₁ rct₂ rlk qs sr c1 c2 rlkr
  have he1 : ∀ r : Fin 2, |(1 : Negacyclic ℤ 2).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> simp
  have hdec : rnsDecrypt 5 B (fun _ => castPoly s) rct₁ = m₁ :=
    rnsDecrypt_rnsEncrypt B (fun _ => castPoly s) _ 1 m₁ he1 (by decide)
  exact ⟨bgvRNSMulModSwitchResidues_eq B (fun _ _ => by decide) rlk rct₁ rct₂,
    by rw [bgvRNSDecryptResidues_eq, hdec]⟩

-- W2: closed concrete evaluations, even-`B.Q` midpoint (`B = ![2, 3]`, `t = 5`, phase `3`), and
-- boundary cases (`d = 0`, `k = 0`, `t = 0`, `t = 1`).
private example :
    let B1 : RNSBasis 1 :=
      { q := ![17]
        hq := fun i => by
          fin_cases i
          decide
        hcop := fun i j h => by
          fin_cases i
          fin_cases j
          exact absurd rfl h }
    let Beven : RNSBasis 2 :=
      { q := ![2, 3]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let sEven : ∀ i : Fin 2, Negacyclic (ZMod (Beven.q i)) 1 := fun _ => 0
    let rctEven : ∀ i : Fin 2, Ciphertext 1 (Beven.q i) := fun _ => ⟨0, Negacyclic.ofCoeffs ![3]⟩
    bgvRNSDecryptResidues 2 5 [17, 19] [[1, 16], [1, 18]]
        ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) = [1, 2] ∧
      bgvRNSDecryptResidues 0 5 [17, 19] [[], []] ([[], []], [[], []]) = [] ∧
      bgvRNSDecryptResidues 2 5 [] [] ([], []) = [0, 0] ∧
      bgvRNSDecryptResidues 2 0 [17] [[0, 0]] ([[0, 0]], [[16, 0]]) = [1, 0] ∧
      bgvRNSDecryptResidues 1 5 (List.ofFn Beven.q) (rnsPolyResidues Beven sEven)
          (rnsCtResidues Beven rctEven) =
        polyResidues (rnsDecrypt 5 Beven sEven rctEven).coeffs ∧
      bgvRNSMulModSwitchResidues 2 1 (List.ofFn B1.q)
          (rnsRelinKeyResidues (d := 2) B1 (fun _ _ => ⟨0, 0⟩))
          (rnsCtResidues (d := 2) B1 fun _ => ⟨0, 0⟩)
          (rnsCtResidues (d := 2) B1 fun _ => ⟨0, 0⟩) =
        rnsCtResidues (d := 2) B1.init (rnsMulModSwitch (d := 2) 1 B1 (fun _ _ => ⟨0, 0⟩)
          (fun _ => ⟨0, 0⟩) (fun _ => ⟨0, 0⟩)) := by
  intro B1 Beven sEven rctEven
  have hsymm : ∀ {k : ℕ} (B : RNSBasis k) (m : Negacyclic ℤ 2),
      (rnsPolyEquiv B 2).symm (fun i => castPoly (q := B.q i) m) =
        castPoly (q := B.Q) m := fun B m =>
    (rnsPolyEquiv B 2).symm_apply_eq.mpr <| funext fun i => Negacyclic.ext <| funext fun r => by
      simp [castPoly]
  have hdec1 : bgvRNSDecryptResidues 2 5 [17, 19] [[1, 16], [1, 18]]
      ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) = [1, 2] := by
    let B2 : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : ∀ i : Fin 2, Negacyclic (ZMod (B2.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let rct : ∀ i : Fin 2, Ciphertext 2 (B2.q i) :=
      fun _ => ⟨Negacyclic.ofCoeffs ![3, 4], Negacyclic.ofCoeffs ![8, 3]⟩
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    have hph : (fun i : Fin 2 => (rct i).phase (s i)) = fun i => castPoly (q := B2.q i) m :=
      funext fun i => Negacyclic.ext <| funext fun r => by fin_cases i <;> fin_cases r <;> decide
    have h := bgvRNSDecryptResidues_eq (t := 5) B2 s rct
    have hq : List.ofFn B2.q = [17, 19] := by decide
    have hs : rnsPolyResidues B2 s = [[1, 16], [1, 18]] := by decide
    have hc : rnsCtResidues B2 rct = ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) := by decide
    rw [hq, hs, hc] at h
    rw [h, rnsDecrypt_eq, hph, hsymm B2 m]
    decide
  have hdec0 : bgvRNSDecryptResidues 2 0 [17] [[0, 0]] ([[0, 0]], [[16, 0]]) = [1, 0] := by
    let s : ∀ i : Fin 1, Negacyclic (ZMod (B1.q i)) 2 := fun _ => 0
    let rct : ∀ i : Fin 1, Ciphertext 2 (B1.q i) := fun _ => ⟨0, Negacyclic.ofCoeffs ![16, 0]⟩
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 0]
    have hph : (fun i : Fin 1 => (rct i).phase (s i)) = fun i => castPoly (q := B1.q i) m :=
      funext fun i => Negacyclic.ext <| funext fun r => by
        fin_cases i
        fin_cases r <;> decide
    have h := bgvRNSDecryptResidues_eq (t := 0) B1 s rct
    have hq : List.ofFn B1.q = [17] := by decide
    have hs : rnsPolyResidues B1 s = [[0, 0]] := by decide
    have hc : rnsCtResidues B1 rct = ([[0, 0]], [[16, 0]]) := by decide
    rw [hq, hs, hc] at h
    rw [h, rnsDecrypt_eq, hph, hsymm B1 m]
    decide
  exact ⟨hdec1, by decide, by decide, hdec0, bgvRNSDecryptResidues_eq Beven sEven rctEven,
    bgvRNSMulModSwitchResidues_eq B1 (fun _ _ => by decide) _ _ _⟩

end Cslib.Crypto.RLWE.BGV
