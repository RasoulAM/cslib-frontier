/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.RNS
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Pure-RNS Leveled BGV

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` witnesses for pure-RNS leveled BGV homomorphic arithmetic
over `RNSBasis k`, reusing `CslibFrontier/Crypto/Computational/SIS/Native.lean` and
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean`:

1. **Encodings and projections** (`encRNSCtResidues`, `encRNSRelinKeyResidues`, `rnsPolyResidues`,
   `rnsCtResidues`, `rnsRelinKeyResidues`): framed binary `[limb][coeff]` residue representations
   reusing `Cslib.Crypto.encPolyVecResidues` and canonical projections from `RNSBasis`-indexed
   polynomials, ciphertexts, and relinearization keys.
2. **Limbwise ciphertext arithmetic** (`rnsCtAddResidues`, `rnsCtSubResidues`, `rnsCtNegResidues`,
   `rnsCtMulConstResidues`): componentwise addition, subtraction, negation, and natural-scalar
   multiplication using only binary moduli and residues (`encNat`, no `d` parameter).
3. **Relinearization, modulus switching, and decryption** (`rnsRelinResidues`,
   `rnsMulRelinResidues`, `bgvRNSModDownCtResidues`, `bgvRNSMulModSwitchResidues`,
   `bgvRNSDecryptResidues`): native centered-CRT relinearization matching `RLWE.rnsRelin` and
   `RLWE.rnsMulRelin`, prime-dropping BGV modulus switching matching `RLWE.bgvRNSModDownCt` and
   `BGV.rnsMulModSwitch` whenever `d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k))`
   (covering `k = 0`, `d = 0`, `t = 0`, and all `B.init.Q ∣ t` unconditionally), and CRT-lifted
   BGV decryption matching `BGV.decrypt t 0 ⟨0, ...⟩` unconditionally for all `k, d, t : ℕ` (and
   bridging to `BGV.rnsDecrypt` under `t ≠ 1 → 2 * |valMinAbs| < B.Q`).
4. **Polynomial-time certificates and witnesses**: uniform `@[fun_prop]` `ComputableInPolyTime`
   witnesses keeping all moduli, residues, plaintext modulus `t`, and scalar `c` in binary `encNat`
   (only polynomial degree `d` uses unary `encUnary` where polynomial length is specified), plus
   closed multi-limb and boundary `private example` witnesses.

## Scope

This module supplies native word-level arithmetic and efficiency certificates for pure-RNS leveled
BGV operations from `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean` and
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic.lean`; it makes no security claim,
hardness assumption, or NTT optimization claim. RNS public-key generation and single-modulus key
switching are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.encRNSCtResidues`, `Cslib.Crypto.RLWE.BGV.encRNSRelinKeyResidues`:
  framed binary residue encodings for RNS ciphertexts and relinearization keys (reusing
  `Cslib.Crypto.encPolyVecResidues` for RNS polynomials).
* `Cslib.Crypto.RLWE.BGV.rnsPolyResidues`, `Cslib.Crypto.RLWE.BGV.rnsCtResidues`,
  `Cslib.Crypto.RLWE.BGV.rnsRelinKeyResidues`: canonical projections into residue-list tables.
* `Cslib.Crypto.RLWE.BGV.rnsPolySubResidues`, `Cslib.Crypto.RLWE.BGV.rnsPolyNegResidues`,
  `Cslib.Crypto.RLWE.BGV.rnsPolyScaleResidues`: limbwise RNS polynomial subtraction, negation,
  and scalar multiplication.
* `Cslib.Crypto.RLWE.BGV.rnsCtAddResidues`, `Cslib.Crypto.RLWE.BGV.rnsCtSubResidues`,
  `Cslib.Crypto.RLWE.BGV.rnsCtNegResidues`, `Cslib.Crypto.RLWE.BGV.rnsCtMulConstResidues`:
  limbwise RNS ciphertext addition, subtraction, negation, and scalar multiplication.
* `Cslib.Crypto.RLWE.BGV.rnsRelinDigits`, `Cslib.Crypto.RLWE.BGV.rnsRelinComp`,
  `Cslib.Crypto.RLWE.BGV.rnsRelinResidues`, `Cslib.Crypto.RLWE.BGV.rnsMulRelinResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSModDownCtResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSMulModSwitchResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSDecryptResidues`: native relinearization digits, component
  accumulation, relinearization, relinearized multiplication, prime-dropping modulus switching,
  combined multiply-and-switch, and decryption.

## Main results

* `Cslib.Crypto.RLWE.BGV.rnsCtAddResidues_eq`, `Cslib.Crypto.RLWE.BGV.rnsCtSubResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.rnsCtNegResidues_eq`, `Cslib.Crypto.RLWE.BGV.rnsCtMulConstResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.rnsRelinResidues_eq`, `Cslib.Crypto.RLWE.BGV.rnsMulRelinResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSModDownCtResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSMulModSwitchResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvRNSDecryptResidues_eq_rnsDecrypt`: exact semantic agreement with
  `RNSArithmetic` and `BGV.RNS` (`BGV.rnsDecrypt` is unexposed in
  `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean`, so `bgvRNSDecryptResidues_eq` matches
  its body `BGV.decrypt t 0 ⟨0, ...⟩` unconditionally for all `k, d, t : ℕ`, and
  `bgvRNSDecryptResidues_eq_rnsDecrypt` bridges directly to `BGV.rnsDecrypt` whenever
  `t ≠ 1 → 2 * |valMinAbs| < B.Q`).
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsCtAddResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsCtSubResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsCtNegResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsCtMulConstResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsRelinResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_rnsMulRelinResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvRNSModDownCtResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvRNSMulModSwitchResidues`,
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

/-! ### 1. Framed Binary Residue Encodings and Canonical Projections -/

/-- Framed binary encoding of an RNS ciphertext pair `(mask, body)` of residue tables. -/
abbrev encRNSCtResidues : (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encProd encPolyVecResidues encPolyVecResidues

/-- Framed binary encoding of a length-`k` RNS relinearization key table `rlk[i][j]`. -/
abbrev encRNSRelinKeyResidues : List (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encList encRNSCtResidues

/-- Canonical `[limb][coeff]` residue-list projection of an `RNSBasis`-indexed polynomial. -/
@[expose] def rnsPolyResidues {k d : ℕ} (B : RNSBasis k)
    (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : List (List ℕ) :=
  List.ofFn fun i => polyResidues (f i).coeffs

/-- Canonical `(mask, body)` residue-table projection of an RNS ciphertext. -/
@[expose] def rnsCtResidues {k d : ℕ} (B : RNSBasis k)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolyResidues B fun i => (rct i).mask, rnsPolyResidues B fun i => (rct i).body)

/-- Canonical residue-table projection of an RNS relinearization key. -/
@[expose] def rnsRelinKeyResidues {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) : List (List (List ℕ) × List (List ℕ)) :=
  List.ofFn fun i => rnsCtResidues B (rlk i)

/-! ### 2. Native Limbwise RNS Ciphertext Arithmetic -/

/-- Native limbwise RNS polynomial subtraction reusing `Cslib.Crypto.subResidues`. -/
@[expose] def rnsPolySubResidues (qs : List ℕ) (a b : List (List ℕ)) : List (List ℕ) :=
  (qs.zip (a.zip b)).map fun (q, a_i, b_i) => subResidues q a_i b_i

/-- Native limbwise RNS polynomial negation modulo each modulus in `qs`. -/
@[expose] def rnsPolyNegResidues (qs : List ℕ) (a : List (List ℕ)) : List (List ℕ) :=
  (qs.zip a).map fun pair => pair.2.map fun x => (pair.1 - x % pair.1) % pair.1

/-- Native limbwise RNS polynomial multiplication by a natural scalar `c` reusing
`Cslib.Crypto.scaleResidues`. -/
@[expose] def rnsPolyScaleResidues (qs : List ℕ) (c : ℕ) (a : List (List ℕ)) : List (List ℕ) :=
  (qs.zip a).map fun (q, a_i) => scaleResidues q c a_i

private theorem rnsPolySubResidues_eq {k d : ℕ} (B : RNSBasis k)
    (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolySubResidues (List.ofFn B.q) (rnsPolyResidues B fa) (rnsPolyResidues B fb) =
      rnsPolyResidues B fun i => fa i - fb i := by
  rw [rnsPolySubResidues, rnsPolyResidues, rnsPolyResidues, rnsPolyResidues,
    Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  exact subResidues_polyResidues (fa i).coeffs (fb i).coeffs

private theorem rnsPolyNegResidues_eq {k d : ℕ} (B : RNSBasis k)
    (fa : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolyNegResidues (List.ofFn B.q) (rnsPolyResidues B fa) =
      rnsPolyResidues B fun i => -fa i := by
  rw [rnsPolyNegResidues, rnsPolyResidues, rnsPolyResidues,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [Function.comp_apply, polyResidues, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  simp only [Function.comp_apply, Negacyclic.coeffs_neg, Pi.neg_apply,
    Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.neg_val]
  split_ifs with hz
  · simp [hz]
  · exact Nat.mod_eq_of_lt (Nat.sub_lt (B.q_pos i) (ZMod.val_pos.mpr hz))

private theorem rnsPolyScaleResidues_eq {k d : ℕ} (B : RNSBasis k) (c : ℕ)
    (fa : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolyScaleResidues (List.ofFn B.q) c (rnsPolyResidues B fa) =
      rnsPolyResidues B fun i => (c : ZMod (B.q i)) • fa i := by
  rw [rnsPolyScaleResidues, rnsPolyResidues, rnsPolyResidues,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  exact scaleResidues_polyResidues c (fa i).coeffs

/-- Native limbwise RNS ciphertext addition reusing `RLWE.rnsPolyAddResidues`. -/
@[expose] def rnsCtAddResidues (qs : List ℕ)
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolyAddResidues qs ct₁.1 ct₂.1, rnsPolyAddResidues qs ct₁.2 ct₂.2)

/-- Native limbwise RNS ciphertext subtraction reusing `Cslib.Crypto.subResidues`. -/
@[expose] def rnsCtSubResidues (qs : List ℕ)
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolySubResidues qs ct₁.1 ct₂.1, rnsPolySubResidues qs ct₁.2 ct₂.2)

/-- Native limbwise RNS ciphertext negation modulo each modulus in `qs`. -/
@[expose] def rnsCtNegResidues (qs : List ℕ)
    (ct : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolyNegResidues qs ct.1, rnsPolyNegResidues qs ct.2)

/-- Native limbwise RNS ciphertext multiplication by a natural scalar `c` reusing
`Cslib.Crypto.scaleResidues`. -/
@[expose] def rnsCtMulConstResidues (qs : List ℕ) (c : ℕ)
    (ct : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolyScaleResidues qs c ct.1, rnsPolyScaleResidues qs c ct.2)

/-- `rnsCtAddResidues` computes exact limbwise ciphertext addition `rct₁ + rct₂`. -/
theorem rnsCtAddResidues_eq {k d : ℕ} (B : RNSBasis k)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsCtAddResidues (List.ofFn B.q) (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B (rct₁ + rct₂) :=
  Prod.ext (rnsPolyAddResidues_eq B _ _) (rnsPolyAddResidues_eq B _ _)

/-- `rnsCtSubResidues` computes exact limbwise ciphertext subtraction `rct₁ - rct₂`. -/
theorem rnsCtSubResidues_eq {k d : ℕ} (B : RNSBasis k)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsCtSubResidues (List.ofFn B.q) (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B (rct₁ - rct₂) :=
  Prod.ext (rnsPolySubResidues_eq B _ _) (rnsPolySubResidues_eq B _ _)

/-- `rnsCtNegResidues` computes exact limbwise ciphertext negation `-rct`. -/
theorem rnsCtNegResidues_eq {k d : ℕ} (B : RNSBasis k)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsCtNegResidues (List.ofFn B.q) (rnsCtResidues B rct) = rnsCtResidues B (-rct) :=
  Prod.ext (rnsPolyNegResidues_eq B _) (rnsPolyNegResidues_eq B _)

/-- `rnsCtMulConstResidues` computes exact limbwise scalar multiplication by
`(c : ZMod (B.q i))`. -/
theorem rnsCtMulConstResidues_eq {k d : ℕ} (B : RNSBasis k) (c : ℕ)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsCtMulConstResidues (List.ofFn B.q) c (rnsCtResidues B rct) =
      rnsCtResidues B (fun i => (c : ZMod (B.q i)) • rct i) :=
  Prod.ext (rnsPolyScaleResidues_eq B c _) (rnsPolyScaleResidues_eq B c _)

/-! ### 3. Native Relinearization, Modulus Switching, and Decryption -/

/-- Centered CRT digit polynomials extracted from limb table `c2` over RNS moduli `qs`. -/
@[expose] def rnsRelinDigits (d : ℕ) (qs : List ℕ) (c2 : List (List ℕ)) : List (List ℤ) :=
  let Q := qs.prod
  (qs.zip c2).map fun pair =>
    let q := pair.1
    let inv := BinaryGcd.modInv (Q / q) q
    (List.range d).map fun r => valMinAbsResidue q (pair.2.getD r 0 * inv % q)

/-- Accumulates `base + ∑ i, u_i * polys_i` limbwise modulo each modulus in `qs`. -/
@[expose] def rnsRelinComp (d : ℕ) (qs : List ℕ) (u : List (List ℤ))
    (polys : List (List (List ℕ))) (base : List (List ℕ)) : List (List ℕ) :=
  (List.range qs.length).map fun j =>
    let q := qs.getD j 0
    let b_j := base.getD j []
    let prods := (u.zip polys).map fun pair =>
      let u_red := pair.1.map fun z => (z % (q : ℤ)).toNat
      negacyclicMulResidues d q u_red (pair.2.getD j [])
    (List.range d).map fun r =>
      (b_j.getD r 0 + (prods.map fun p => p.getD r 0).sum) % q

private theorem rnsRelinDigits_eq {k d : ℕ} (B : RNSBasis k)
    (c2 : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsRelinDigits d (List.ofFn B.q) (rnsPolyResidues B c2) =
      List.ofFn fun i : Fin k => List.ofFn fun r : Fin d =>
        rnsCoeffCentered B (fun l => (c2 l).coeffs r) i := by
  rw [rnsRelinDigits, rnsPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hcof : (List.ofFn B.q).prod / B.q i = B.cofactorNat i := by
    rw [List.prod_ofFn]
    change B.Q / B.q i = B.cofactorNat i
    rw [← B.q_mul_cofactorNat i, Nat.mul_div_right _ (B.q_pos i)]
  have hinv : BinaryGcd.modInv (B.cofactorNat i) (B.q i) = (B.invZMod i).val := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (B.q_pos i) (B.coprime_cofactorNat i)]
    rfl
  rw [Function.comp_apply, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  simp only [hcof, hinv, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt,
    dite_true, Option.getD_some, ← ZMod.val_mul, valMinAbsResidue_val, rnsCoeffCentered]

private theorem rnsRelinComp_eq {k d : ℕ} (B : RNSBasis k)
    (u : Fin k → Negacyclic ℤ d)
    (polys : Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)
    (base : ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d) :
    rnsRelinComp d (List.ofFn B.q)
        (List.ofFn fun i => List.ofFn (u i).coeffs)
        (List.ofFn fun i => rnsPolyResidues B (polys i))
        (rnsPolyResidues B base) =
      rnsPolyResidues B fun j => base j + ∑ i : Fin k, castPoly (u i) * polys i j := by
  rw [rnsRelinComp, rnsPolyResidues, List.length_ofFn, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
  have hprods :
      (((List.ofFn fun i => List.ofFn (u i).coeffs).zip
        (List.ofFn fun i => rnsPolyResidues B (polys i))).map fun pair =>
          let u_red := pair.1.map fun z => (z % (B.q j : ℤ)).toNat
          negacyclicMulResidues d (B.q j) u_red (pair.2.getD j.val [])) =
        List.ofFn fun i : Fin k => polyResidues (castPoly (u i) * polys i j).coeffs := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    have hred : (List.ofFn (u i).coeffs).map (fun z => (z % (B.q j : ℤ)).toNat) =
        polyResidues (castPoly (q := B.q j) (u i)).coeffs := by
      rw [List.map_ofFn, polyResidues]
      refine congrArg List.ofFn <| funext fun r => ?_
      rw [Function.comp_apply, ← ZMod.val_intCast, Int.toNat_natCast]
      rfl
    simpa only [Function.comp_apply, hred, rnsPolyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some, polyResidues,
      Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (B.q_pos j) (castPoly (u i)).coeffs (polys i j).coeffs
  simp only [rnsPolyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some, Fin.eta] at hprods ⊢
  rw [hprods]
  simp only [polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  have hsum : (((List.ofFn fun i : Fin k =>
      (List.ofFn fun c : Fin d => ((castPoly (u i) * polys i j).coeffs c).val)[r.val]?.getD 0).sum :
        ℕ) : ZMod (B.q j)) = (∑ i : Fin k, castPoly (u i) * polys i j).coeffs r := by
    rw [List.sum_ofFn, Nat.cast_sum, Negacyclic.coeffs_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [r.isLt]
  have hbase : (((List.ofFn fun c : Fin d => ((base j).coeffs c).val)[r.val]?.getD 0 : ℕ) :
      ZMod (B.q j)) = (base j).coeffs r := by
    simp [r.isLt]
  rw [List.map_ofFn, ← ZMod.val_natCast, Nat.cast_add, hbase]
  change (((base j).coeffs r +
    (((List.ofFn fun i : Fin k =>
      (List.ofFn fun c : Fin d =>
        ((castPoly (u i) * polys i j).coeffs c).val)[r.val]?.getD 0).sum : ℕ) :
        ZMod (B.q j))).val) = _
  rw [hsum, Negacyclic.coeffs_add, Pi.add_apply]

/-- Native pure-RNS relinearization realizing `RLWE.rnsRelin` directly on residue tables. -/
@[expose] def rnsRelinResidues (d : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (c0 c1 c2 : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let u := rnsRelinDigits d qs c2
  (rnsRelinComp d qs u (rlk.map Prod.fst) (rnsPolyNegResidues qs c1),
    rnsRelinComp d qs u (rlk.map Prod.snd) c0)

/-- Native pure-RNS ciphertext multiplication and relinearization realizing `RLWE.rnsMulRelin`. -/
@[expose] def rnsMulRelinResidues (d : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let c0 := rnsPolyMulResidues d qs ct₁.2 ct₂.2
  let c1 := rnsPolyNegResidues qs
    (rnsPolyAddResidues qs
      (rnsPolyMulResidues d qs ct₁.1 ct₂.2) (rnsPolyMulResidues d qs ct₂.1 ct₁.2))
  let c2 := rnsPolyMulResidues d qs ct₁.1 ct₂.1
  rnsRelinResidues d qs rlk c0 c1 c2

/-- Native pure-RNS prime-dropping BGV modulus switch realizing `RLWE.bgvRNSModDownCt`, dropping
the last modulus in `qs` by reusing `RLWE.bgvRNSModDownPolyResidues`. -/
@[expose] def bgvRNSModDownCtResidues (qs : List ℕ) (t : ℕ)
    (rct : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let qsInit := qs.take (qs.length - 1)
  let qLast := qs.getD (qs.length - 1) 0
  (bgvRNSModDownPolyResidues qsInit (rct.1.take (qs.length - 1)) t qLast
      (rct.1.getD (qs.length - 1) []),
    bgvRNSModDownPolyResidues qsInit (rct.2.take (qs.length - 1)) t qLast
      (rct.2.getD (qs.length - 1) []))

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

/-- `rnsRelinResidues` computes exact residue tables of `RLWE.rnsRelin`. -/
theorem rnsRelinResidues_eq {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) :
    rnsRelinResidues d (List.ofFn B.q) (rnsRelinKeyResidues B rlk)
        (rnsPolyResidues B fun j => (qct j).c0)
        (rnsPolyResidues B fun j => (qct j).c1)
        (rnsPolyResidues B fun j => (qct j).c2) =
      rnsCtResidues B (rnsRelin B rlk qct) := by
  dsimp only [rnsRelinResidues, rnsRelinKeyResidues, rnsRelin]
  have hu := rnsRelinDigits_eq B fun i => (qct i).c2
  have hfst : (List.ofFn fun i => rnsCtResidues B (rlk i)).map Prod.fst =
      List.ofFn fun i => rnsPolyResidues B fun j => (rlk i j).mask := by
    rw [List.map_ofFn]
    rfl
  have hsnd : (List.ofFn fun i => rnsCtResidues B (rlk i)).map Prod.snd =
      List.ofFn fun i => rnsPolyResidues B fun j => (rlk i j).body := by
    rw [List.map_ofFn]
    rfl
  rw [hu, hfst, hsnd, rnsPolyNegResidues_eq]
  exact Prod.ext
    (rnsRelinComp_eq B (fun i => Negacyclic.ofCoeffs fun r =>
        rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i)
      (fun i j => (rlk i j).mask) (fun j => -(qct j).c1))
    (rnsRelinComp_eq B (fun i => Negacyclic.ofCoeffs fun r =>
        rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i)
      (fun i j => (rlk i j).body) (fun j => (qct j).c0))

/-- `rnsMulRelinResidues` computes exact residue tables of `RLWE.rnsMulRelin`. -/
theorem rnsMulRelinResidues_eq {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsMulRelinResidues d (List.ofFn B.q) (rnsRelinKeyResidues B rlk)
        (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B (rnsMulRelin B rlk rct₁ rct₂) := by
  dsimp only [rnsMulRelinResidues, rnsMulRelin, rnsCtResidues]
  have hmul (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
      rnsPolyMulResidues d (List.ofFn B.q) (rnsPolyResidues B fa) (rnsPolyResidues B fb) =
        rnsPolyResidues B fun i => fa i * fb i :=
    rnsPolyMulResidues_eq B fa fb
  have hadd (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
      rnsPolyAddResidues (List.ofFn B.q) (rnsPolyResidues B fa) (rnsPolyResidues B fb) =
        rnsPolyResidues B fun i => fa i + fb i :=
    rnsPolyAddResidues_eq B fa fb
  rw [hmul, hmul, hmul, hmul, hadd, rnsPolyNegResidues_eq]
  exact rnsRelinResidues_eq B rlk fun i => tensorMul (rct₁ i) (rct₂ i)

private theorem bgvRNSModDownPolyResidues_eq_guarded {k d t : ℕ} (B : RNSBasis (k + 1))
    (hcop_t : d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k)))
    (r : ∀ i : Fin k, Negacyclic (ZMod (B.init.q i)) d)
    (c_last : Negacyclic (ZMod (B.q (Fin.last k))) d) :
    bgvRNSModDownPolyResidues (List.ofFn B.init.q) (List.ofFn fun i => polyResidues (r i).coeffs)
        t (B.q (Fin.last k)) (polyResidues c_last.coeffs) =
      List.ofFn fun i =>
        polyResidues (bgvRNSModDownPoly B.init t (B.q (Fin.last k)) r c_last i).coeffs := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [bgvRNSModDownPolyResidues, polyResidues, List.ofFn_zero, List.zip_nil_right,
      List.map_nil, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun _ => rfl)
  by_cases hdvd : B.init.Q ∣ t
  · simp only [bgvRNSModDownPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
      bgvRNSModDownPoly, bgvRNSModDown, polyResidues, Function.comp_def]
    refine congrArg List.ofFn <| funext fun i => ?_
    have : NeZero (B.init.q i) := ⟨B.init.q_ne_zero i⟩
    have hq_dvd_t : B.init.q i ∣ t := (B.init.q_dvd_Q i).trans hdvd
    have ht_zero : (t : ZMod (B.init.q i)) = 0 := (ZMod.natCast_eq_zero_iff t _).mpr hq_dvd_t
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.mpr hq_dvd_t
    have hcop_i : Nat.Coprime (B.q (Fin.last k)) (B.init.q i) :=
      (B.coprime_init_Q_last.coprime_dvd_left (B.init.q_dvd_Q i)).symm
    have hinv_i : BinaryGcd.modInv (B.q (Fin.last k)) (B.init.q i) =
        ((B.q (Fin.last k) : ZMod (B.init.q i))⁻¹).val :=
      BinaryGcd.modInv_eq_zmod_inv_val (B.init.q_pos i) hcop_i
    refine congrArg List.ofFn <| funext fun j => ?_
    rw [ht_zero, zero_mul, add_zero, hinv_i, hm, mul_assoc, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt _)),
      Int.toNat_natCast, ← ZMod.val_mul]
  exact bgvRNSModDownPolyResidues_eq B.init B.coprime_init_Q_last (hcop_t hd0 hdvd) r c_last

/-- `bgvRNSModDownCtResidues` computes exact residue tables of `RLWE.bgvRNSModDownCt` whenever
`d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k))` (covering `k = 0`, `d = 0`, `t = 0`,
and all `B.init.Q ∣ t` unconditionally). -/
theorem bgvRNSModDownCtResidues_eq {k d t : ℕ} (B : RNSBasis (k + 1))
    (hcop_t : d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k)))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    bgvRNSModDownCtResidues (List.ofFn B.q) t (rnsCtResidues B rct) =
      rnsCtResidues B.init (bgvRNSModDownCt B t rct) := by
  have htake : ∀ {α : Type} (f : Fin (k + 1) → α),
      (List.ofFn f).take k = List.ofFn fun i : Fin k => f i.castSucc := fun f =>
    List.ext_getElem (by simp) fun i hi _ => by
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      rfl
  have hlast : ∀ {α : Type} (f : Fin (k + 1) → α) (fb : α),
      (List.ofFn f).getD k fb = f (Fin.last k) := fun f fb => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.lt_add_one, dite_true,
      Option.getD_some]
    rfl
  unfold bgvRNSModDownCtResidues bgvRNSModDownCt rnsCtResidues
  simp only [rnsPolyResidues, List.length_ofFn, Nat.add_sub_cancel, htake, hlast]
  exact Prod.ext
    (bgvRNSModDownPolyResidues_eq_guarded B hcop_t
      (fun i => (rct i.castSucc).mask) (rct (Fin.last k)).mask)
    (bgvRNSModDownPolyResidues_eq_guarded B hcop_t
      (fun i => (rct i.castSucc).body) (rct (Fin.last k)).body)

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

/-- `bgvRNSDecryptResidues` computes `polyResidues` of the CRT-lifted `BGV.decrypt` output (the
unexposed body of `BGV.rnsDecrypt`) for all `k, d, t : ℕ` (including `k = 0`, `d = 0`, `t = 0`,
and `t = 1`). -/
theorem bgvRNSDecryptResidues_eq {k d t : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bgvRNSDecryptResidues d t (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      polyResidues
        (decrypt t 0 ⟨0, (rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)⟩).coeffs := by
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
  rw [hph, rnsDecodePoly_eq, hQ, polyResidues, polyResidues, List.map_ofFn]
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

/-- `bgvRNSDecryptResidues` agrees with `polyResidues (BGV.rnsDecrypt t B s rct).coeffs` whenever
`t ≠ 1` implies each CRT-lifted phase coefficient satisfies `2 * |valMinAbs| < B.Q` (holding
unconditionally for `t = 1`, every odd `B.Q`, `k = 0`, and `d = 0`, since `BGV.rnsDecrypt` is
unexposed in `CslibFrontier/Crypto/Computational/RLWE/BGV/RNS.lean` and bridged via
`BGV.rnsDecrypt_correct`). -/
theorem bgvRNSDecryptResidues_eq_rnsDecrypt {k d t : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i))
    (hbd : t ≠ 1 → ∀ r : Fin d,
      2 * (((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)).coeffs r).valMinAbs.natAbs <
        B.Q) :
    bgvRNSDecryptResidues d t (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      polyResidues (rnsDecrypt t B s rct).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [bgvRNSDecryptResidues_eq]
    congr 1
    exact congrArg Negacyclic.coeffs (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
  let p := (rnsPolyEquiv B d).symm fun i => (rct i).phase (s i)
  have hph : ∀ i, (rct i).phase (s i) = castPoly (centerLiftPoly p) := fun i => by
    have : NeZero B.Q := ⟨B.Q_ne_zero⟩
    have hp := congrArg (fun f => f i) ((rnsPolyEquiv B d).apply_symm_apply fun j =>
      (rct j).phase (s j))
    dsimp only at hp
    rw [← hp]
    apply Negacyclic.ext
    funext r
    change (rnsPolyEquiv B d p i).coeffs r = _
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
    simpa only [rnsPolyEquiv_coeffs, rnsRingEquiv_apply, map_intCast] using
      congrArg (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) (ZMod.coe_valMinAbs (p.coeffs r)).symm
  have hQ_pos : 0 < B.Q := B.Q_pos
  have hdec : rnsDecrypt t B s rct = castPoly (q := t) (centerLiftPoly p) :=
    rnsDecrypt_correct B s rct (centerLiftPoly p) (castPoly (q := t) (centerLiftPoly p))
      (B_v := (B.Q - 1) / 2) hph rfl (fun r => by
        have h := hbd ht1 r
        change 2 * (p.coeffs r).valMinAbs.natAbs < B.Q at h
        rw [coeffs_centerLiftPoly, Int.abs_eq_natAbs]
        omega) (by omega)
  rw [bgvRNSDecryptResidues_eq, hdec]
  congr 1
  simp [decrypt, Ciphertext.phase, p]

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem computableInPolyTime_rnsPolyNegResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {a : α → List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolyNegResidues (qs x) (a x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolyNegResidues]

/-- `rnsCtAddResidues` is computable in uniform polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsCtAddResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsCtAddResidues (qs x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  realize_ppt [rnsCtAddResidues]

/-- `rnsCtSubResidues` is computable in uniform polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsCtSubResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsCtSubResidues (qs x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  realize_ppt [rnsCtSubResidues, rnsPolySubResidues]

/-- `rnsCtNegResidues` is computable in uniform polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsCtNegResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {ct : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsCtNegResidues (qs x) (ct x))
      enc encRNSCtResidues := by
  realize_ppt [rnsCtNegResidues, rnsPolyNegResidues]

/-- `rnsCtMulConstResidues` is computable in uniform polynomial time with binary moduli, scalar,
and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsCtMulConstResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {c : α → ℕ} {ct : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hc : ComputableInPolyTime c enc encNat)
    (hct : ComputableInPolyTime ct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsCtMulConstResidues (qs x) (c x) (ct x))
      enc encRNSCtResidues := by
  realize_ppt [rnsCtMulConstResidues, rnsPolyScaleResidues]

private theorem computableInPolyTime_rnsRelinDigits {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {c2 : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hc2 : ComputableInPolyTime c2 enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsRelinDigits (d x) (qs x) (c2 x))
      enc (encList (encList encIntBin)) := by
  realize_ppt [rnsRelinDigits]

private theorem computableInPolyTime_rnsRelinComp {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {u : α → List (List ℤ)}
    {polys : α → List (List (List ℕ))} {base : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hu : ComputableInPolyTime u enc (encList (encList encIntBin)))
    (hpolys : ComputableInPolyTime polys enc (encList encPolyVecResidues))
    (hbase : ComputableInPolyTime base enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsRelinComp (d x) (qs x) (u x) (polys x) (base x))
      enc encPolyVecResidues := by
  have hprods : ComputableInPolyTime
      (fun x : α × ℕ =>
        let q := (qs x.1).getD x.2 0
        ((u x.1).zip (polys x.1)).map fun pair =>
          negacyclicMulResidues (d x.1) q
            (pair.1.map fun z => (z % (q : ℤ)).toNat) (pair.2.getD x.2 []))
      (encProd enc encUnary) encPolyVecResidues := by
    realize_ppt
  have hcoeff : ComputableInPolyTime
      (fun y : ((α × ℕ) × List (List ℕ)) × ℕ =>
        let q := (qs y.1.1.1).getD y.1.1.2 0
        let b_j := (base y.1.1.1).getD y.1.1.2 []
        (b_j.getD y.2 0 + (y.1.2.map fun p => p.getD y.2 0).sum) % q)
      (encProd (encProd (encProd enc encUnary) encPolyVecResidues) encUnary) encNat := by
    realize_ppt
  have hrow : ComputableInPolyTime
      (fun x : (α × ℕ) × List (List ℕ) =>
        let q := (qs x.1.1).getD x.1.2 0
        let b_j := (base x.1.1).getD x.1.2 []
        (List.range (d x.1.1)).map fun r =>
          (b_j.getD r 0 + (x.2.map fun p => p.getD r 0).sum) % q)
      (encProd (encProd enc encUnary) encPolyVecResidues) (encList encNat) :=
    ComputableInPolyTime.mapWith hcoeff ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hd.comp
        ((ComputableInPolyTime.fst enc encUnary).comp
          (ComputableInPolyTime.fst (encProd enc encUnary) encPolyVecResidues))))
  have hlimb := hrow.comp (ComputableInPolyTime.id'.prod hprods)
  exact ComputableInPolyTime.mapWith hlimb ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' hqs))

/-- `rnsRelinResidues` is computable in uniform polynomial time with unary `d` and binary moduli
and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))}
    {c0 c1 c2 : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (hc0 : ComputableInPolyTime c0 enc encPolyVecResidues)
    (hc1 : ComputableInPolyTime c1 enc encPolyVecResidues)
    (hc2 : ComputableInPolyTime c2 enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsRelinResidues (d x) (qs x) (rlk x) (c0 x) (c1 x) (c2 x))
      enc encRNSCtResidues := by
  have hu := computableInPolyTime_rnsRelinDigits hd hqs hc2
  have hfst : ComputableInPolyTime (fun x => (rlk x).map Prod.fst) enc
      (encList encPolyVecResidues) := by realize_ppt
  have hsnd : ComputableInPolyTime (fun x => (rlk x).map Prod.snd) enc
      (encList encPolyVecResidues) := by realize_ppt
  exact (computableInPolyTime_rnsRelinComp hd hqs hu hfst
      (computableInPolyTime_rnsPolyNegResidues hqs hc1)).prod
    (computableInPolyTime_rnsRelinComp hd hqs hu hsnd hc0)

/-- `rnsMulRelinResidues` is computable in uniform polynomial time with unary `d` and binary moduli
and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsMulRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsMulRelinResidues (d x) (qs x) (rlk x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  have hc0 : ComputableInPolyTime (fun x => rnsPolyMulResidues (d x) (qs x) (ct₁ x).2 (ct₂ x).2)
      enc encPolyVecResidues := by realize_ppt
  have hsum : ComputableInPolyTime
      (fun x => rnsPolyAddResidues (qs x)
        (rnsPolyMulResidues (d x) (qs x) (ct₁ x).1 (ct₂ x).2)
        (rnsPolyMulResidues (d x) (qs x) (ct₂ x).1 (ct₁ x).2))
      enc encPolyVecResidues := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x => rnsPolyMulResidues (d x) (qs x) (ct₁ x).1 (ct₂ x).1)
      enc encPolyVecResidues := by realize_ppt
  exact computableInPolyTime_rnsRelinResidues hd hqs hrlk hc0
    (computableInPolyTime_rnsPolyNegResidues hqs hsum) hc2

/-- `bgvRNSModDownCtResidues` is computable in uniform polynomial time with binary moduli,
plaintext modulus `t`, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvRNSModDownCtResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {t : α → ℕ} {rct : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => bgvRNSModDownCtResidues (qs x) (t x) (rct x))
      enc encRNSCtResidues := by
  realize_ppt [bgvRNSModDownCtResidues]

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
    (ComputableInPolyTime.valMinAbsResidue hQ (ComputableInPolyTime.snd enc encNat))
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

/-! ### 5. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `RNSBasis 2` (`[17, 19]`, `Q = 323`), `d = 2`, `t = 5`, nonzero secret
-- `s = ![1, -1]`, nonzero masks/messages/error exercising add, sub, neg, mulConst, mulRelin,
-- modDown, mulModSwitch, and decryption.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by
          fin_cases i <;> decide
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
    rnsCtAddResidues qs c1 c2 = rnsCtResidues B (rct₁ + rct₂) ∧
      rnsCtSubResidues qs c1 c2 = rnsCtResidues B (rct₁ - rct₂) ∧
      rnsCtNegResidues qs c1 = rnsCtResidues B (-rct₁) ∧
      rnsCtMulConstResidues qs 3 c1 = rnsCtResidues B (fun i => (3 : ZMod (B.q i)) • rct₁ i) ∧
      rnsMulRelinResidues 2 qs rlkr c1 c2 = rnsCtResidues B (rnsMulRelin B rlk rct₁ rct₂) ∧
      bgvRNSModDownCtResidues qs 5 c1 = rnsCtResidues B.init (bgvRNSModDownCt B 5 rct₁) ∧
      bgvRNSMulModSwitchResidues 2 5 qs rlkr c1 c2 =
        rnsCtResidues B.init (rnsMulModSwitch 5 B rlk rct₁ rct₂) ∧
      bgvRNSDecryptResidues 2 5 qs sr c1 = polyResidues m₁.coeffs := by
  intro B s m₁ m₂ rct₁ rct₂ rlk qs sr c1 c2 rlkr
  have he1 : ∀ r : Fin 2, |(1 : Negacyclic ℤ 2).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> simp
  have hdec : rnsDecrypt 5 B (fun _ => castPoly s) rct₁ = m₁ :=
    rnsDecrypt_rnsEncrypt B (fun _ => castPoly s) _ 1 m₁ he1 (by decide)
  refine ⟨rnsCtAddResidues_eq B rct₁ rct₂, rnsCtSubResidues_eq B rct₁ rct₂,
    rnsCtNegResidues_eq B rct₁, rnsCtMulConstResidues_eq B 3 rct₁,
    rnsMulRelinResidues_eq B rlk rct₁ rct₂,
    bgvRNSModDownCtResidues_eq B (fun _ _ => by decide) rct₁,
    bgvRNSMulModSwitchResidues_eq B (fun _ _ => by decide) rlk rct₁ rct₂, ?_⟩
  rw [bgvRNSDecryptResidues_eq_rnsDecrypt B _ rct₁ (fun _ r => by
      have : NeZero B.Q := ⟨B.Q_ne_zero⟩
      have := ZMod.natAbs_valMinAbs_le
        (((rnsPolyEquiv B 2).symm fun i => (rct₁ i).phase (castPoly s)).coeffs r)
      have hodd : B.Q = 323 := by decide
      omega), hdec]

-- W2: closed concrete evaluation on `[17, 19]` (`d = 2, t = 5`) plus boundary cases
-- (`d = 0`, `k = 0`, `t = 0`, `t = 1`).
private example :
    let B0 : RNSBasis 0 :=
      { q := Fin.elim0, hq := fun i => i.elim0, hcop := fun i => i.elim0 }
    let B1 : RNSBasis 1 :=
      { q := ![17]
        hq := fun i => by
          fin_cases i
          decide
        hcop := fun i j h => by
          fin_cases i
          fin_cases j
          exact absurd rfl h }
    rnsCtAddResidues [17, 19] ([[3, 4], [1, 2]], [[10, 15], [18, 5]])
        ([[15, 2], [18, 17]], [[9, 4], [3, 16]]) =
      ([[1, 6], [0, 0]], [[2, 2], [2, 2]]) ∧
      bgvRNSDecryptResidues 2 5 [17, 19] [[1, 16], [1, 18]]
        ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) = [1, 2] ∧
      bgvRNSDecryptResidues 0 5 [17, 19] [[], []] ([[], []], [[], []]) = [] ∧
      bgvRNSDecryptResidues 2 5 [] [] ([], []) = [0, 0] ∧
      bgvRNSDecryptResidues 2 0 [17] [[0, 0]] ([[0, 0]], [[16, 0]]) = [1, 0] ∧
      bgvRNSMulModSwitchResidues 2 1 (List.ofFn B1.q)
          (rnsRelinKeyResidues (d := 2) B1 (fun _ _ => ⟨0, 0⟩))
          (rnsCtResidues (d := 2) B1 fun _ => ⟨0, 0⟩)
          (rnsCtResidues (d := 2) B1 fun _ => ⟨0, 0⟩) =
        rnsCtResidues (d := 2) B1.init (rnsMulModSwitch (d := 2) 1 B1 (fun _ _ => ⟨0, 0⟩)
          (fun _ => ⟨0, 0⟩) (fun _ => ⟨0, 0⟩)) ∧
      rnsCtAddResidues (List.ofFn B0.q) (rnsCtResidues (d := 2) B0 (fun i => i.elim0))
          (rnsCtResidues (d := 2) B0 (fun i => i.elim0)) =
        rnsCtResidues (d := 2) B0 (fun i => i.elim0) := by
  intro B0 B1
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
    rw [h, hph, hsymm B2 m]
    decide
  have hdec0 : bgvRNSDecryptResidues 2 0 [17] [[0, 0]] ([[0, 0]], [[16, 0]]) = [1, 0] := by
    let s : ∀ i : Fin 1, Negacyclic (ZMod (B1.q i)) 2 := fun _ => 0
    let rct : ∀ i : Fin 1, Ciphertext 2 (B1.q i) :=
      fun _ => ⟨0, Negacyclic.ofCoeffs ![16, 0]⟩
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
    rw [h, hph, hsymm B1 m]
    decide
  exact ⟨by decide, hdec1, by decide, by decide, hdec0,
    bgvRNSMulModSwitchResidues_eq B1 (fun _ _ => by decide) _ _ _,
    rnsCtAddResidues_eq B0 (fun i => i.elim0) (fun i => i.elim0)⟩

end Cslib.Crypto.RLWE.BGV
