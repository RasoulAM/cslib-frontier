/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Scheme-Generic RNS Ciphertexts

Full-input native residue-table realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for scheme-generic pure-RNS polynomial,
ciphertext, relinearization, and prime-dropping modulus-switching operations over `RNSBasis k`,
reusing `CslibFrontier/Crypto/Computational/SIS/Native.lean` and
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean`:

1. **Encodings and canonical projections** (`encRNSCtResidues`, `encRNSRelinKeyResidues`,
   `rnsPolyResidues`, `rnsCtResidues`, `rnsRelinKeyResidues`): framed binary `[limb][coeff]`
   residue representations reusing `Cslib.Crypto.encPolyVecResidues`.
2. **Limbwise polynomial and ciphertext arithmetic** (`rnsPolySubResidues`, `rnsPolyNegResidues`,
   `rnsPolyScaleResidues`, `rnsCtAddResidues`, `rnsCtSubResidues`, `rnsCtNegResidues`,
   `rnsCtMulConstResidues`): componentwise operations keeping all moduli, scalars, and residues in
   binary `encNat` (no degree parameter `d`).
3. **Relinearization, phase extraction, and prime-dropping modulus switching** (`rnsRelinResidues`,
   `rnsMulRelinResidues`, `rnsPhaseResidues`, `rnsPhaseIntResidues`, `bgvRNSModDownCtResidues`):
   centered-CRT relinearization reusing `Cslib.Crypto.negacyclicInnerResidues` and
   `Cslib.Crypto.addResidues`, ciphertext multiplication followed by relinearization, limbwise and
   CRT-lifted centered-integer decryption phase extraction, and prime-dropping BGV-style modulus
   switching reusing `RLWE.bgvRNSModDownPolyResidues` whenever
   `d ≠ 0 → ¬ B.init.Q ∣ t → Nat.Coprime t (B.q (Fin.last k))`.
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli, plaintext modulus `t`, scalar `c`, and residues in binary
   `encNat` (only polynomial degree `d` uses unary `encUnary`), plus closed non-vacuity and
   boundary witnesses.

## Scope

This module supplies scheme-generic native word-level arithmetic and efficiency certificates for
pure-RNS ciphertext operations defined in
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic.lean`, shared across BGV, BFV, and CKKS
RNS instantiations. It makes no security claim, hardness assumption, or NTT optimization claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.encRNSCtResidues`, `Cslib.Crypto.RLWE.encRNSRelinKeyResidues`: framed binary
  residue encodings for RNS ciphertexts and relinearization keys.
* `Cslib.Crypto.RLWE.rnsPolyResidues`, `Cslib.Crypto.RLWE.rnsCtResidues`,
  `Cslib.Crypto.RLWE.rnsRelinKeyResidues`: canonical `[limb][coeff]` projections from
  `RNSBasis`-indexed polynomials, ciphertexts, and relinearization keys.
* `Cslib.Crypto.RLWE.rnsPolySubResidues`, `Cslib.Crypto.RLWE.rnsPolyNegResidues`,
  `Cslib.Crypto.RLWE.rnsPolyScaleResidues`: limbwise RNS polynomial subtraction, negation, and
  natural-scalar multiplication.
* `Cslib.Crypto.RLWE.rnsCtAddResidues`, `Cslib.Crypto.RLWE.rnsCtSubResidues`,
  `Cslib.Crypto.RLWE.rnsCtNegResidues`, `Cslib.Crypto.RLWE.rnsCtMulConstResidues`: limbwise RNS
  ciphertext addition, subtraction, negation, and natural-scalar multiplication.
* `Cslib.Crypto.RLWE.rnsRelinResidues`, `Cslib.Crypto.RLWE.rnsMulRelinResidues`,
  `Cslib.Crypto.RLWE.rnsPhaseResidues`, `Cslib.Crypto.RLWE.rnsPhaseIntResidues`,
  `Cslib.Crypto.RLWE.bgvRNSModDownCtResidues`: native relinearization, relinearized
  multiplication, limbwise and centered-integer phase extraction, and prime-dropping modulus
  switching.

## Main results

* `Cslib.Crypto.RLWE.rnsPolySubResidues_eq`, `Cslib.Crypto.RLWE.rnsPolyNegResidues_eq`,
  `Cslib.Crypto.RLWE.rnsPolyScaleResidues_eq`, `Cslib.Crypto.RLWE.rnsCtAddResidues_eq`,
  `Cslib.Crypto.RLWE.rnsCtSubResidues_eq`, `Cslib.Crypto.RLWE.rnsCtNegResidues_eq`,
  `Cslib.Crypto.RLWE.rnsCtMulConstResidues_eq`, `Cslib.Crypto.RLWE.rnsRelinResidues_eq`,
  `Cslib.Crypto.RLWE.rnsMulRelinResidues_eq`, `Cslib.Crypto.RLWE.rnsPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.rnsPhaseIntResidues_eq`, `Cslib.Crypto.RLWE.bgvRNSModDownCtResidues_eq`:
  exact algebraic agreement with `RNSArithmetic`.
* `Cslib.Crypto.RLWE.computableInPolyTime_rnsPolySubResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPolyNegResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPolyScaleResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsCtAddResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsCtSubResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsCtNegResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsCtMulConstResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsMulRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPhaseResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsPhaseIntResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bgvRNSModDownCtResidues`: uniform `@[fun_prop]`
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

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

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

/-! ### 2. Native Limbwise RNS Polynomial and Ciphertext Arithmetic -/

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

/-- `rnsPolySubResidues` computes exact limbwise polynomial subtraction `fa i - fb i`. -/
theorem rnsPolySubResidues_eq {k d : ℕ} (B : RNSBasis k)
    (fa fb : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsPolySubResidues (List.ofFn B.q) (rnsPolyResidues B fa) (rnsPolyResidues B fb) =
      rnsPolyResidues B fun i => fa i - fb i := by
  rw [rnsPolySubResidues, rnsPolyResidues, rnsPolyResidues, rnsPolyResidues,
    Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  exact subResidues_polyResidues (fa i).coeffs (fb i).coeffs

/-- `rnsPolyNegResidues` computes exact limbwise polynomial negation `-fa i`. -/
theorem rnsPolyNegResidues_eq {k d : ℕ} (B : RNSBasis k)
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

/-- `rnsPolyScaleResidues` computes exact limbwise scalar multiplication by `(c : ZMod (B.q i))`. -/
theorem rnsPolyScaleResidues_eq {k d : ℕ} (B : RNSBasis k) (c : ℕ)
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

/-- Native limbwise RNS ciphertext subtraction reusing `rnsPolySubResidues`. -/
@[expose] def rnsCtSubResidues (qs : List ℕ)
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolySubResidues qs ct₁.1 ct₂.1, rnsPolySubResidues qs ct₁.2 ct₂.2)

/-- Native limbwise RNS ciphertext negation reusing `rnsPolyNegResidues`. -/
@[expose] def rnsCtNegResidues (qs : List ℕ)
    (ct : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (rnsPolyNegResidues qs ct.1, rnsPolyNegResidues qs ct.2)

/-- Native limbwise RNS ciphertext multiplication by a natural scalar `c` reusing
`rnsPolyScaleResidues`. -/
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

/-! ### 3. Native Relinearization and Prime-Dropping Modulus Switching -/

/-- Native pure-RNS relinearization realizing `RLWE.rnsRelin` directly on residue tables, extracting
centered CRT digits and accumulating each limb with `Cslib.Crypto.addResidues` and
`Cslib.Crypto.negacyclicInnerResidues`. -/
@[expose] def rnsRelinResidues (d : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (c0 c1 c2 : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let Q := qs.prod
  let u := (qs.zip c2).map fun pair =>
    let inv := BinaryGcd.modInv (Q / pair.1) pair.1
    (List.range d).map fun r => valMinAbsResidue pair.1 (pair.2.getD r 0 * inv % pair.1)
  let accum (polys : List (List (List ℕ))) (base : List (List ℕ)) :=
    (List.range qs.length).map fun j =>
      let q := qs.getD j 0
      let u_red := u.map fun ui => ui.map fun (z : ℤ) => (z % (q : ℤ)).toNat
      let p_j := polys.map fun pi => pi.getD j []
      addResidues q (base.getD j []) (negacyclicInnerResidues d q u_red p_j)
  (accum (rlk.map Prod.fst) (rnsPolyNegResidues qs c1), accum (rlk.map Prod.snd) c0)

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

/-- Native limbwise RNS decryption phase `b_i - a_i * s_i` modulo each modulus `q` in `qs`. -/
@[expose] def rnsPhaseResidues (d : ℕ) (qs : List ℕ) (s : List (List ℕ))
    (rct : List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  (qs.zip (s.zip (rct.1.zip rct.2))).map fun (q, s_i, a_i, b_i) =>
    subResidues q b_i (negacyclicMulResidues d q a_i s_i)

/-- Native CRT-lifted centered-integer decryption phase over `(-qs.prod / 2, qs.prod / 2]`,
reusing `rnsPhaseResidues`, `RLWE.rnsDecodePoly`, and `Cslib.Crypto.valMinAbsResidue`. -/
@[expose] def rnsPhaseIntResidues (d : ℕ) (qs : List ℕ) (s : List (List ℕ))
    (rct : List (List ℕ) × List (List ℕ)) : List ℤ :=
  let Q := qs.prod
  (rnsDecodePoly d qs (rnsPhaseResidues d qs s rct)).map (valMinAbsResidue Q)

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

private theorem rnsRelinDigits_eq {k d : ℕ} (B : RNSBasis k)
    (c2 : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    ((List.ofFn B.q).zip (rnsPolyResidues B c2)).map (fun pair =>
        let inv := BinaryGcd.modInv ((List.ofFn B.q).prod / pair.1) pair.1
        (List.range d).map fun r => valMinAbsResidue pair.1 (pair.2.getD r 0 * inv % pair.1)) =
      List.ofFn fun i : Fin k => List.ofFn fun r : Fin d =>
        rnsCoeffCentered B (fun l => (c2 l).coeffs r) i := by
  rw [rnsPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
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

private theorem rnsRelinAccum_eq {k d : ℕ} (B : RNSBasis k)
    (u : Fin k → Negacyclic ℤ d)
    (polys : Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)
    (base : ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d) :
    ((List.range (List.ofFn B.q).length).map fun j =>
        let q := (List.ofFn B.q).getD j 0
        let u_red := (List.ofFn fun i => List.ofFn (u i).coeffs).map fun ui =>
          ui.map fun (z : ℤ) => (z % (q : ℤ)).toNat
        let p_j := (List.ofFn fun i => rnsPolyResidues B (polys i)).map fun pi => pi.getD j []
        addResidues q ((rnsPolyResidues B base).getD j [])
          (negacyclicInnerResidues d q u_red p_j)) =
      rnsPolyResidues B fun j => base j + ∑ i : Fin k, castPoly (u i) * polys i j := by
  rw [rnsPolyResidues, List.length_ofFn, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
  have hred : ((List.ofFn fun i => List.ofFn (u i).coeffs).map fun ui =>
      ui.map fun (z : ℤ) => (z % (B.q j : ℤ)).toNat) =
      polyVecResidues fun i => (castPoly (q := B.q j) (u i)).coeffs := by
    rw [polyVecResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    rw [Function.comp_apply, List.map_ofFn, polyResidues]
    refine congrArg List.ofFn <| funext fun r => ?_
    rw [Function.comp_apply, ← ZMod.val_intCast, Int.toNat_natCast]
    rfl
  have hproj : ((List.ofFn fun i => rnsPolyResidues B (polys i)).map fun pi =>
      pi.getD j.val []) = polyVecResidues fun i => (polys i j).coeffs := by
    rw [polyVecResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simp [rnsPolyResidues, List.getD_eq_getElem?_getD, j.isLt]
  simp only [rnsPolyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true,
    Option.getD_some, Fin.eta] at hred hproj ⊢
  rw [hred, hproj, negacyclicInnerResidues_polyVecResidues, addResidues_polyResidues]
  have hinner : innerPoly (fun i => (castPoly (q := B.q j) (u i)).coeffs)
      (fun i => (polys i j).coeffs) =
      (∑ i : Fin k, castPoly (u i) * polys i j).coeffs := by
    have h := congrArg Negacyclic.coeffs
      (Negacyclic.ofCoeffs_innerPoly (fun i => (castPoly (q := B.q j) (u i)).coeffs)
        (fun i => (polys i j).coeffs))
    simpa only [Negacyclic.coeffs_ofCoeffs, dotProduct, Function.comp_apply,
      Negacyclic.ofCoeffs_coeffs] using h
  rw [hinner]
  rfl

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
    (rnsRelinAccum_eq B (fun i => Negacyclic.ofCoeffs fun r =>
        rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i)
      (fun i j => (rlk i j).mask) (fun j => -(qct j).c1))
    (rnsRelinAccum_eq B (fun i => Negacyclic.ofCoeffs fun r =>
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

/-- `rnsPhaseResidues` computes exact limbwise decryption phases `(rct i).phase (s i)`. -/
theorem rnsPhaseResidues_eq {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsPhaseResidues d (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      rnsPolyResidues B fun i => (rct i).phase (s i) := by
  simp only [rnsPhaseResidues, rnsPolyResidues, rnsCtResidues, Cslib.ForMathlib.List.zip_ofFn,
    List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hmul : negacyclicMulResidues d (B.q i) (polyResidues (rct i).mask.coeffs)
      (polyResidues (s i).coeffs) = polyResidues ((rct i).mask * s i).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (B.q_pos i) (rct i).mask.coeffs (s i).coeffs
  rw [Function.comp_apply, hmul, subResidues_polyResidues]
  rfl

/-- `rnsPhaseIntResidues` agrees unconditionally with the centered CRT-lifted integer phase
`centerLiftPoly ((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i))` for all `k, d : ℕ`
(including `k = 0`, `d = 0`, and even-`B.Q` midpoints). -/
theorem rnsPhaseIntResidues_eq {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsPhaseIntResidues d (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      List.ofFn
        (centerLiftPoly ((rnsPolyEquiv B d).symm fun i => (rct i).phase (s i))).coeffs := by
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  dsimp only [rnsPhaseIntResidues]
  rw [rnsPhaseResidues_eq, rnsPolyResidues, rnsDecodePoly_eq, hQ, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]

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
    (bgvRNSModDownPolyResidues_eq B.init B.coprime_init_Q_last hcop_t
      (fun i => (rct i.castSucc).mask) (rct (Fin.last k)).mask)
    (bgvRNSModDownPolyResidues_eq B.init B.coprime_init_Q_last hcop_t
      (fun i => (rct i.castSucc).body) (rct (Fin.last k)).body)

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `rnsPolySubResidues` is computable in uniform polynomial time with binary moduli and
residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsPolySubResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {a b : α → List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hb : ComputableInPolyTime b enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolySubResidues (qs x) (a x) (b x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolySubResidues]

/-- `rnsPolyNegResidues` is computable in uniform polynomial time with binary moduli and
residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsPolyNegResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {a : α → List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (ha : ComputableInPolyTime a enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolyNegResidues (qs x) (a x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolyNegResidues]

/-- `rnsPolyScaleResidues` is computable in uniform polynomial time with binary moduli, scalar,
and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsPolyScaleResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {c : α → ℕ} {a : α → List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hc : ComputableInPolyTime c enc encNat)
    (ha : ComputableInPolyTime a enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => rnsPolyScaleResidues (qs x) (c x) (a x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPolyScaleResidues]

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
  realize_ppt [rnsCtSubResidues]

/-- `rnsCtNegResidues` is computable in uniform polynomial time with binary moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsCtNegResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {ct : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsCtNegResidues (qs x) (ct x))
      enc encRNSCtResidues := by
  realize_ppt [rnsCtNegResidues]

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
  realize_ppt [rnsCtMulConstResidues]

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
  realize_ppt [rnsRelinResidues]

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
  realize_ppt [rnsMulRelinResidues]

/-- `rnsPhaseResidues` is computable in uniform polynomial time with unary `d` and binary moduli
and residues. -/
@[fun_prop]
theorem computableInPolyTime_rnsPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {s : α → List (List ℕ)}
    {rct : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsPhaseResidues (d x) (qs x) (s x) (rct x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPhaseResidues]

/-- `rnsPhaseIntResidues` is computable in uniform polynomial time with unary `d` and binary
moduli and residues, outputting signed binary integers `encList encIntBin`. -/
@[fun_prop]
theorem computableInPolyTime_rnsPhaseIntResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {s : α → List (List ℕ)}
    {rct : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => rnsPhaseIntResidues (d x) (qs x) (s x) (rct x))
      enc (encList encIntBin) := by
  have hph : ComputableInPolyTime
      (fun x => rnsDecodePoly (d x) (qs x) (rnsPhaseResidues (d x) (qs x) (s x) (rct x)))
      enc (encList encNat) := by realize_ppt
  have hQ : ComputableInPolyTime (fun x : α × ℕ => (qs x.1).prod) (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_prod.comp (hqs.comp (ComputableInPolyTime.fst enc encNat))
  have hz : ComputableInPolyTime (fun x : α × ℕ => valMinAbsResidue (qs x.1).prod x.2)
      (encProd enc encNat) encIntBin :=
    ComputableInPolyTime.valMinAbsResidue hQ (ComputableInPolyTime.snd enc encNat)
  exact ComputableInPolyTime.mapWith hz ComputableInPolyTime.id' hph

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

/-! ### 5. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `RNSBasis 2` (`[17, 19]`), `d = 2`, `t = 5`, nonzero polynomials and
-- ciphertexts exercising all scheme-generic RNS polynomial, ciphertext, relinearization, and
-- prime-dropping modulus-switching operations.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let fa : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let fb : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![5, 2]
    let rct₁ : ∀ i : Fin 2, Ciphertext 2 (B.q i) := fun i => ⟨fa i, fb i⟩
    let rct₂ : ∀ i : Fin 2, Ciphertext 2 (B.q i) := fun i => ⟨fb i, fa i⟩
    let rlk : Fin 2 → ∀ j : Fin 2, Ciphertext 2 (B.q j) :=
      fun _ j => ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![1, 4]⟩
    let qs := List.ofFn B.q
    let c1 := rnsCtResidues B rct₁
    let c2 := rnsCtResidues B rct₂
    let rlkr := rnsRelinKeyResidues B rlk
    rnsPolySubResidues qs (rnsPolyResidues B fa) (rnsPolyResidues B fb) =
        rnsPolyResidues B (fun i => fa i - fb i) ∧
      rnsPolyNegResidues qs (rnsPolyResidues B fa) = rnsPolyResidues B (fun i => -fa i) ∧
      rnsPolyScaleResidues qs 3 (rnsPolyResidues B fa) =
        rnsPolyResidues B (fun i => (3 : ZMod (B.q i)) • fa i) ∧
      rnsCtAddResidues qs c1 c2 = rnsCtResidues B (rct₁ + rct₂) ∧
      rnsCtSubResidues qs c1 c2 = rnsCtResidues B (rct₁ - rct₂) ∧
      rnsCtNegResidues qs c1 = rnsCtResidues B (-rct₁) ∧
      rnsCtMulConstResidues qs 3 c1 = rnsCtResidues B (fun i => (3 : ZMod (B.q i)) • rct₁ i) ∧
      rnsMulRelinResidues 2 qs rlkr c1 c2 = rnsCtResidues B (rnsMulRelin B rlk rct₁ rct₂) ∧
      rnsPhaseResidues 2 qs (rnsPolyResidues B fa) c1 =
        rnsPolyResidues B (fun i => (rct₁ i).phase (fa i)) ∧
      rnsPhaseIntResidues 2 qs (rnsPolyResidues B fa) c1 =
        List.ofFn
          (centerLiftPoly ((rnsPolyEquiv B 2).symm fun i => (rct₁ i).phase (fa i))).coeffs ∧
      bgvRNSModDownCtResidues qs 5 c1 = rnsCtResidues B.init (bgvRNSModDownCt B 5 rct₁) ∧
      bgvRNSModDownCtResidues qs 17 c1 = rnsCtResidues B.init (bgvRNSModDownCt B 17 rct₁) := by
  intro B fa fb rct₁ rct₂ rlk qs c1 c2 rlkr
  exact ⟨rnsPolySubResidues_eq B fa fb, rnsPolyNegResidues_eq B fa, rnsPolyScaleResidues_eq B 3 fa,
    rnsCtAddResidues_eq B rct₁ rct₂, rnsCtSubResidues_eq B rct₁ rct₂, rnsCtNegResidues_eq B rct₁,
    rnsCtMulConstResidues_eq B 3 rct₁, rnsMulRelinResidues_eq B rlk rct₁ rct₂,
    rnsPhaseResidues_eq B fa rct₁, rnsPhaseIntResidues_eq B fa rct₁,
    bgvRNSModDownCtResidues_eq B (fun _ _ => by decide) rct₁,
    bgvRNSModDownCtResidues_eq B (fun _ h => absurd (by decide : B.init.Q ∣ 17) h) rct₁⟩

-- W2: closed concrete evaluations and boundary cases (`k = 0`, `d = 0`, `t = 0`).
private example :
    let B0 : RNSBasis 0 :=
      { q := Fin.elim0, hq := fun i => i.elim0, hcop := fun i => i.elim0 }
    rnsCtAddResidues [17, 19] ([[3, 4], [1, 2]], [[10, 15], [18, 5]])
        ([[15, 2], [18, 17]], [[9, 4], [3, 16]]) =
      ([[1, 6], [0, 0]], [[2, 2], [2, 2]]) ∧
      rnsPolySubResidues [17] [[3, 4]] [[5, 2]] = [[15, 2]] ∧
      rnsPolyNegResidues [17] [[0, 3]] = [[0, 14]] ∧
      rnsPolyScaleResidues [17] 3 [[3, 6]] = [[9, 1]] ∧
      rnsPhaseIntResidues 2 [2, 3] [[0, 0], [0, 0]] ([[0, 0], [0, 0]], [[1, 1], [0, 2]]) =
        [3, -1] ∧
      rnsPhaseIntResidues 0 [17, 19] [[], []] ([[], []], [[], []]) = [] ∧
      rnsPhaseIntResidues 2 [] [] ([], []) = [0, 0] ∧
      rnsCtAddResidues (List.ofFn B0.q) (rnsCtResidues (d := 2) B0 (fun i => i.elim0))
          (rnsCtResidues (d := 2) B0 (fun i => i.elim0)) =
        rnsCtResidues (d := 2) B0 (fun i => i.elim0) ∧
      bgvRNSModDownCtResidues [17, 19] 0 ([[], []], [[], []]) = ([[]], [[]]) := by
  intro B0
  have hmid : rnsPhaseIntResidues 2 [2, 3] [[0, 0], [0, 0]]
      ([[0, 0], [0, 0]], [[1, 1], [0, 2]]) = [3, -1] := by
    let Beven : RNSBasis 2 :=
      { q := ![2, 3]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let sEven : ∀ i : Fin 2, Negacyclic (ZMod (Beven.q i)) 2 := fun _ => 0
    let rctEven : ∀ i : Fin 2, Ciphertext 2 (Beven.q i) :=
      fun _ => ⟨0, Negacyclic.ofCoeffs ![3, 5]⟩
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![3, -1]
    have hph (i : Fin 2) : (rctEven i).phase (sEven i) = castPoly (q := Beven.q i) m :=
      Negacyclic.ext <| funext fun r => by fin_cases i <;> fin_cases r <;> decide
    have h := rnsPhaseIntResidues_eq Beven sEven rctEven
    rw [show List.ofFn Beven.q = [2, 3] by decide,
      show rnsPolyResidues Beven sEven = [[0, 0], [0, 0]] by decide,
      show rnsCtResidues Beven rctEven = ([[0, 0], [0, 0]], [[1, 1], [0, 2]]) by decide] at h
    rw [h, rnsPolyEquiv_symm_eq_castPoly Beven _ m hph]
    decide
  exact ⟨by decide, by decide, by decide, by decide, hmid, by decide, by decide,
    rnsCtAddResidues_eq B0 (fun i => i.elim0) (fun i => i.elim0), by decide⟩

end Cslib.Crypto.RLWE
