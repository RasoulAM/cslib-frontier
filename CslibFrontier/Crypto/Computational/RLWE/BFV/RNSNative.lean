/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.RNS
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.CiphertextNative
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.ScalingNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Pure-RNS BFV

Full-input native residue-table realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for pure-RNS BFV encryption, base extension,
scale-and-round, tensor multiplication, relinearized multiplication, and dyadic decryption,
composing `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/ScalingNative.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/BFV/RNS.lean`:

1. **Encryption and base extension** (`bfvRNSEncryptResidues`, `bfvRNSExtendResidues`): limbwise
   encryption matching `BFV.rnsEncrypt` unconditionally for all `k, d, t : ℕ`, and centered fast
   base extension reusing `RLWE.fastBconvCenteredResidues` matching `BFV.rnsExtend` whenever
   `d ≠ 0 → k ≠ 0 → p ≠ 0`.
2. **Scale-and-round** (`bfvRNSScaleRoundResidues`): composes `RLWE.hpsComplexScalingModResidues`
   and `RLWE.behzExactBconvSKCenteredResidues`, matching `BFV.rnsScaleRound` under minimal
   degenerate-boundary and divisibility guards (`d = 0`, `k = 0`, `k' = 0`, `B'.q l ∣ t`,
   `m_sk ∣ t`, and `B.Q ∣ B'.Q`).
3. **Tensor multiplication and relinearized multiplication** (`bfvRNSTensorMulResidues`,
   `bfvRNSMulResidues`): reuses `bfvRNSExtendResidues`, `bfvRNSScaleRoundResidues`,
   `RLWE.rnsPolyMulResidues`, `RLWE.rnsPolyAddResidues`, `RLWE.rnsPolyNegResidues`, and
   `RLWE.rnsRelinResidues`, matching `BFV.rnsTensorMul` and `BFV.rnsMul` under the same
   guards.
4. **Dyadic decryption** (`bfvRNSDecryptResidues`): computes limbwise phases and delegates to
   `RLWE.hpsRNSBFVDecryptDyadicResidues`, matching `BFV.rnsDecrypt` unconditionally for all
   `k, d, t, prec : ℕ`.

## Scope

This module supplies native word-level arithmetic and `ComputableInPolyTime` certificates for the
pure-RNS BFV pipeline in `CslibFrontier/Crypto/Computational/RLWE/BFV/RNS.lean`. It makes no new
noise bound, hardness assumption, NTT optimization, or security claim. All moduli, plaintext
modulus `t`, and residues use binary `encNat` (with signed noise `v` and intermediates in
`encIntBin`); only the polynomial degree `d` and dyadic precision `prec` use unary `encUnary`
(matching `RLWE.hpsComplexScalingWResidues`, which constructs `2 ^ prec` explicitly).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvRNSEncryptResidues`: native limbwise pure-RNS BFV encryption.
* `Cslib.Crypto.RLWE.BFV.bfvRNSExtendResidues`: native centered fast base extension of an RNS
  ciphertext.
* `Cslib.Crypto.RLWE.BFV.bfvRNSScaleRoundResidues`: native pure-RNS BFV scale-and-round.
* `Cslib.Crypto.RLWE.BFV.bfvRNSTensorMulResidues`: native pure-RNS BFV tensor multiplication.
* `Cslib.Crypto.RLWE.BFV.bfvRNSMulResidues`: native pure-RNS BFV multiplication with
  relinearization.
* `Cslib.Crypto.RLWE.BFV.bfvRNSDecryptResidues`: native pure-RNS dyadic BFV decryption.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvRNSEncryptResidues_eq`: unconditional agreement with `BFV.rnsEncrypt`.
* `Cslib.Crypto.RLWE.BFV.bfvRNSExtendResidues_eq`: exact agreement with `BFV.rnsExtend` for
  `d ≠ 0 → k ≠ 0 → p ≠ 0`.
* `Cslib.Crypto.RLWE.BFV.bfvRNSScaleRoundResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvRNSTensorMulResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvRNSMulResidues_eq`: exact agreement with `BFV.rnsScaleRound`,
  `BFV.rnsTensorMul`, and `BFV.rnsMul` under guarded coprimality and nonzero-`m_sk` hypotheses.
* `Cslib.Crypto.RLWE.BFV.bfvRNSDecryptResidues_eq`: unconditional agreement with `BFV.rnsDecrypt`.
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSEncryptResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSExtendResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSScaleRoundResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSTensorMulResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSMulResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvRNSDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time certificates.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83–105, Springer, 2019.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Pure-RNS BFV Operations -/

/-- Native pure-RNS BFV encryption realizing `BFV.rnsEncrypt`, scaling message coefficients `m` by
`Δ = qs.prod / t` and adding signed integer noise `v` limbwise modulo each prime in `qs`. -/
@[expose] def bfvRNSEncryptResidues (d t : ℕ) (qs : List ℕ) (s a : List (List ℕ))
    (v : List ℤ) (m : List ℕ) : List (List ℕ) × List (List ℕ) :=
  let Δ := qs.prod / t
  let pt := (List.range d).map fun j => (Δ : ℤ) * (m.getD j 0 : ℤ) + v.getD j 0
  let limbs := (qs.zip (a.zip s)).map fun (q, a_i, s_i) =>
    addResidues q (negacyclicMulResidues d q a_i s_i) (pt.map fun (z : ℤ) => (z % (q : ℤ)).toNat)
  (a, limbs)

/-- Native centered fast base extension of an RNS ciphertext to target modulus `p`, reusing
`RLWE.fastBconvCenteredResidues` coefficientwise on mask and body. -/
@[expose] def bfvRNSExtendResidues (d : ℕ) (qs : List ℕ)
    (rct : List (List ℕ) × List (List ℕ)) (p : ℕ) : List ℕ × List ℕ :=
  let ext (limbs : List (List ℕ)) :=
    (List.range d).map fun j => fastBconvCenteredResidues qs (limbs.map fun l => l.getD j 0) p
  (ext rct.1, ext rct.2)

/-- Native pure-RNS BFV scale-and-round realizing `BFV.rnsScaleRound`, composing
`RLWE.hpsComplexScalingModResidues` into `qs'` and `m_sk` with
`RLWE.behzExactBconvSKCenteredResidues` back to `qs`. -/
@[expose] def bfvRNSScaleRoundResidues (d t prec m_sk : ℕ) (qs qs' : List ℕ)
    (rQ rP : List (List ℕ)) (rsk : List ℕ) : List (List ℕ) :=
  let zP := (List.range d).map fun j =>
    let colQ := rQ.map fun limb => limb.getD j 0
    (qs'.zip rP).map fun (P, limbP) =>
      hpsComplexScalingModResidues t prec qs colQ P (limbP.getD j 0)
  let zsk := (List.range d).map fun j =>
    hpsComplexScalingModResidues t prec qs (rQ.map fun limb => limb.getD j 0) m_sk (rsk.getD j 0)
  qs.map fun q =>
    (List.range d).map fun j =>
      behzExactBconvSKCenteredResidues qs' (zP.getD j []) m_sk (zsk.getD j 0) q

/-- Native pure-RNS BFV tensor multiplication realizing `BFV.rnsTensorMul`, returning the
`(c0, c1, c2)` residue-table triple in basis `qs`. -/
@[expose] def bfvRNSTensorMulResidues (d t prec m_sk : ℕ) (qs qs' : List ℕ)
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) :
    List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  let cross (ms : List ℕ) (a₁ b₁ a₂ b₂ : List (List ℕ)) :=
    rnsPolyNegResidues ms
      (rnsPolyAddResidues ms (rnsPolyMulResidues d ms a₁ b₂) (rnsPolyMulResidues d ms a₂ b₁))
  let e₁P := qs'.map (bfvRNSExtendResidues d qs ct₁)
  let e₂P := qs'.map (bfvRNSExtendResidues d qs ct₂)
  let a₁P := e₁P.map Prod.fst
  let b₁P := e₁P.map Prod.snd
  let a₂P := e₂P.map Prod.fst
  let b₂P := e₂P.map Prod.snd
  let e₁sk := bfvRNSExtendResidues d qs ct₁ m_sk
  let e₂sk := bfvRNSExtendResidues d qs ct₂ m_sk
  (bfvRNSScaleRoundResidues d t prec m_sk qs qs'
      (rnsPolyMulResidues d qs ct₁.2 ct₂.2)
      (rnsPolyMulResidues d qs' b₁P b₂P)
      ((rnsPolyMulResidues d [m_sk] [e₁sk.2] [e₂sk.2]).getD 0 []),
    bfvRNSScaleRoundResidues d t prec m_sk qs qs'
      (cross qs ct₁.1 ct₁.2 ct₂.1 ct₂.2)
      (cross qs' a₁P b₁P a₂P b₂P)
      ((cross [m_sk] [e₁sk.1] [e₁sk.2] [e₂sk.1] [e₂sk.2]).getD 0 []),
    bfvRNSScaleRoundResidues d t prec m_sk qs qs'
      (rnsPolyMulResidues d qs ct₁.1 ct₂.1)
      (rnsPolyMulResidues d qs' a₁P a₂P)
      ((rnsPolyMulResidues d [m_sk] [e₁sk.1] [e₂sk.1]).getD 0 []))

/-- Native pure-RNS BFV multiplication realizing `BFV.rnsMul`, composing
`bfvRNSTensorMulResidues` with `RLWE.rnsRelinResidues`. -/
@[expose] def bfvRNSMulResidues (d t prec m_sk : ℕ) (qs qs' : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let (c0, c1, c2) := bfvRNSTensorMulResidues d t prec m_sk qs qs' ct₁ ct₂
  rnsRelinResidues d qs rlk c0 c1 c2

/-- Native pure-RNS dyadic BFV decryption realizing `BFV.rnsDecrypt`, computing limbwise phases
and delegating to `RLWE.hpsRNSBFVDecryptDyadicResidues`. -/
@[expose] def bfvRNSDecryptResidues (d t prec : ℕ) (qs : List ℕ) (s : List (List ℕ))
    (rct : List (List ℕ) × List (List ℕ)) : List ℕ :=
  let ph := (qs.zip (s.zip (rct.1.zip rct.2))).map fun (q, s_i, a_i, b_i) =>
    subResidues q b_i (negacyclicMulResidues d q a_i s_i)
  hpsRNSBFVDecryptDyadicResidues d t prec qs ph

/-! ### 2. Exact Algebraic Agreement Theorems -/

private theorem negacyclic_tensorMul_single_eq {d p : ℕ} (hp : 0 < p)
    (ct₁ ct₂ : Ciphertext d p) :
    let a₁ := polyResidues ct₁.mask.coeffs
    let b₁ := polyResidues ct₁.body.coeffs
    let a₂ := polyResidues ct₂.mask.coeffs
    let b₂ := polyResidues ct₂.body.coeffs
    rnsPolyMulResidues d [p] [b₁] [b₂] = [polyResidues (RLWE.tensorMul ct₁ ct₂).c0.coeffs] ∧
      rnsPolyNegResidues [p]
          (rnsPolyAddResidues [p] (rnsPolyMulResidues d [p] [a₁] [b₂])
            (rnsPolyMulResidues d [p] [a₂] [b₁])) =
        [polyResidues (RLWE.tensorMul ct₁ ct₂).c1.coeffs] ∧
      rnsPolyMulResidues d [p] [a₁] [a₂] = [polyResidues (RLWE.tensorMul ct₁ ct₂).c2.coeffs] := by
  have : NeZero p := ⟨hp.ne'⟩
  have hmul (f g : Negacyclic (ZMod p) d) :
      negacyclicMulResidues d p (polyResidues f.coeffs) (polyResidues g.coeffs) =
        polyResidues (f * g).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using negacyclicMulResidues_ofFn hp _ _
  have hneg (f : Negacyclic (ZMod p) d) :
      (polyResidues f.coeffs).map (fun x => (p - x % p) % p) = polyResidues (-f).coeffs :=
    (List.map_ofFn ..).trans <| congrArg List.ofFn <| funext fun r => by
      simp only [Function.comp_apply, Negacyclic.coeffs_neg, Pi.neg_apply,
        Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.neg_val]
      split_ifs with hz <;> simp [hz, Nat.mod_eq_of_lt, hp, ZMod.val_pos]
  exact ⟨by simp [rnsPolyMulResidues, RLWE.tensorMul, hmul],
    by simp [rnsPolyMulResidues, rnsPolyAddResidues, rnsPolyNegResidues, RLWE.tensorMul, hmul,
         addResidues_polyResidues, hneg],
    by simp [rnsPolyMulResidues, RLWE.tensorMul, hmul]⟩

/-- `bfvRNSEncryptResidues` agrees unconditionally with `rnsCtResidues B (rnsEncrypt ...)` for
all `k, d, t : ℕ` (including `k = 0`, `d = 0`, `t = 0`, and `t = 1`). -/
theorem bfvRNSEncryptResidues_eq {k d t : ℕ} (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    bfvRNSEncryptResidues d t (List.ofFn B.q) (rnsPolyResidues B s) (rnsPolyResidues B a)
        (List.ofFn v.coeffs) (polyResidues m.coeffs) =
      rnsCtResidues B (rnsEncrypt t B s a v m) := by
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have hpt :
      ((List.range d).map fun j =>
          ((B.Q / t : ℕ) : ℤ) * ((polyResidues m.coeffs).getD j 0 : ℤ) +
            (List.ofFn v.coeffs).getD j 0) =
        List.ofFn ((delta B.Q t : ℤ) • plainLift m + v).coeffs := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    simp only [delta, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, coeffs_plainLift, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some, Fin.eta]
  refine Prod.ext rfl ?_
  dsimp only [bfvRNSEncryptResidues, rnsEncrypt, rnsCtResidues, rnsPolyResidues]
  rw [hQ, hpt, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hmul : negacyclicMulResidues d (B.q i) (polyResidues (a i).coeffs)
      (polyResidues (s i).coeffs) = polyResidues (a i * s i).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (B.q_pos i) (a i).coeffs (s i).coeffs
  have hred :
      ((List.ofFn ((delta B.Q t : ℤ) • plainLift m + v).coeffs).map
          fun (z : ℤ) => (z % (B.q i : ℤ)).toNat) =
        polyResidues (castPoly (q := B.q i) ((delta B.Q t : ℤ) • plainLift m + v)).coeffs := by
    rw [List.map_ofFn, polyResidues]
    refine congrArg List.ofFn <| funext fun r => ?_
    rw [Function.comp_apply, ← ZMod.val_intCast, Int.toNat_natCast]
    rfl
  rw [Function.comp_apply, hmul, hred, addResidues_polyResidues]
  rfl

private theorem rnsPolyResidues_col_eq {k d : ℕ} (B : RNSBasis k)
    (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin d) :
    ((rnsPolyResidues B f).map fun l => l.getD j.val 0) =
      List.ofFn fun i => ((f i).coeffs j).val := by
  rw [rnsPolyResidues, List.map_ofFn]
  exact congrArg List.ofFn <| funext fun i => by
    simp [polyResidues, List.getD_eq_getElem?_getD, j.isLt]

/-- `bfvRNSExtendResidues` computes the canonical mask and body residue lists of `BFV.rnsExtend`
whenever `d ≠ 0 → k ≠ 0 → p ≠ 0` (covering `k = 0`, `d = 0`, and all nonzero `p`). -/
theorem bfvRNSExtendResidues_eq {k d p : ℕ} (B : RNSBasis k) (hp : d ≠ 0 → k ≠ 0 → p ≠ 0)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bfvRNSExtendResidues d (List.ofFn B.q) (rnsCtResidues B rct) p =
      (polyResidues (rnsExtend B rct p).mask.coeffs,
        polyResidues (rnsExtend B rct p).body.coeffs) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bfvRNSExtendResidues, polyResidues]
  by_cases hk0 : k = 0
  · subst hk0
    simp [bfvRNSExtendResidues, rnsCtResidues, rnsPolyResidues, fastBconvCenteredResidues,
      rnsExtend, fastBconvCentered, polyResidues]
  have : NeZero p := ⟨hp hd0 hk0⟩
  have hcomp (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
      ((List.range d).map fun j =>
          fastBconvCenteredResidues (List.ofFn B.q)
            ((rnsPolyResidues B f).map fun l => l.getD j 0) p) =
        polyResidues
          (Negacyclic.ofCoeffs fun j =>
            fastBconvCentered B (fun i => (f i).coeffs j) p).coeffs := by
    rw [polyResidues, List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    rw [rnsPolyResidues_col_eq B f j, fastBconvCenteredResidues_eq]
  exact Prod.ext (hcomp fun i => (rct i).mask) (hcomp fun i => (rct i).body)

private theorem behzExactBconvSKCenteredResidues_eq_of_dvd {k' m_sk p : ℕ} [NeZero p]
    (B' : RNSBasis k') (hdvd : p ∣ B'.Q) (r : ∀ l : Fin k', ZMod (B'.q l))
    (r_sk_val : ℕ) (r_sk : ZMod m_sk) :
    behzExactBconvSKCenteredResidues (List.ofFn B'.q) (List.ofFn fun l => (r l).val)
        m_sk r_sk_val p =
      (behzExactBconvSKCentered B' m_sk r r_sk p).val := by
  have hQ' : (List.ofFn B'.q).prod = B'.Q := by
    rw [List.prod_ofFn]
    rfl
  have hQp : (B'.Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff B'.Q p).mpr hdvd
  obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.mpr hdvd
  dsimp only [behzExactBconvSKCenteredResidues, behzExactBconvSKCentered]
  rw [hQ', fastBconvCenteredResidues_eq, hQp, mul_zero, sub_zero, hq]
  set α : ℤ := valMinAbsResidue m_sk
    ((fastBconvCenteredResidues (List.ofFn B'.q) (List.ofFn fun l => (r l).val) m_sk + m_sk -
      r_sk_val % m_sk) % m_sk * BinaryGcd.modInv B'.Q m_sk % m_sk)
  rw [show ((fastBconvCentered B' r p).val : ℤ) - α * ((p : ℤ) * (q : ℤ)) =
        ((fastBconvCentered B' r p).val : ℤ) + (-(α * q)) * (p : ℤ) by ring,
    Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt _)),
    Int.toNat_natCast]

private theorem bfvRNSScaleRoundResidues_eq_aux {k k' d t prec m_sk : ℕ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : d ≠ 0 → ∀ l : Fin k', ¬ B'.q l ∣ t → Nat.Coprime B.Q (B'.q l))
    (hQsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → ¬ m_sk ∣ t → Nat.Coprime B.Q m_sk)
    (hPsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → Nat.Coprime B'.Q m_sk)
    (hms : d ≠ 0 → ¬ B.Q ∣ B'.Q → m_sk ≠ 0)
    (rQ : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rP : ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d)
    (rsk : Negacyclic (ZMod m_sk) d) (rsk_res : List ℕ)
    (hrsk : ¬ B.Q ∣ B'.Q → rsk_res = polyResidues rsk.coeffs) :
    bfvRNSScaleRoundResidues d t prec m_sk (List.ofFn B.q) (List.ofFn B'.q)
        (rnsPolyResidues B rQ) (rnsPolyResidues B' rP) rsk_res =
      rnsPolyResidues B (rnsScaleRound B B' m_sk t prec rQ rP rsk) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [bfvRNSScaleRoundResidues, rnsPolyResidues, polyResidues, List.range_zero,
      List.map_nil, List.ofFn_zero, List.map_ofFn, Function.comp_def, List.ofFn_const]
  by_cases hk0 : k = 0
  · subst hk0
    simp [bfvRNSScaleRoundResidues, rnsPolyResidues]
  dsimp only [bfvRNSScaleRoundResidues]
  conv_rhs => rw [rnsPolyResidues]
  rw [List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [Function.comp_apply, polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hzP_j : ((List.range d).map fun j' =>
      ((List.ofFn B'.q).zip (rnsPolyResidues B' rP)).map fun x =>
        hpsComplexScalingModResidues t prec (List.ofFn B.q)
          ((rnsPolyResidues B rQ).map fun limb => limb.getD j' 0) x.1 (x.2.getD j' 0)).getD
        j.val [] =
      List.ofFn fun l : Fin k' =>
        ((hpsComplexScalingPolyRNS B B' t prec rQ rP l).coeffs j).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some, rnsPolyResidues_col_eq B rQ j, rnsPolyResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun l => by
      have : NeZero (B'.q l) := ⟨B'.q_ne_zero l⟩
      simp only [Function.comp_apply, polyResidues, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some, Fin.eta]
      exact hpsComplexScalingModResidues_eq B t prec (hQP hd0 l) _ _
  rw [hzP_j]
  by_cases hdiv : B.Q ∣ B'.Q
  · exact behzExactBconvSKCenteredResidues_eq_of_dvd B' ((B.q_dvd_Q i).trans hdiv) _ _ _
  have : NeZero m_sk := ⟨hms hd0 hdiv⟩
  have hzsk_j : ((List.range d).map fun j' =>
      hpsComplexScalingModResidues t prec (List.ofFn B.q)
        ((rnsPolyResidues B rQ).map fun limb => limb.getD j' 0) m_sk (rsk_res.getD j' 0)).getD
        j.val 0 =
      (hpsComplexScalingMod B t prec m_sk (fun i' => (rQ i').coeffs j) (rsk.coeffs j)).val := by
    rw [hrsk hdiv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
      Option.map_some, Option.getD_some, rnsPolyResidues_col_eq B rQ j]
    simpa only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true,
      Option.getD_some, Fin.eta] using
      hpsComplexScalingModResidues_eq B t prec (hQsk hd0 hdiv) _ _
  rw [hzsk_j]
  exact behzExactBconvSKCenteredResidues_eq B' (fun _ => hms hd0 hdiv) (fun _ => hPsk hd0 hdiv) _ _

/-- `bfvRNSScaleRoundResidues` computes exact residue tables of `BFV.rnsScaleRound` under the
degenerate and divisibility guards covering `d = 0`, `k = 0`, `k' = 0`, `B'.q l ∣ t`, `m_sk ∣ t`,
and `B.Q ∣ B'.Q` (even at `m_sk = 0`). -/
theorem bfvRNSScaleRoundResidues_eq {k k' d t prec m_sk : ℕ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : d ≠ 0 → ∀ l : Fin k', ¬ B'.q l ∣ t → Nat.Coprime B.Q (B'.q l))
    (hQsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → ¬ m_sk ∣ t → Nat.Coprime B.Q m_sk)
    (hPsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → Nat.Coprime B'.Q m_sk)
    (hms : d ≠ 0 → ¬ B.Q ∣ B'.Q → m_sk ≠ 0)
    (rQ : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rP : ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d)
    (rsk : Negacyclic (ZMod m_sk) d) :
    bfvRNSScaleRoundResidues d t prec m_sk (List.ofFn B.q) (List.ofFn B'.q)
        (rnsPolyResidues B rQ) (rnsPolyResidues B' rP) (polyResidues rsk.coeffs) =
      rnsPolyResidues B (rnsScaleRound B B' m_sk t prec rQ rP rsk) :=
  bfvRNSScaleRoundResidues_eq_aux B B' hQP hQsk hPsk hms rQ rP rsk _ (fun _ => rfl)

/-- `bfvRNSTensorMulResidues` computes exact `(c0, c1, c2)` residue tables of `BFV.rnsTensorMul`
under the degenerate and divisibility guards covering `d = 0`, `k = 0`, `k' = 0`, `B'.q l ∣ t`,
`m_sk ∣ t`, and `B.Q ∣ B'.Q` (even at `m_sk = 0`). -/
theorem bfvRNSTensorMulResidues_eq {k k' d t prec m_sk : ℕ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : d ≠ 0 → ∀ l : Fin k', ¬ B'.q l ∣ t → Nat.Coprime B.Q (B'.q l))
    (hQsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → ¬ m_sk ∣ t → Nat.Coprime B.Q m_sk)
    (hPsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → Nat.Coprime B'.Q m_sk)
    (hms : d ≠ 0 → ¬ B.Q ∣ B'.Q → m_sk ≠ 0)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    let qct := rnsTensorMul B B' m_sk t prec rct₁ rct₂
    bfvRNSTensorMulResidues d t prec m_sk (List.ofFn B.q) (List.ofFn B'.q)
        (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      (rnsPolyResidues B fun i => (qct i).c0,
        rnsPolyResidues B fun i => (qct i).c1,
        rnsPolyResidues B fun i => (qct i).c2) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [bfvRNSTensorMulResidues, bfvRNSScaleRoundResidues, rnsPolyResidues, polyResidues,
      List.range_zero, List.map_nil, List.ofFn_zero, List.map_ofFn, Function.comp_def,
      List.ofFn_const]
  by_cases hk0 : k = 0
  · subst hk0
    simp [bfvRNSTensorMulResidues, bfvRNSScaleRoundResidues, rnsPolyResidues]
  have hext (f : ∀ i : Fin k, Ciphertext d (B.q i)) :
      ((List.ofFn B'.q).map (bfvRNSExtendResidues d (List.ofFn B.q) (rnsCtResidues B f))).map
          Prod.fst = rnsPolyResidues B' (fun l => (rnsExtend B f (B'.q l)).mask) ∧
      ((List.ofFn B'.q).map (bfvRNSExtendResidues d (List.ofFn B.q) (rnsCtResidues B f))).map
          Prod.snd = rnsPolyResidues B' (fun l => (rnsExtend B f (B'.q l)).body) :=
    ⟨by simp only [List.map_ofFn, rnsPolyResidues, Function.comp_def,
          bfvRNSExtendResidues_eq B (fun _ _ => B'.q_ne_zero _) f],
      by simp only [List.map_ofFn, rnsPolyResidues, Function.comp_def,
          bfvRNSExtendResidues_eq B (fun _ _ => B'.q_ne_zero _) f]⟩
  have ⟨he1a, he1b⟩ := hext rct₁
  have ⟨he2a, he2b⟩ := hext rct₂
  have hneg {m : ℕ} (Bm : RNSBasis m) (f : ∀ i : Fin m, Negacyclic (ZMod (Bm.q i)) d) :
      rnsPolyNegResidues (List.ofFn Bm.q) (List.ofFn fun i => polyResidues (f i).coeffs) =
        List.ofFn fun i => polyResidues (-f i).coeffs := rnsPolyNegResidues_eq Bm f
  have hsr := bfvRNSScaleRoundResidues_eq_aux (prec := prec) B B' hQP hQsk hPsk hms
  dsimp only [bfvRNSTensorMulResidues, rnsTensorMul]
  rw [he1a, he1b, he2a, he2b]
  by_cases hdiv : B.Q ∣ B'.Q
  · simp only [rnsCtResidues, rnsPolyResidues, rnsPolyMulResidues_eq, rnsPolyAddResidues_eq, hneg]
    exact Prod.ext (hsr _ _ _ _ fun h => absurd hdiv h)
      (Prod.ext (hsr _ _ _ _ fun h => absurd hdiv h) (hsr _ _ _ _ fun h => absurd hdiv h))
  have hsk := negacyclic_tensorMul_single_eq (Nat.pos_of_ne_zero (hms hd0 hdiv))
    (rnsExtend B rct₁ m_sk) (rnsExtend B rct₂ m_sk)
  rw [bfvRNSExtendResidues_eq B (fun _ _ => hms hd0 hdiv) rct₁,
    bfvRNSExtendResidues_eq B (fun _ _ => hms hd0 hdiv) rct₂]
  simp only [rnsCtResidues, rnsPolyResidues, rnsPolyMulResidues_eq, rnsPolyAddResidues_eq, hneg,
    hsk.1, hsk.2.1, hsk.2.2, List.getD_cons_zero]
  exact Prod.ext (hsr _ _ _ _ fun _ => rfl)
    (Prod.ext (hsr _ _ _ _ fun _ => rfl) (hsr _ _ _ _ fun _ => rfl))

/-- `bfvRNSMulResidues` computes exact residue tables of `BFV.rnsMul` under the same
degenerate and divisibility guards as `bfvRNSTensorMulResidues_eq`. -/
theorem bfvRNSMulResidues_eq {k k' d t prec m_sk : ℕ}
    (B : RNSBasis k) (B' : RNSBasis k')
    (hQP : d ≠ 0 → ∀ l : Fin k', ¬ B'.q l ∣ t → Nat.Coprime B.Q (B'.q l))
    (hQsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → ¬ m_sk ∣ t → Nat.Coprime B.Q m_sk)
    (hPsk : d ≠ 0 → ¬ B.Q ∣ B'.Q → Nat.Coprime B'.Q m_sk)
    (hms : d ≠ 0 → ¬ B.Q ∣ B'.Q → m_sk ≠ 0)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bfvRNSMulResidues d t prec m_sk (List.ofFn B.q) (List.ofFn B'.q)
        (rnsRelinKeyResidues B rlk) (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B (rnsMul B B' m_sk t prec rlk rct₁ rct₂) := by
  rw [bfvRNSMulResidues, bfvRNSTensorMulResidues_eq B B' hQP hQsk hPsk hms]
  dsimp only
  rw [rnsRelinResidues_eq]
  rfl

/-- `bfvRNSDecryptResidues` agrees unconditionally with `polyResidues (BFV.rnsDecrypt ...).coeffs`
for all `k, d, t, prec : ℕ` (including `k = 0`, `d = 0`, `t = 0`, `t = 1`, and `prec = 0`). -/
theorem bfvRNSDecryptResidues_eq {k d t prec : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    bfvRNSDecryptResidues d t prec (List.ofFn B.q) (rnsPolyResidues B s) (rnsCtResidues B rct) =
      polyResidues (rnsDecrypt B t prec s rct).coeffs := by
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
  dsimp only [bfvRNSDecryptResidues, rnsDecrypt]
  rw [hph, hpsRNSBFVDecryptDyadicResidues_eq]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bfvRNSEncryptResidues` is computable in uniform polynomial time with unary `d` and binary
moduli, plaintext modulus `t`, signed noise `v`, message `m`, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {qs : α → List ℕ} {s a : α → List (List ℕ)}
    {v : α → List ℤ} {m : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hv : ComputableInPolyTime v enc (encList encIntBin))
    (hm : ComputableInPolyTime m enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => bfvRNSEncryptResidues (d x) (t x) (qs x) (s x) (a x) (v x) (m x))
      enc encRNSCtResidues := by
  have hΔ : ComputableInPolyTime (fun x => (qs x).prod / t x) enc encNat :=
    ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.binary_prod.comp hqs).prod ht)
  have hpt_step : ComputableInPolyTime
      (fun p : α × ℕ =>
        (((qs p.1).prod / t p.1 : ℕ) : ℤ) * ((m p.1).getD p.2 0 : ℤ) + (v p.1).getD p.2 0)
      (encProd enc encUnary) encIntBin := by
    have h1 := ComputableInPolyTime.intBin_natCast.comp
      (hΔ.comp (ComputableInPolyTime.fst enc encUnary))
    have h2 := ComputableInPolyTime.intBin_natCast.comp
      (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (m p.1).getD p.2 0)
        (encProd enc encUnary) encNat)
    have h3 : ComputableInPolyTime (fun p : α × ℕ => (v p.1).getD p.2 0)
        (encProd enc encUnary) encIntBin :=
      (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
        ((hv.comp (ComputableInPolyTime.fst enc encUnary)).prod
          (ComputableInPolyTime.snd enc encUnary))
    exact ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_mul' h1 h2) h3
  have hpt : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun j =>
        (((qs x).prod / t x : ℕ) : ℤ) * ((m x).getD j 0 : ℤ) + (v x).getD j 0)
      enc (encList encIntBin) :=
    ComputableInPolyTime.mapWith hpt_step ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hd)
  have hlimb : ComputableInPolyTime
      (fun p : α × (ℕ × List ℕ × List ℕ) =>
        addResidues p.2.1 (negacyclicMulResidues (d p.1) p.2.1 p.2.2.1 p.2.2.2)
          (((List.range (d p.1)).map fun j =>
            (((qs p.1).prod / t p.1 : ℕ) : ℤ) * ((m p.1).getD j 0 : ℤ) + (v p.1).getD j 0).map
            fun (z : ℤ) => (z % (p.2.1 : ℤ)).toNat))
      (encProd enc (encProd encNat (encProd (encList encNat) (encList encNat))))
      (encList encNat) := by
    have hmod : ComputableInPolyTime
        (fun w : (α × (ℕ × List ℕ × List ℕ)) × ℤ => (w.2 % (w.1.2.1 : ℤ)).toNat)
        (encProd (encProd enc (encProd encNat (encProd (encList encNat) (encList encNat))))
          encIntBin) encNat :=
      ComputableInPolyTime.intBin_emodNat'
        (ComputableInPolyTime.snd _ encIntBin)
        (by realize_ppt)
    have hred := ComputableInPolyTime.mapWith hmod ComputableInPolyTime.id'
      (hpt.comp (ComputableInPolyTime.fst _ _))
    have hbase : ComputableInPolyTime
        (fun p : α × (ℕ × List ℕ × List ℕ) =>
          negacyclicMulResidues (d p.1) p.2.1 p.2.2.1 p.2.2.2)
        (encProd enc (encProd encNat (encProd (encList encNat) (encList encNat))))
        (encList encNat) := by realize_ppt
    have hq : ComputableInPolyTime
        (fun p : α × (ℕ × List ℕ × List ℕ) => p.2.1)
        (encProd enc (encProd encNat (encProd (encList encNat) (encList encNat)))) encNat := by
      realize_ppt
    exact ComputableInPolyTime.addResidues hq hbase hred
  have hzip : ComputableInPolyTime (fun x => (qs x).zip ((a x).zip (s x)))
      enc (encList (encProd encNat (encProd (encList encNat) (encList encNat)))) := by realize_ppt
  exact ha.prod (ComputableInPolyTime.mapWith hlimb ComputableInPolyTime.id' hzip)

/-- `bfvRNSExtendResidues` is computable in uniform polynomial time with unary `d` and binary
moduli and residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSExtendResidues {α : Type} {enc : α ↪ List Bool}
    {d p : α → ℕ} {qs : α → List ℕ} {rct : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues)
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun x => bfvRNSExtendResidues (d x) (qs x) (rct x) (p x))
      enc (encProd (encList encNat) (encList encNat)) := by
  realize_ppt [bfvRNSExtendResidues]

/-- `bfvRNSScaleRoundResidues` is computable in uniform polynomial time with unary `d` and `prec`
and binary `t`, `m_sk`, moduli, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSScaleRoundResidues {α : Type} {enc : α ↪ List Bool}
    {d t prec m_sk : α → ℕ} {qs qs' : α → List ℕ} {rQ rP : α → List (List ℕ)}
    {rsk : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hms : ComputableInPolyTime m_sk enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs' : ComputableInPolyTime qs' enc (encList encNat))
    (hrQ : ComputableInPolyTime rQ enc encPolyVecResidues)
    (hrP : ComputableInPolyTime rP enc encPolyVecResidues)
    (hrsk : ComputableInPolyTime rsk enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => bfvRNSScaleRoundResidues (d x) (t x) (prec x) (m_sk x) (qs x) (qs' x)
        (rQ x) (rP x) (rsk x))
      enc encPolyVecResidues := by
  realize_ppt [bfvRNSScaleRoundResidues]

/-- `bfvRNSTensorMulResidues` is computable in uniform polynomial time with unary `d` and `prec`
and binary `t`, `m_sk`, moduli, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSTensorMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t prec m_sk : α → ℕ} {qs qs' : α → List ℕ}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hms : ComputableInPolyTime m_sk enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs' : ComputableInPolyTime qs' enc (encList encNat))
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => bfvRNSTensorMulResidues (d x) (t x) (prec x) (m_sk x) (qs x) (qs' x)
        (ct₁ x) (ct₂ x))
      enc (encProd encPolyVecResidues (encProd encPolyVecResidues encPolyVecResidues)) := by
  realize_ppt [bfvRNSTensorMulResidues]

/-- `bfvRNSMulResidues` is computable in uniform polynomial time with unary `d` and `prec` and
binary `t`, `m_sk`, moduli, relinearization key, and residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t prec m_sk : α → ℕ} {qs qs' : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hms : ComputableInPolyTime m_sk enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs' : ComputableInPolyTime qs' enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => bfvRNSMulResidues (d x) (t x) (prec x) (m_sk x) (qs x) (qs' x)
        (rlk x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  realize_ppt [bfvRNSMulResidues]

/-- `bfvRNSDecryptResidues` is computable in uniform polynomial time with unary `d` and `prec` and
binary `t`, moduli, secret key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvRNSDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t prec : α → ℕ} {qs : α → List ℕ} {s : α → List (List ℕ)}
    {rct : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => bfvRNSDecryptResidues (d x) (t x) (prec x) (qs x) (s x) (rct x))
      enc (encList encNat) := by
  realize_ppt [bfvRNSDecryptResidues]

/-! ### 4. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `B = [17, 19]` (`Q = 323`), `B' = [23, 29]` (`P = 667`), `m_sk = 31`,
-- `t = 5`, `d = 2`, `prec = 5`, nonzero secret `s = ![1, -1]`, nonzero masks/messages/noise
-- exercising all six native pure-RNS BFV operations and recovering `m₁` via
-- `rnsDecrypt_rnsEncrypt`.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let B' : RNSBasis 2 :=
      { q := ![23, 29]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
    let rct₁ := rnsEncrypt 5 B (fun _ => castPoly s) a 1 m₁
    let rct₂ := rnsEncrypt 5 B (fun _ => castPoly s) (fun _ => Negacyclic.ofCoeffs ![5, 2]) 1 m₂
    let rlk := rnsRelinKeyOfErr B (fun _ => castPoly s)
      (fun _ _ => Negacyclic.ofCoeffs ![2, 3]) (fun _ => 1)
    let qs := List.ofFn B.q
    let qs' := List.ofFn B'.q
    let sr := rnsPolyResidues B fun _ => castPoly s
    let c1 := rnsCtResidues B rct₁
    let c2 := rnsCtResidues B rct₂
    let qct := rnsTensorMul B B' 31 5 5 rct₁ rct₂
    bfvRNSEncryptResidues 2 5 qs sr (rnsPolyResidues B a) (List.ofFn (1 : Negacyclic ℤ 2).coeffs)
        (polyResidues m₁.coeffs) = c1 ∧
      bfvRNSExtendResidues 2 qs c1 23 =
        (polyResidues (rnsExtend B rct₁ 23).mask.coeffs,
          polyResidues (rnsExtend B rct₁ 23).body.coeffs) ∧
      bfvRNSScaleRoundResidues 2 5 5 31 qs qs'
          (rnsPolyResidues B fun i => (rct₁ i).body)
          (rnsPolyResidues B' fun l => (rnsExtend B rct₁ (B'.q l)).body)
          (polyResidues (rnsExtend B rct₁ 31).body.coeffs) =
        rnsPolyResidues B (rnsScaleRound B B' 31 5 5
          (fun i => (rct₁ i).body) (fun l => (rnsExtend B rct₁ (B'.q l)).body)
          (rnsExtend B rct₁ 31).body) ∧
      bfvRNSTensorMulResidues 2 5 5 31 qs qs' c1 c2 =
        (rnsPolyResidues B fun i => (qct i).c0,
          rnsPolyResidues B fun i => (qct i).c1,
          rnsPolyResidues B fun i => (qct i).c2) ∧
      bfvRNSMulResidues 2 5 5 31 qs qs' (rnsRelinKeyResidues B rlk) c1 c2 =
        rnsCtResidues B (rnsMul B B' 31 5 5 rlk rct₁ rct₂) ∧
      bfvRNSDecryptResidues 2 5 5 qs sr c1 = polyResidues m₁.coeffs := by
  intro B B' s a m₁ m₂ rct₁ rct₂ rlk qs qs' sr c1 c2 qct
  have hQ : B.Q = 323 := by decide
  have hP : B'.Q = 667 := by decide
  have hQP : Nat.Coprime B.Q B'.Q := by
    rw [hQ, hP]
    decide
  have hQsk : Nat.Coprime B.Q 31 := by
    rw [hQ]
    decide
  have hPsk : Nat.Coprime B'.Q 31 := by
    rw [hP]
    decide
  have hdec : rnsDecrypt B 5 5 (fun _ => castPoly s) rct₁ = m₁ :=
    rnsDecrypt_rnsEncrypt (ε := 3 / 8) (by norm_num) (fun _ => castPoly s) a 1 m₁
      (fun j => by
        rw [hQ, Negacyclic.coeffs_one]
        fin_cases j <;> norm_num)
  exact ⟨bfvRNSEncryptResidues_eq B _ a 1 m₁,
    bfvRNSExtendResidues_eq B (fun _ _ => by decide) rct₁,
    bfvRNSScaleRoundResidues_eq B B' (fun _ l _ => hQP.coprime_dvd_right (B'.q_dvd_Q l))
      (fun _ _ _ => hQsk) (fun _ _ => hPsk) (fun _ _ => by decide) _ _ _,
    bfvRNSTensorMulResidues_eq B B' (fun _ l _ => hQP.coprime_dvd_right (B'.q_dvd_Q l))
      (fun _ _ _ => hQsk) (fun _ _ => hPsk) (fun _ _ => by decide) rct₁ rct₂,
    bfvRNSMulResidues_eq B B' (fun _ l _ => hQP.coprime_dvd_right (B'.q_dvd_Q l))
      (fun _ _ _ => hQsk) (fun _ _ => hPsk) (fun _ _ => by decide) rlk rct₁ rct₂,
    by rw [bfvRNSDecryptResidues_eq, hdec]⟩

-- W2: closed boundary checks (`d = 0`, `k = 0`, `k' = 0`, `t = 0`, `t = 1`, `m_sk = 0`,
-- `prec = 0`, `k = 0` with `p = 0, d = 1`, and `B.Q ∣ B'.Q` with `B'.q 0 ∣ t` and `m_sk = 0`).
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
    let B2 : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let ct0 : ∀ i : Fin 0, Ciphertext 1 (B0.q i) := fun i => i.elim0
    let ct1 : ∀ i : Fin 1, Ciphertext 2 (B1.q i) := fun _ => ⟨0, 0⟩
    let rlk1 : Fin 1 → ∀ j : Fin 1, Ciphertext 2 (B1.q j) := fun _ _ => ⟨0, 0⟩
    let ct2 : ∀ i : Fin 2, Ciphertext 2 (B2.q i) := fun _ => ⟨0, 0⟩
    let rlk2 : Fin 2 → ∀ j : Fin 2, Ciphertext 2 (B2.q j) := fun _ _ => ⟨0, 0⟩
    bfvRNSEncryptResidues 0 5 [17, 19] [[], []] [[], []] [] [] = ([[], []], [[], []]) ∧
      bfvRNSEncryptResidues 2 0 [17] [[0, 0]] [[1, 2]] [3, -1] [4, 2] = ([[1, 2]], [[3, 16]]) ∧
      bfvRNSExtendResidues 0 [17, 19] ([[], []], [[], []]) 0 = ([], []) ∧
      bfvRNSExtendResidues 1 (List.ofFn B0.q) (rnsCtResidues B0 ct0) 0 =
        (polyResidues (rnsExtend B0 ct0 0).mask.coeffs,
          polyResidues (rnsExtend B0 ct0 0).body.coeffs) ∧
      bfvRNSScaleRoundResidues 0 5 4 0 [17, 19] [] [[], []] [] [] = [[], []] ∧
      bfvRNSScaleRoundResidues 2 5 4 0 [] [] [] [] [0, 0] = [] ∧
      bfvRNSMulResidues 2 17 4 0 (List.ofFn B1.q) (List.ofFn B2.q)
          (rnsRelinKeyResidues B1 rlk1) (rnsCtResidues B1 ct1) (rnsCtResidues B1 ct1) =
        rnsCtResidues B1 (rnsMul B1 B2 0 17 4 rlk1 ct1 ct1) ∧
      bfvRNSMulResidues 2 5 4 31 (List.ofFn B2.q) (List.ofFn B0.q)
          (rnsRelinKeyResidues B2 rlk2) (rnsCtResidues B2 ct2) (rnsCtResidues B2 ct2) =
        rnsCtResidues B2 (rnsMul B2 B0 31 5 4 rlk2 ct2 ct2) ∧
      bfvRNSMulResidues 2 0 4 31 (List.ofFn B2.q) (List.ofFn B2.q)
          (rnsRelinKeyResidues B2 rlk2) (rnsCtResidues B2 ct2) (rnsCtResidues B2 ct2) =
        rnsCtResidues B2 (rnsMul B2 B2 31 0 4 rlk2 ct2 ct2) ∧
      bfvRNSDecryptResidues 2 1 4 [17, 19] [[1, 16], [1, 18]]
          ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) = [0, 0] ∧
      bfvRNSDecryptResidues 2 5 0 [17, 19] [[1, 16], [1, 18]]
          ([[3, 4], [3, 4]], [[8, 3], [8, 3]]) = [0, 0] := by
  intro B0 B1 B2 ct0 ct1 rlk1 ct2 rlk2
  have hQsk : Nat.Coprime B2.Q 31 := by decide
  have h12 : B1.Q ∣ B2.Q := by decide
  have hQP12 : ∀ l : Fin 2, ¬ B2.q l ∣ 17 → Nat.Coprime B1.Q (B2.q l) := fun l hl => by
    fin_cases l
    · exact absurd (by decide : B2.q 0 ∣ 17) hl
    · decide
  refine ⟨by decide, by decide, by decide,
    bfvRNSExtendResidues_eq B0 (fun _ hk => absurd rfl hk) ct0, by decide, by decide,
    bfvRNSMulResidues_eq B1 B2 (fun _ => hQP12) (fun _ h => absurd h12 h)
      (fun _ h => absurd h12 h) (fun _ h => absurd h12 h) rlk1 ct1 ct1,
    bfvRNSMulResidues_eq B2 B0 (fun _ l => l.elim0) (fun _ _ _ => hQsk)
      (fun _ _ => by simp [RNSBasis.Q]) (fun _ _ => by decide) rlk2 ct2 ct2,
    bfvRNSMulResidues_eq B2 B2 (fun _ l hl => absurd (dvd_zero _) hl)
      (fun _ _ hm => absurd (dvd_zero _) hm) (fun _ _ => hQsk) (fun _ _ => by decide) rlk2 ct2 ct2,
    by simp [bfvRNSDecryptResidues, hpsRNSBFVDecryptDyadicResidues, List.range_succ, Nat.mod_one],
    by simp [bfvRNSDecryptResidues, hpsRNSBFVDecryptDyadicResidues, hpsComplexScalingWResidues,
         List.range_succ]⟩

end Cslib.Crypto.RLWE.BFV
