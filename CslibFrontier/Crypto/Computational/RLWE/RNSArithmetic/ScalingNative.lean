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
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for BEHZ and HPS RNS Scaling

Provides scheme-generic native `ℕ`, `List ℕ`, and `List (List ℕ)` realizations, exact algebraic
agreement theorems, and uniform `@[fun_prop]` `ComputableInPolyTime` certificates for the
exact Shenoy–Kumaresan base conversion and Halevi–Polyakov–Shoup dyadic scaling primitives in
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic.lean`:

1. **Dyadic scaling quotient** (`hpsComplexScalingWResidues`): computes the nonnegative rounded
   quotient `w = ⌊(t / 2^prec) · ∑ i, ⌊2^prec · c_i / q_i⌋⌉` directly from RNS basis `qs` and
   residues `xs`, matching `hpsComplexScalingW` unconditionally for all `k, t, prec : ℕ`.
2. **Centered Shenoy–Kumaresan exact base conversion** (`behzExactBconvSKCenteredResidues`):
   reuses `fastBconvCenteredResidues`, `valMinAbsResidue`, and `BinaryGcd.modInv` to realize
   `behzExactBconvSKCentered` for all nonzero `p` with `¬ p ∣ B.Q → m_sk ≠ 0` and
   `¬ p ∣ B.Q → Nat.Coprime B.Q m_sk`.
3. **Pure-RNS complex scaling `Q → P`** (`hpsComplexScalingModResidues`): reuses
   `hpsComplexScalingWResidues` and `BinaryGcd.modInv` to realize `hpsComplexScalingMod` for all
   nonzero `P` with `¬ P ∣ t → Nat.Coprime B.Q P`.
4. **Pure-RNS dyadic BFV decryption** (`hpsRNSBFVDecryptDyadicResidues`): applies
   `hpsComplexScalingWResidues` coefficientwise and reduces modulo `t`, realizing
   `hpsRNSBFVDecryptDyadic` unconditionally for all `k, d, t, prec : ℕ`.

## Scope

This module supplies scheme-generic native word-level arithmetic and `ComputableInPolyTime`
certificates for BEHZ and HPS RNS scaling operations; it makes no new hardness assumption, noise
bound, or security claim. All moduli, plaintext modulus `t`, and residues use binary `encNat`
(with signed intermediates in `encIntBin`); the polynomial degree `d` uses unary `encUnary` for
polynomial-length iteration, and the dyadic precision `prec` uses unary `encUnary` because
`hpsComplexScalingWResidues` constructs `2 ^ prec` explicitly as a binary integer.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.hpsComplexScalingWResidues`: native unsigned dyadic scaling quotient `w`.
* `Cslib.Crypto.RLWE.behzExactBconvSKCenteredResidues`: native centered Shenoy–Kumaresan exact
  base conversion.
* `Cslib.Crypto.RLWE.hpsComplexScalingModResidues`: native pure-RNS complex scaling `Q → P`.
* `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadicResidues`: native pure-RNS dyadic BFV decryption from
  limbwise phase residue tables.

## Main results

* `Cslib.Crypto.RLWE.hpsComplexScalingWResidues_eq`: unconditional agreement with
  `hpsComplexScalingW`.
* `Cslib.Crypto.RLWE.behzExactBconvSKCenteredResidues_eq_of_dvd`: exact agreement with
  `behzExactBconvSKCentered` whenever `p ∣ B.Q`, for all `m_sk : ℕ` (including `m_sk = 0`),
  and arbitrary `r_sk_val : ℕ`.
* `Cslib.Crypto.RLWE.behzExactBconvSKCenteredResidues_eq`: exact agreement with
  `behzExactBconvSKCentered` for nonzero `p` with `¬ p ∣ B.Q → m_sk ≠ 0` and
  `¬ p ∣ B.Q → Nat.Coprime B.Q m_sk`.
* `Cslib.Crypto.RLWE.hpsComplexScalingModResidues_eq`: exact agreement with
  `hpsComplexScalingMod` for nonzero `P` with `¬ P ∣ t → Nat.Coprime B.Q P`.
* `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadicResidues_eq`: unconditional agreement with
  `hpsRNSBFVDecryptDyadic` for all `k, d, t, prec : ℕ`.
* `Cslib.Crypto.RLWE.computableInPolyTime_hpsComplexScalingWResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_behzExactBconvSKCenteredResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_hpsComplexScalingModResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_hpsRNSBFVDecryptDyadicResidues`: uniform `@[fun_prop]`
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

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

private theorem rns_unsigned_coeff_eq {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (i : Fin k) :
    (r i).val * BinaryGcd.modInv ((List.ofFn B.q).prod / B.q i) (B.q i) % B.q i =
      (r i * B.invZMod i).val := by
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hcof : (List.ofFn B.q).prod / B.q i = B.cofactorNat i := by
    rw [List.prod_ofFn]
    change B.Q / B.q i = B.cofactorNat i
    rw [← B.q_mul_cofactorNat i, Nat.mul_div_right _ (B.q_pos i)]
  have hinv : BinaryGcd.modInv (B.cofactorNat i) (B.q i) = (B.invZMod i).val := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (B.q_pos i) (B.coprime_cofactorNat i)]
    rfl
  rw [hcof, hinv, ZMod.val_mul]

private theorem rns_dyadic_sum_eq {k : ℕ} (B : RNSBasis k) (prec : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) :
    ((((List.ofFn B.q).zip (List.ofFn fun i => (r i).val)).map fun pair =>
        let q := pair.1
        let c := pair.2 * BinaryGcd.modInv ((List.ofFn B.q).prod / q) q % q
        2 ^ prec * c / q).sum : ℤ) =
      dyadicSumNumerator prec fun i =>
        (rnsCoeffUnsignedOfRes B r i : ℚ) / (B.qInt i : ℚ) := by
  rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, List.sum_ofFn, Nat.cast_sum,
    dyadicSumNumerator]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_apply, rnsCoeffUnsignedOfRes, RNSBasis.qInt]
  rw [rns_unsigned_coeff_eq B r i]
  have hrat : (2 : ℚ) ^ prec * ((((r i * B.invZMod i).val : ℤ) : ℚ) / ((B.q i : ℤ) : ℚ)) =
      (((2 ^ prec * (r i * B.invZMod i).val : ℕ) : ℤ) : ℚ) / ((B.q i : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hrat, Rat.floor_intCast_div_natCast]
  exact_mod_cast (Int.natCast_ediv (2 ^ prec * (r i * B.invZMod i).val) (B.q i)).symm

private theorem round_mul_div_two_pow (t prec N : ℕ) :
    round ((t : ℚ) * ((N : ℚ) / (2 : ℚ) ^ prec)) =
      (((2 * t * N + 2 ^ prec) / (2 * 2 ^ prec) : ℕ) : ℤ) := by
  have hD : 0 < 2 ^ prec := Nat.two_pow_pos prec
  have h := ZMod.round_scale_eq_div hD t (N : ℤ)
  rw [show (t : ℚ) * ((N : ℚ) / (2 : ℚ) ^ prec) = (t : ℚ) / (2 ^ prec : ℕ) * (N : ℤ) by
    push_cast
    ring, h]
  have hcast :
      (2 * (t : ℤ) * (N : ℤ) + (2 ^ prec : ℕ)) / (2 * (2 ^ prec : ℕ)) =
        (((2 * t * N + 2 ^ prec) / (2 * 2 ^ prec) : ℕ) : ℤ) := by
    exact_mod_cast rfl
  exact hcast

/-! ## Section 1: Native BEHZ and HPS RNS Scaling Primitives -/

/-- Native unsigned dyadic scaling quotient
`w = round((t / 2^prec) * ∑ i, ⌊2^prec * c_i / q_i⌋)` computed directly from RNS basis `qs` and
residues `xs`, constructing `2 ^ prec` explicitly as a binary integer. -/
@[expose] def hpsComplexScalingWResidues (t prec : ℕ) (qs xs : List ℕ) : ℕ :=
  let Q := qs.prod
  let D := 2 ^ prec
  let N := ((qs.zip xs).map fun pair =>
    let q := pair.1
    let c := pair.2 * BinaryGcd.modInv (Q / q) q % q
    D * c / q).sum
  (2 * t * N + D) / (2 * D)

/-- Native centered Shenoy–Kumaresan exact base conversion realizing `behzExactBconvSKCentered`,
reusing `fastBconvCenteredResidues`, `valMinAbsResidue`, and `BinaryGcd.modInv`. -/
@[expose] def behzExactBconvSKCenteredResidues (qs xs : List ℕ) (m_sk r_sk p : ℕ) : ℕ :=
  let Q := qs.prod
  let diff := (fastBconvCenteredResidues qs xs m_sk + m_sk - r_sk % m_sk) % m_sk
  let α_hat := valMinAbsResidue m_sk (diff * BinaryGcd.modInv Q m_sk % m_sk)
  let b := (fastBconvCenteredResidues qs xs p : ℤ)
  ((b - α_hat * (Q : ℤ)) % (p : ℤ)).toNat

/-- Native pure-RNS HPS '19 complex scaling `Q → P` realizing `hpsComplexScalingMod`, reusing
`hpsComplexScalingWResidues` and `BinaryGcd.modInv`. -/
@[expose] def hpsComplexScalingModResidues (t prec : ℕ) (qs xs : List ℕ) (P y_P : ℕ) : ℕ :=
  let Q := qs.prod
  let w := hpsComplexScalingWResidues t prec qs xs
  let s := ((qs.zip xs).map fun pair =>
    let q := pair.1
    let c := pair.2 * BinaryGcd.modInv (Q / q) q % q
    (c % P) * BinaryGcd.modInv q P % P).sum % P
  let term1 := (y_P % P) * BinaryGcd.modInv Q P % P
  let diff := (term1 + P - s) % P
  (w + t * diff) % P

/-- Native pure-RNS dyadic BFV decryption realizing `hpsRNSBFVDecryptDyadic`, applying
`hpsComplexScalingWResidues` coefficientwise to the limbwise phase table and reducing modulo `t`. -/
@[expose] def hpsRNSBFVDecryptDyadicResidues (d t prec : ℕ) (qs : List ℕ)
    (phase : List (List ℕ)) : List ℕ :=
  (List.range d).map fun j =>
    hpsComplexScalingWResidues t prec qs (phase.map fun limb => limb.getD j 0) % t

/-! ## Section 2: Exact Algebraic Agreement Theorems -/

/-- `hpsComplexScalingWResidues` agrees unconditionally with `hpsComplexScalingW` for all
`k, t, prec : ℕ` (including `k = 0`, `t = 0`, `t = 1`, and `prec = 0`). -/
theorem hpsComplexScalingWResidues_eq {k : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) :
    (hpsComplexScalingWResidues t prec (List.ofFn B.q) (List.ofFn fun i => (r i).val) : ℤ) =
      hpsComplexScalingW B t prec (rnsCoeffUnsignedOfRes B r) := by
  dsimp only [hpsComplexScalingWResidues, hpsComplexScalingW]
  rw [← rns_dyadic_sum_eq B prec r, Int.cast_natCast, round_mul_div_two_pow]

/-- `behzExactBconvSKCenteredResidues` computes `(behzExactBconvSKCentered B m_sk r r_sk p).val`
whenever `p ∣ B.Q`, for all `m_sk : ℕ` (including `m_sk = 0`), and arbitrary `r_sk_val : ℕ`
and `r_sk : ZMod m_sk`. -/
theorem behzExactBconvSKCenteredResidues_eq_of_dvd {k m_sk p : ℕ}
    (B : RNSBasis k) (hdvd : p ∣ B.Q) (r : ∀ i : Fin k, ZMod (B.q i))
    (r_sk_val : ℕ) (r_sk : ZMod m_sk) :
    behzExactBconvSKCenteredResidues (List.ofFn B.q) (List.ofFn fun i => (r i).val)
        m_sk r_sk_val p =
      (behzExactBconvSKCentered B m_sk r r_sk p).val := by
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero B.Q_ne_zero hdvd⟩
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have hQp : (B.Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff B.Q p).mpr hdvd
  obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.mpr hdvd
  dsimp only [behzExactBconvSKCenteredResidues, behzExactBconvSKCentered]
  rw [hQ, fastBconvCenteredResidues_eq, hQp, mul_zero, sub_zero, hq]
  set α : ℤ := valMinAbsResidue m_sk
    ((fastBconvCenteredResidues (List.ofFn B.q) (List.ofFn fun i => (r i).val) m_sk + m_sk -
      r_sk_val % m_sk) % m_sk * BinaryGcd.modInv B.Q m_sk % m_sk)
  rw [show ((fastBconvCentered B r p).val : ℤ) - α * ((p : ℤ) * (q : ℤ)) =
        ((fastBconvCentered B r p).val : ℤ) + (-(α * q)) * (p : ℤ) by ring,
    Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt _)),
    Int.toNat_natCast]

/-- `behzExactBconvSKCenteredResidues` computes `(behzExactBconvSKCentered B m_sk r r_sk p).val`
for all nonzero `p` with `¬ p ∣ B.Q → m_sk ≠ 0` and `¬ p ∣ B.Q → Nat.Coprime B.Q m_sk`
(covering `k = 0`, `p = 1`, and all `p ∣ B.Q` even at `m_sk = 0`). -/
theorem behzExactBconvSKCenteredResidues_eq {k m_sk p : ℕ} [NeZero p]
    (B : RNSBasis k) (hms : ¬ p ∣ B.Q → m_sk ≠ 0)
    (hcop : ¬ p ∣ B.Q → Nat.Coprime B.Q m_sk)
    (r : ∀ i : Fin k, ZMod (B.q i)) (r_sk : ZMod m_sk) :
    behzExactBconvSKCenteredResidues (List.ofFn B.q) (List.ofFn fun i => (r i).val)
        m_sk r_sk.val p =
      (behzExactBconvSKCentered B m_sk r r_sk p).val := by
  by_cases hdvd : p ∣ B.Q
  · exact behzExactBconvSKCenteredResidues_eq_of_dvd B hdvd r r_sk.val r_sk
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have : NeZero m_sk := ⟨hms hdvd⟩
  have hm : 0 < m_sk := NeZero.pos m_sk
  have hsub : ((fastBconvCentered B r m_sk).val + m_sk - r_sk.val % m_sk) % m_sk =
      (fastBconvCentered B r m_sk - r_sk).val := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt r_sk), ← ZMod.val_sub_eq_mod]
  have hα :
      valMinAbsResidue m_sk
          ((((fastBconvCentered B r m_sk).val + m_sk - r_sk.val % m_sk) % m_sk) *
            BinaryGcd.modInv B.Q m_sk % m_sk) =
        ((fastBconvCentered B r m_sk - r_sk) * (B.Q : ZMod m_sk)⁻¹).valMinAbs := by
    rw [hsub, BinaryGcd.modInv_eq_zmod_inv_val hm (hcop hdvd), ← ZMod.val_mul, valMinAbsResidue_val]
  dsimp only [behzExactBconvSKCenteredResidues, behzExactBconvSKCentered]
  rw [hQ, fastBconvCenteredResidues_eq, fastBconvCenteredResidues_eq, hα, ← ZMod.val_intCast,
    Int.toNat_natCast]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul]

/-- `hpsComplexScalingModResidues` computes `(hpsComplexScalingMod B t prec P r_Q y_P).val` for
every nonzero target modulus `P` with `¬ P ∣ t → Nat.Coprime B.Q P` (covering `k = 0`, `t = 0`,
`P ∣ t`, `prec = 0`, and `P = 1`). -/
theorem hpsComplexScalingModResidues_eq {k P : ℕ} [NeZero P] (B : RNSBasis k) (t prec : ℕ)
    (hcop : ¬ P ∣ t → Nat.Coprime B.Q P) (r_Q : ∀ i : Fin k, ZMod (B.q i)) (y_P : ZMod P) :
    hpsComplexScalingModResidues t prec (List.ofFn B.q) (List.ofFn fun i => (r_Q i).val)
        P y_P.val =
      (hpsComplexScalingMod B t prec P r_Q y_P).val := by
  by_cases hPt : P ∣ t
  · obtain ⟨m, hm⟩ := hPt
    have htP : (t : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff t P).mpr ⟨m, hm⟩
    have hw := hpsComplexScalingWResidues_eq B t prec r_Q
    dsimp only [hpsComplexScalingModResidues, hpsComplexScalingMod]
    rw [htP, zero_mul, add_zero, ← hw, Int.cast_natCast, ZMod.val_natCast, hm, mul_assoc,
      Nat.add_mul_mod_self_left]
  have hP : 0 < P := NeZero.pos P
  have hcopP : Nat.Coprime B.Q P := hcop hPt
  have hQ : (List.ofFn B.q).prod = B.Q := by
    rw [List.prod_ofFn]
    rfl
  have hs :
      (((List.ofFn B.q).zip (List.ofFn fun i => (r_Q i).val)).map fun pair =>
          let q := pair.1
          let c := pair.2 * BinaryGcd.modInv ((List.ofFn B.q).prod / q) q % q
          (c % P) * BinaryGcd.modInv q P % P).sum % P =
        (∑ i : Fin k, (rnsCoeffUnsignedOfRes B r_Q i : ZMod P) * (B.q i : ZMod P)⁻¹).val := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, List.sum_ofFn, ← ZMod.val_natCast,
      Nat.cast_sum]
    refine congrArg ZMod.val (Finset.sum_congr rfl fun i _ => ?_)
    have hci : Nat.Coprime (B.q i) P := hcopP.coprime_dvd_left (B.q_dvd_Q i)
    dsimp only [Function.comp_apply, rnsCoeffUnsignedOfRes]
    rw [rns_unsigned_coeff_eq B r_Q i, BinaryGcd.modInv_eq_zmod_inv_val hP hci,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, Int.cast_natCast]
  have hterm1 : (y_P.val % P) * BinaryGcd.modInv B.Q P % P = (y_P * (B.Q : ZMod P)⁻¹).val := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt y_P), BinaryGcd.modInv_eq_zmod_inv_val hP hcopP, ZMod.val_mul]
  have hw := hpsComplexScalingWResidues_eq B t prec r_Q
  dsimp only [hpsComplexScalingModResidues, hpsComplexScalingMod]
  rw [hs, hQ, hterm1, ← ZMod.val_sub_eq_mod, ← ZMod.val_natCast, ← hw]
  simp

/-- `hpsRNSBFVDecryptDyadicResidues` agrees unconditionally with
`polyResidues (hpsRNSBFVDecryptDyadic B t prec phase_rns).coeffs` for all `k, d, t, prec : ℕ`
(including `k = 0`, `d = 0`, `t = 0`, `t = 1`, and `prec = 0`). -/
theorem hpsRNSBFVDecryptDyadicResidues_eq {k d t prec : ℕ} (B : RNSBasis k)
    (phase_rns : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    hpsRNSBFVDecryptDyadicResidues d t prec (List.ofFn B.q)
        (List.ofFn fun i => polyResidues (phase_rns i).coeffs) =
      polyResidues (hpsRNSBFVDecryptDyadic B t prec phase_rns).coeffs := by
  rw [hpsRNSBFVDecryptDyadicResidues, hpsRNSBFVDecryptDyadic, polyResidues,
    List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hcol :
      ((List.ofFn fun i => polyResidues (phase_rns i).coeffs).map fun limb =>
          limb.getD j.val 0) =
        List.ofFn fun i => ((phase_rns i).coeffs j).val := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simp [polyResidues, List.getD_eq_getElem?_getD, j.isLt]
  dsimp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, hpsSimpleScalingDyadic,
    crtCircleApprox, dyadicCircleApprox]
  set r : ∀ i : Fin k, ZMod (B.q i) := fun i => (phase_rns i).coeffs j
  set D : ℕ := 2 ^ prec
  set N : ℕ := (((List.ofFn B.q).zip (List.ofFn fun i => (r i).val)).map fun pair =>
    let q := pair.1
    let c := pair.2 * BinaryGcd.modInv ((List.ofFn B.q).prod / q) q % q
    D * c / q).sum
  have hD : 0 < D := Nat.two_pow_pos prec
  have hsum := rns_dyadic_sum_eq B prec r
  have hmod : (N : ℤ) % (2 : ℤ) ^ prec = ((N % D : ℕ) : ℤ) := by
    rw [show (2 : ℤ) ^ prec = (D : ℤ) by
          push_cast [D]
          rfl,
      ← Int.natCast_emod]
  have hshift : (2 * t * N + D) / (2 * D) = (2 * t * (N % D) + D) / (2 * D) + t * (N / D) := by
    have hsplit : 2 * t * N + D = (2 * t * (N % D) + D) + (t * (N / D)) * (2 * D) := by
      have hN := Nat.div_add_mod N D
      nlinarith
    rw [hsplit, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * D)]
  have hw : hpsComplexScalingWResidues t prec (List.ofFn B.q) (List.ofFn fun i => (r i).val) =
      (2 * t * N + D) / (2 * D) := rfl
  rw [hcol, hw, ← hsum, hmod, Int.cast_natCast, round_mul_div_two_pow]
  cases t with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    rw [Nat.div_eq_of_lt (by omega : D < 2 * D)]
    rfl
  | succ t =>
    rw [hshift, Nat.add_mul_mod_self_left, ← ZMod.val_natCast, ← Int.cast_natCast]

/-! ## Section 3: Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `hpsComplexScalingWResidues` is computable in uniform polynomial time with unary `prec` and
binary `t`, moduli, and residues. -/
@[fun_prop]
theorem computableInPolyTime_hpsComplexScalingWResidues {α : Type} {enc : α ↪ List Bool}
    {t prec : α → ℕ} {qs xs : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => hpsComplexScalingWResidues (t a) (prec a) (qs a) (xs a))
      enc encNat := by
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ =>
        let Q := (qs p.1).prod
        let D := p.2
        let N := (((qs p.1).zip (xs p.1)).map fun pair =>
          let q := pair.1
          let c := pair.2 * BinaryGcd.modInv (Q / q) q % q
          D * c / q).sum
        (2 * t p.1 * N + D) / (2 * D))
      (encProd enc encNat) encNat := by realize_ppt
  exact hbody.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.binary_two_pow.comp hprec))

/-- `behzExactBconvSKCenteredResidues` is computable in uniform polynomial time with binary moduli,
residues, and target modulus. -/
@[fun_prop]
theorem computableInPolyTime_behzExactBconvSKCenteredResidues {α : Type} {enc : α ↪ List Bool}
    {qs xs : α → List ℕ} {m_sk r_sk p : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hms : ComputableInPolyTime m_sk enc encNat)
    (hrsk : ComputableInPolyTime r_sk enc encNat)
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime
      (fun a => behzExactBconvSKCenteredResidues (qs a) (xs a) (m_sk a) (r_sk a) (p a))
      enc encNat := by
  have hQ : ComputableInPolyTime (fun a => (qs a).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  have hα : ComputableInPolyTime
      (fun a => valMinAbsResidue (m_sk a)
        ((fastBconvCenteredResidues (qs a) (xs a) (m_sk a) + m_sk a - r_sk a % m_sk a) % m_sk a *
          BinaryGcd.modInv (qs a).prod (m_sk a) % m_sk a))
      enc encIntBin := by realize_ppt
  have hb : ComputableInPolyTime (fun a => (fastBconvCenteredResidues (qs a) (xs a) (p a) : ℤ))
      enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (computableInPolyTime_fastBconvCenteredResidues hqs hxs hp)
  have hnum := ComputableInPolyTime.intBin_sub' hb
    (ComputableInPolyTime.intBin_mul' hα (ComputableInPolyTime.intBin_natCast.comp hQ))
  exact ComputableInPolyTime.intBin_emodNat' hnum hp

/-- `hpsComplexScalingModResidues` is computable in uniform polynomial time with unary `prec` and
binary `t`, moduli, and residues. -/
@[fun_prop]
theorem computableInPolyTime_hpsComplexScalingModResidues {α : Type} {enc : α ↪ List Bool}
    {t prec : α → ℕ} {qs xs : α → List ℕ} {P y_P : α → ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hP : ComputableInPolyTime P enc encNat)
    (hyP : ComputableInPolyTime y_P enc encNat) :
    ComputableInPolyTime
      (fun a => hpsComplexScalingModResidues (t a) (prec a) (qs a) (xs a) (P a) (y_P a))
      enc encNat := by
  realize_ppt [hpsComplexScalingModResidues]

/-- `hpsRNSBFVDecryptDyadicResidues` is computable in uniform polynomial time with unary `d` and
`prec` and binary `t`, moduli, and phase residue tables. -/
@[fun_prop]
theorem computableInPolyTime_hpsRNSBFVDecryptDyadicResidues {α : Type} {enc : α ↪ List Bool}
    {d t prec : α → ℕ} {qs : α → List ℕ} {phase : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hprec : ComputableInPolyTime prec enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hphase : ComputableInPolyTime phase enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun a => hpsRNSBFVDecryptDyadicResidues (d a) (t a) (prec a) (qs a) (phase a))
      enc (encList encNat) := by
  realize_ppt [hpsRNSBFVDecryptDyadicResidues]

/-! ## Section 4: Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `RNSBasis 2` (`[17, 19]`, `Q = 323`), `m_sk = 31`, `P = 23`, `p = 29`,
-- `t = 5`, `prec = 4`, `d = 2`, exercising all four BEHZ/HPS native scaling primitives together
-- with exact Shenoy–Kumaresan recovery and complex scaling agreement on nonzero integer `x = -47`.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let x : ℤ := -47
    let r : ∀ i : Fin 2, ZMod (B.q i) := fun i => (x : ZMod (B.q i))
    let ph : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 :=
      fun i => Negacyclic.ofCoeffs ![r i, ((130 : ℤ) : ZMod (B.q i))]
    let qs := List.ofFn B.q
    let xs := List.ofFn fun i => (r i).val
    (hpsComplexScalingWResidues 5 4 qs xs : ℤ) =
        hpsComplexScalingW B 5 4 (rnsCoeffUnsignedOfRes B r) ∧
      behzExactBconvSKCenteredResidues qs xs 31 (x : ZMod 31).val 29 = (x : ZMod 29).val ∧
      hpsComplexScalingModResidues 5 4 qs xs 23 (x : ZMod 23).val =
        (hpsComplexScalingInt B 5 4 x : ZMod 23).val ∧
      hpsRNSBFVDecryptDyadicResidues 2 5 4 qs (List.ofFn fun i => polyResidues (ph i).coeffs) =
        polyResidues (hpsRNSBFVDecryptDyadic B 5 4 ph).coeffs := by
  intro B x r ph qs xs
  have hQ : B.Q = 323 := by decide
  have hQsk : Nat.Coprime B.Q 31 := by
    rw [hQ]
    decide
  have hQP : Nat.Coprime B.Q 23 := by
    rw [hQ]
    decide
  have hxQ : 2 * |x| < (B.Q : ℤ) := by
    rw [hQ]
    decide
  have hsk : behzExactBconvSKCentered B 31 r (x : ZMod 31) 29 = (x : ZMod 29) :=
    behz_exactBconvSK_centered_eq B 31 hQsk (by decide) hxQ 29
  have hcm : hpsComplexScalingMod B 5 4 23 r (x : ZMod 23) =
      (hpsComplexScalingInt B 5 4 x : ZMod 23) :=
    hps_complexScaling_mod_eq B 5 4 23 hQP x
  exact ⟨hpsComplexScalingWResidues_eq B 5 4 r,
    by
      rw [behzExactBconvSKCenteredResidues_eq B (fun _ => by decide) (fun _ => hQsk), hsk],
    by
      rw [hpsComplexScalingModResidues_eq B 5 4 (fun _ => hQP), hcm],
    hpsRNSBFVDecryptDyadicResidues_eq B ph⟩

-- W2: closed boundary checks (`k = 0`, `d = 0`, `t = 0`, `t = 1`, `prec = 0`, `p ∣ B.Q` with
-- `m_sk = 0`, `P ∣ t` with `t ≠ 0` and `¬ Nat.Coprime B.Q P`, and zero-modulus evaluations at
-- `m_sk = 0`, `P = 0`, `p = 0`, `P = 1`).
private example :
    let B0 : RNSBasis 0 :=
      { q := Fin.elim0, hq := fun i => i.elim0, hcop := fun i => i.elim0 }
    let B57 : RNSBasis 2 :=
      { q := ![5, 7]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let r57 : ∀ i : Fin 2, ZMod (B57.q i) := fun i => ((3 : ℤ) : ZMod (B57.q i))
    hpsComplexScalingWResidues 5 4 [] [] = 0 ∧
      hpsComplexScalingWResidues 0 4 [17, 19] [3, 5] = 0 ∧
      hpsComplexScalingWResidues 5 0 [17, 19] [3, 5] = 0 ∧
      hpsRNSBFVDecryptDyadicResidues 0 5 4 [17, 19] [[], []] = [] ∧
      hpsRNSBFVDecryptDyadicResidues 2 0 4 [17, 19] [[3, 4], [5, 6]] = [0, 0] ∧
      hpsRNSBFVDecryptDyadicResidues 2 1 4 [17, 19] [[3, 4], [5, 6]] = [0, 0] ∧
      hpsRNSBFVDecryptDyadicResidues 2 5 0 [17, 19] [[3, 4], [5, 6]] = [0, 0] ∧
      hpsRNSBFVDecryptDyadicResidues 2 5 4 (List.ofFn B0.q) [] = [0, 0] ∧
      behzExactBconvSKCenteredResidues [] [] 31 0 29 = 0 ∧
      behzExactBconvSKCenteredResidues (List.ofFn B57.q) (List.ofFn fun i => (r57 i).val) 0 0 5 =
        (behzExactBconvSKCentered B57 0 r57 0 5).val ∧
      behzExactBconvSKCenteredResidues [17, 19] [3, 5] 0 0 29 = 15 ∧
      behzExactBconvSKCenteredResidues [17, 19] [3, 5] 31 17 0 = 0 ∧
      hpsComplexScalingModResidues 0 4 [6, 10] [1, 3] 15 2 = 0 ∧
      hpsComplexScalingModResidues 5 4 (List.ofFn B57.q) (List.ofFn fun i => (r57 i).val) 5 2 =
        (hpsComplexScalingMod B57 5 4 5 r57 2).val ∧
      hpsComplexScalingModResidues 5 4 [17, 19] [3, 5] 0 0 = 4 ∧
      hpsComplexScalingModResidues 5 4 [17, 19] [3, 5] 1 0 = 0 := by
  intro B0 B57 r57
  have hinv0 (a : ℕ) : BinaryGcd.modInv a 0 = 0 := Nat.le_zero.mp (BinaryGcd.modInv_le a 0)
  have h17 : BinaryGcd.modInv (323 / 17) 17 = 9 := by
    rw [show 323 / 17 = 19 by decide, BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 _ 9 (by decide)]
    decide
  have h19 : BinaryGcd.modInv (323 / 19) 19 = 9 := by
    rw [show 323 / 19 = 17 by decide, BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 19 _ 9 (by decide)]
    decide
  have hw_t0 (qs xs : List ℕ) (prec : ℕ) : hpsComplexScalingWResidues 0 prec qs xs = 0 := by
    have hD : 0 < 2 ^ prec := Nat.two_pow_pos prec
    dsimp only [hpsComplexScalingWResidues]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  refine ⟨by decide, hw_t0 _ _ _, by simp [hpsComplexScalingWResidues], by decide,
    by simp [hpsRNSBFVDecryptDyadicResidues, hw_t0],
    by simp [hpsRNSBFVDecryptDyadicResidues, List.range_succ, Nat.mod_one],
    by simp [hpsRNSBFVDecryptDyadicResidues, hpsComplexScalingWResidues, List.range_succ],
    by decide,
    by simp [behzExactBconvSKCenteredResidues, fastBconvCenteredResidues, valMinAbsResidue],
    behzExactBconvSKCenteredResidues_eq B57 (fun h => absurd (by decide : 5 ∣ B57.Q) h)
      (fun h => absurd (by decide : 5 ∣ B57.Q) h) r57 0,
    by simp [behzExactBconvSKCenteredResidues, fastBconvCenteredResidues, h17, h19, hinv0,
         valMinAbsResidue],
    by simp [behzExactBconvSKCenteredResidues, fastBconvCenteredResidues, h17, h19,
         valMinAbsResidue],
    by simp [hpsComplexScalingModResidues, hw_t0],
    hpsComplexScalingModResidues_eq B57 5 4 (fun h => absurd (dvd_refl 5) h) r57 2,
    by simp [hpsComplexScalingModResidues, hpsComplexScalingWResidues, h17, h19, hinv0],
    by simp [hpsComplexScalingModResidues, Nat.mod_one]⟩

end Cslib.Crypto.RLWE
