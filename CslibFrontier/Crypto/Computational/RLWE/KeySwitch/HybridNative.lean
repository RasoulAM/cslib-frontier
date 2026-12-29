/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Signed
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native Residue Arithmetic for Signed, Hybrid, and RNS-Digit Key-Switching

Provides full-input polynomial-time native `List ℕ` realizations, exact algebraic agreement
theorems, and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates for signed balanced
gadget decomposition, hybrid special-modulus (`Q * P`) key-switching, and RNS-CRT digit-decomposed
hybrid key-switching over `Negacyclic (ZMod q) d`, reusing
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` projections and arithmetic
directly:

1. **Signed balanced and approximate key-switching** (`signedShiftQuot`, `signedBalancedDigit`,
   `signedPolyDecompResidues`, `approxSignedPolyDecompResidues`, `keySwitchSignedResidues`,
   `keySwitchApproxSignedResidues`): computes each balanced base-`2^b` digit directly via a
   closed-form carry quotient with exponents clamped to `x.natAbs.size` and `2 * x.natAbs.size`,
   keeping `b`, `shift`, and (in key-switching) `ℓ` in binary (`encNat`).
2. **Hybrid special-modulus key-switching** (`modDownPolyResidues`, `hybridKeySwitchWithResidues`,
   `hybridKeySwitchResidues`, `hybridKeySwitchSingleResidues`): realizes `modDownPoly`,
   `hybridKeySwitchWith`, base-`2^b` `hybridKeySwitch`, and single-digit `hybridKeySwitchSingle`
   over `ZMod (Q * P) → ZMod Q`, handling `P = 0` directly and guarding `Nat.Coprime t P` on
   `d ≠ 0 → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t →` (plus `ℓ ≠ 0 →` for `hybridKeySwitchWithResidues_eq`
   and `ℓ ≠ 0 → b ≠ 0 →` for `hybridKeySwitchResidues_eq`).
3. **RNS-CRT digit-decomposed hybrid key-switching** (`rnsDigitDecompResidues`,
   `rnsHybridKeySwitchResidues`, `rnsHybridRelinResidues`, `rnsHybridAutomorphKeySwitchResidues`):
   realizes `rnsDigitDecomp`, `rnsHybridKeySwitch`, `rnsHybridRelin`, and
   `rnsHybridAutomorphKeySwitch` with binary `qs`, `t`, `P`, `g` (reducing `g` modulo `2 * d`), and
   unary degree `d` only, failing closed to `(List.replicate d 0, List.replicate d 0)` when
   `Nat.gcd t qs.prod ≠ 1`, and guarding `Nat.Coprime t P` on
   `d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
certificates for `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Signed.lean`,
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Hybrid.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSHybrid.lean`. Noise bounds, sampling laws,
and hardness or security claims live in the algebraic and noise companion modules. All moduli,
bit-widths `b` and `shift`, Galois exponents `g`, and key-switching gadget counts `ℓ` use binary
`encNat`; only ring degree `d` (and the explicit output digit count `ℓ` of the standalone
decomposition functions) uses unary `encUnary`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.signedShiftQuot`, `Cslib.Crypto.RLWE.signedBalancedDigit`: scalar balanced
  base-`2^shift` carry quotient and closed-form balanced base-`2^b` digit with clamped exponents.
* `Cslib.Crypto.RLWE.signedPolyDecompResidues`,
  `Cslib.Crypto.RLWE.approxSignedPolyDecompResidues`: native signed balanced and approximate
  base-`2^b` digit decompositions modulo `q`.
* `Cslib.Crypto.RLWE.keySwitchSignedResidues`,
  `Cslib.Crypto.RLWE.keySwitchApproxSignedResidues`: native signed and approximate signed RLWE
  key-switching modulo `q`.
* `Cslib.Crypto.RLWE.modDownPolyResidues`, `Cslib.Crypto.RLWE.hybridKeySwitchWithResidues`,
  `Cslib.Crypto.RLWE.hybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.hybridKeySwitchSingleResidues`: native special-modulus `ModDown`, general
  digit-vector hybrid key-switching, base-`2^b` hybrid key-switching, and single-digit hybrid
  key-switching.
* `Cslib.Crypto.RLWE.rnsDigitDecompResidues`, `Cslib.Crypto.RLWE.rnsHybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.rnsHybridRelinResidues`,
  `Cslib.Crypto.RLWE.rnsHybridAutomorphKeySwitchResidues`: native RNS-CRT digit decomposition,
  RNS-hybrid key-switching, relinearization, and odd Galois substitution key-switching.

## Main results

* `Cslib.Crypto.RLWE.signedShiftQuot_eq`, `Cslib.Crypto.RLWE.signedBalancedDigit_eq_intDecomp`:
  closed-form agreement of `signedShiftQuot` and `signedBalancedDigit` with `Radix.intDecomp`.
* `Cslib.Crypto.RLWE.signedPolyDecompResidues_eq`,
  `Cslib.Crypto.RLWE.approxSignedPolyDecompResidues_eq`,
  `Cslib.Crypto.RLWE.keySwitchSignedResidues_eq`,
  `Cslib.Crypto.RLWE.keySwitchApproxSignedResidues_eq`: exact semantic equivalences for signed
  balanced decomposition and key-switching.
* `Cslib.Crypto.RLWE.polyDecompResidues_cast_eq`: agreement between native base-`2^b` digit
  decomposition modulo `Q` and residue projections cast modulo `Q'` under the sufficient guards
  `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → 0 < Q` and `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → Q ≤ Q'`
  (smaller positive `Q'` fitting all digits also suffice).
* `Cslib.Crypto.RLWE.modDownPolyResidues_eq`, `Cslib.Crypto.RLWE.hybridKeySwitchWithResidues_eq`,
  `Cslib.Crypto.RLWE.hybridKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.hybridKeySwitchSingleResidues_eq`: exact semantic equivalences for hybrid
  `ModDown` and key-switching with guarded coprimality premises.
* `Cslib.Crypto.RLWE.rnsDigitDecompResidues_eq`,
  `Cslib.Crypto.RLWE.rnsHybridKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.rnsHybridRelinResidues_eq`,
  `Cslib.Crypto.RLWE.rnsHybridAutomorphKeySwitchResidues_eq`: exact semantic equivalences for
  RNS-CRT digit decomposition, hybrid key-switching, relinearization, and automorphisms.
* `Cslib.Crypto.RLWE.computableInPolyTime_signedShiftQuot`,
  `Cslib.Crypto.RLWE.computableInPolyTime_signedBalancedDigit`,
  `Cslib.Crypto.RLWE.computableInPolyTime_signedPolyDecompResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_approxSignedPolyDecompResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_keySwitchSignedResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_keySwitchApproxSignedResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_modDownPolyResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_hybridKeySwitchWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_hybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_hybridKeySwitchSingleResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsDigitDecompResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsHybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsHybridRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsHybridAutomorphKeySwitchResidues`: uniform
  polynomial-time Turing machine certificates.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016, LNCS, Springer, 2017,
  pp. 423–442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1–36.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, 2016, pp. 3–33.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, 2012, pp. 465–482.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019, LNCS, Springer, 2019, pp. 83–105.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Signed Balanced and Approximate Decomposition and Key-Switching -/

/-- Carry quotient remaining after dropping one balanced base-`2^shift` digit of `x`, clamping the
shift exponent at `x.natAbs.size` so `shift` stays binary (`encNat`). -/
@[expose] def signedShiftQuot (shift : ℕ) (x : ℤ) : ℤ :=
  if shift = 0 then x
  else if x.natAbs.size < shift then 0
  else
    let s := 2 ^ min shift x.natAbs.size
    let r := valMinAbsResidue s (x % (s : ℤ)).toNat
    (x - r) / (s : ℤ)

/-- Single balanced base-`2^b` digit at index `j` of integer `x`, computed directly via a
closed-form carry quotient with exponents clamped to `x.natAbs.size` and `2 * x.natAbs.size` so
`b` and `j` stay binary (`encNat`); in the final branch both `min` clamps are no-ops included
for the polynomial-time certificate. -/
@[expose] def signedBalancedDigit (b j : ℕ) (x : ℤ) : ℤ :=
  if b = 0 then 0
  else if b = 1 then
    if x.natAbs.size ≤ j then (if x < 0 then 1 else 0)
    else valMinAbsResidue 2 ((x / (2 ^ min j x.natAbs.size : ℕ)).emod 2).toNat
  else if x.natAbs.size < b then
    if j = 0 then x else 0
  else if (x.natAbs.size + b - 1) / b < j then 0
  else
    let b' := min b x.natAbs.size
    let jb' := min (j * b') (2 * x.natAbs.size)
    let B : ℕ := 2 ^ b'
    let Bj : ℕ := 2 ^ jb'
    let h : ℕ := 2 ^ (b' - 1) - 1
    let g : ℕ := (Bj - 1) / (B - 1)
    let q : ℤ := (x + (h : ℤ) * (g : ℤ)) / (Bj : ℤ)
    valMinAbsResidue B (q.emod (B : ℤ)).toNat

/-- Native centered (signed) base-`2^b` gadget decomposition modulo `q`, outputting `ℓ` residue
lists of length `d` while keeping `b` in binary (`encNat`). -/
@[expose] def signedPolyDecompResidues (d q b ℓ : ℕ) (p : List ℕ) : List (List ℕ) :=
  (List.range ℓ).map fun j =>
    (List.range d).map fun i =>
      let x := valMinAbsResidue q (p.getD i 0 % q)
      (signedBalancedDigit b j x % (q : ℤ)).toNat

/-- Native approximate centered base-`2^b` gadget decomposition dropping the lowest `shift` bits
modulo `q`, outputting `ℓ` residue lists of length `d` while keeping `b` and `shift` in binary
(`encNat`). -/
@[expose] def approxSignedPolyDecompResidues (d q b ℓ shift : ℕ) (p : List ℕ) : List (List ℕ) :=
  (List.range ℓ).map fun j =>
    (List.range d).map fun i =>
      let x := signedShiftQuot shift (valMinAbsResidue q (p.getD i 0 % q))
      (signedBalancedDigit b j x % (q : ℤ)).toNat

/-- Native signed base-`2^b` RLWE key-switching modulo `q`, capping the digit count at
`min ksk.length ℓ` so both `b` and `ℓ` stay binary (`encNat`). -/
@[expose] def keySwitchSignedResidues (d q b ℓ : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  keySwitchWithResidues d q (signedPolyDecompResidues d q b (min ksk.length ℓ) ct.1) ksk ct

/-- Native approximate signed base-`2^b` RLWE key-switching modulo `q`, capping the digit count at
`min ksk.length ℓ` so `b`, `ℓ`, and `shift` stay binary (`encNat`). -/
@[expose] def keySwitchApproxSignedResidues (d q b ℓ shift : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  keySwitchWithResidues d q
    (approxSignedPolyDecompResidues d q b (min ksk.length ℓ) shift ct.1) ksk ct

/-! ### 2. Hybrid Special-Modulus `ModDown` and Key-Switching -/

/-- Native special-modulus `ModDown` lowering `ZMod (Q * P)` to `ZMod Q` coefficientwise via
`BinaryGcd.modInv t P` and `valMinAbsResidue` (returning `List.replicate d 0` when `P = 0`). -/
@[expose] def modDownPolyResidues (d t P Q : ℕ) (p : List ℕ) : List ℕ :=
  if P = 0 then List.replicate d 0
  else
    let qp := Q * P
    let t_inv := BinaryGcd.modInv t P
    (List.range d).map fun i =>
      let c := valMinAbsResidue qp (p.getD i 0 % qp)
      let neg_c := (P - (c % (P : ℤ)).toNat) % P
      let δ := valMinAbsResidue P (neg_c * t_inv % P)
      (((c + (t : ℤ) * δ) / (P : ℤ)) % (Q : ℤ)).toNat

/-- Native general digit-vector special-modulus (`Q * P`) hybrid key-switching, shared by
`hybridKeySwitchResidues`, `hybridKeySwitchSingleResidues`, and `rnsHybridKeySwitchResidues`. -/
@[expose] def hybridKeySwitchWithResidues (d t P Q : ℕ) (u : List (List ℕ))
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if P = 0 then (List.replicate d 0, padResidues d Q ct.2)
  else
    let qp := Q * P
    let swMask := subResidues qp (List.replicate d 0)
      (negacyclicInnerResidues d qp u (ksk.map Prod.fst))
    let swBody := subResidues qp (List.replicate d 0)
      (negacyclicInnerResidues d qp u (ksk.map Prod.snd))
    (modDownPolyResidues d t P Q swMask,
     addResidues Q (padResidues d Q ct.2) (modDownPolyResidues d t P Q swBody))

/-- Native base-`2^b` special-modulus (`Q * P`) hybrid key-switching, capping the digit count at
`min ksk.length ℓ` so `b`, `ℓ`, `t`, `P`, and `Q` stay binary (`encNat`). -/
@[expose] def hybridKeySwitchResidues (d t b ℓ P Q : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  hybridKeySwitchWithResidues d t P Q (polyDecompResidues d Q b (min ksk.length ℓ) ct.1) ksk ct

/-- Native single-digit (`ℓ = 1`) special-modulus (`Q * P`) hybrid key-switching using centered
coefficients of `ct.mask`. -/
@[expose] def hybridKeySwitchSingleResidues (d t P Q : ℕ) (ksk : List ℕ × List ℕ)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qp := Q * P
  let u := [(List.range d).map fun i => (valMinAbsResidue Q (ct.1.getD i 0 % Q) % (qp : ℤ)).toNat]
  hybridKeySwitchWithResidues d t P Q u [ksk] ct

/-! ### 3. RNS-CRT Digit-Decomposed Hybrid Key-Switching -/

/-- Native centered RNS-CRT digit decomposition of a polynomial modulo `qs.prod`, reducing each
integer CRT limb modulo target modulus `M`. -/
@[expose] def rnsDigitDecompResidues (d M : ℕ) (qs : List ℕ) (p : List ℕ) : List (List ℕ) :=
  let Q := qs.prod
  qs.map fun q =>
    let cof := Q / q
    let inv := BinaryGcd.modInv cof q
    (List.range d).map fun r =>
      let res := p.getD r 0 % Q % q
      (valMinAbsResidue q (res * inv % q) % (M : ℤ)).toNat

/-- Native RNS-CRT digit-decomposed special-modulus (`qs.prod * P`) hybrid key-switching with
binary `qs`, `t`, `P` and unary degree `d`, failing closed to `(List.replicate d 0,
List.replicate d 0)` when `Nat.gcd t qs.prod ≠ 1`. -/
@[expose] def rnsHybridKeySwitchResidues (d t P : ℕ) (qs : List ℕ)
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let Q := qs.prod
  if Nat.gcd t Q = 1 then
    hybridKeySwitchWithResidues d t P Q (rnsDigitDecompResidues d (Q * P) qs ct.1) ksk ct
  else (List.replicate d 0, List.replicate d 0)

/-- Native RNS-CRT hybrid relinearization of a quadratic ciphertext `(c0, c1, c2)` over
`qs.prod`, failing closed to `(List.replicate d 0, List.replicate d 0)` when
`Nat.gcd t qs.prod ≠ 1`. -/
@[expose] def rnsHybridRelinResidues (d t P : ℕ) (qs : List ℕ)
    (rlk : List (List ℕ × List ℕ)) (qct : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ :=
  let Q := qs.prod
  if Nat.gcd t Q = 1 then
    let (c0, c1, c2) := qct
    let negC1 := subResidues Q (List.replicate d 0) (padResidues d Q c1)
    let negC2 := subResidues Q (List.replicate d 0) (padResidues d Q c2)
    ctAddResidues Q (negC1, List.replicate d 0)
      (rnsHybridKeySwitchResidues d t P qs rlk (negC2, padResidues d Q c0))
  else (List.replicate d 0, List.replicate d 0)

/-- Native RNS-CRT hybrid Galois substitution `τ_g` followed by hybrid key-switching, reducing `g`
modulo `2 * d` (using `1` when `d = 0`) so `g` stays binary (`encNat`), and inheriting the
`Nat.gcd t qs.prod ≠ 1` fail-closed guard from `rnsHybridKeySwitchResidues`. -/
@[expose] def rnsHybridAutomorphKeySwitchResidues (d t P g : ℕ) (qs : List ℕ)
    (autk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let Q := qs.prod
  let g' := if d = 0 then 1 else g % (2 * d)
  rnsHybridKeySwitchResidues d t P qs autk
    (galoisAutomorphResidues d Q g' ct.1, galoisAutomorphResidues d Q g' ct.2)

/-! ### 4. Semantic Equivalences -/

private theorem castPoly_mk_zero {d q : ℕ} :
    castPoly (q := q) ({ coeffs := fun _ => 0 } : Negacyclic ℤ d) = 0 := by
  ext i
  simp [castPoly]

private theorem valMinAbsResidue_emod {B : ℕ} [NeZero B] (z : ℤ) :
    valMinAbsResidue B (z.emod (B : ℤ)).toNat = (z : ZMod B).valMinAbs := by
  change valMinAbsResidue B (z % (B : ℤ)).toNat = _
  rw [ZMod.toNat_emod_eq_val, valMinAbsResidue_val]

private theorem int_ediv_eq_of_bounds {x y q : ℤ} (hy : 0 < y) (h1 : q * y ≤ x)
    (h2 : x < (q + 1) * y) : x / y = q := by
  rw [show x = y * q + (x - q * y) by ring, Int.mul_add_ediv_left _ _ hy.ne',
    Int.ediv_eq_zero_of_lt (by linarith) (by linarith), add_zero]

private theorem valMinAbs_of_size_lt {b : ℕ} {x : ℤ} (hlt : x.natAbs.size < b) :
    (x : ZMod (2 ^ b)).valMinAbs = x := by
  have h1 : x.natAbs < 2 ^ (b - 1) :=
    (Nat.lt_size_self x.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 * 2 ^ (b - 1) = 2 ^ b := by rw [← pow_succ', show b - 1 + 1 = b by omega]
  exact Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt
    (by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (by omega : 2 * x.natAbs < 2 ^ b))

/-- `signedShiftQuot shift x` equals the top limb of `Radix.intDecomp (2 ^ shift) (1 + 1) x`,
the carry remaining after dropping one balanced base-`2^shift` digit of `x`. -/
theorem signedShiftQuot_eq (shift : ℕ) (x : ℤ) :
    signedShiftQuot shift x = Radix.intDecomp (2 ^ shift) (1 + 1) x (Fin.last 1) := by
  simp only [signedShiftQuot, Radix.intDecomp, Fin.last]
  by_cases h0 : shift = 0
  · subst h0
    simp only [↓reduceIte, pow_zero, Nat.cast_one, Int.ediv_one]
    rw [show (x : ZMod 1) = 0 from Subsingleton.elim _ _]
    simp
  · rw [ite_eq_right h0]
    by_cases hlt : x.natAbs.size < shift
    · rw [ite_eq_left hlt]
      have hv := valMinAbs_of_size_lt hlt
      change 0 = (x - (x : ZMod (2 ^ shift)).valMinAbs) / ((2 ^ shift : ℕ) : ℤ)
      rw [hv, sub_self, Int.zero_ediv]
    · rw [ite_eq_right hlt, Nat.min_eq_left (by omega : shift ≤ x.natAbs.size)]
      have : NeZero (2 ^ shift) := ⟨by positivity⟩
      change (x - valMinAbsResidue (2 ^ shift) (x.emod ((2 ^ shift : ℕ) : ℤ)).toNat) /
          ((2 ^ shift : ℕ) : ℤ) =
        (x - (x : ZMod (2 ^ shift)).valMinAbs) / ((2 ^ shift : ℕ) : ℤ)
      rw [valMinAbsResidue_emod]

/-- `signedBalancedDigit b j.val x` equals the `j`-th balanced base-`2^b` digit
`Radix.intDecomp (2 ^ b) (ℓ + 1) x j.castSucc` for every `b, ℓ : ℕ`, `x : ℤ`, and `j : Fin ℓ`. -/
theorem signedBalancedDigit_eq_intDecomp {b ℓ : ℕ} (x : ℤ) (j : Fin ℓ) :
    signedBalancedDigit b j.val x = Radix.intDecomp (2 ^ b) (ℓ + 1) x j.castSucc := by
  by_cases hb0 : b = 0
  · subst hb0
    simpa only [signedBalancedDigit, ↓reduceIte, pow_zero] using
      (Radix.intDecomp_one_base x j).symm
  by_cases hb1 : b = 1
  · subst hb1
    have hpow := Radix.intDecomp_castSucc_eq_ediv 2 x j
    simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_zero, zero_mul, add_zero] at hpow
    rw [signedBalancedDigit, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl, pow_one, hpow]
    by_cases hle : x.natAbs.size ≤ j.val
    · rw [ite_eq_left hle]
      have hxZ : |x| < ((2 ^ j.val : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.lt_size_self x.natAbs).trans_le (Nat.pow_le_pow_right (by decide) hle)
      have ⟨_, _⟩ := abs_lt.mp hxZ
      have hpos : (0 : ℤ) < (2 ^ j.val : ℕ) := by positivity
      split_ifs with hn
      · rw [int_ediv_eq_of_bounds (q := -1) hpos (by linarith) (by linarith)]
        decide
      · rw [Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
        simp
    · rw [ite_eq_right hle, Nat.min_eq_left (by omega : j.val ≤ x.natAbs.size)]
      exact valMinAbsResidue_emod (B := 2) (x / ((2 ^ j.val : ℕ) : ℤ))
  · have hb2 : 2 ≤ b := by omega
    have hB3 : 3 ≤ 2 ^ b :=
      Nat.le_trans (by decide : 3 ≤ 4) (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb2)
    rw [signedBalancedDigit, ite_eq_right hb0, ite_eq_right hb1]
    by_cases hlt : x.natAbs.size < b
    · rw [ite_eq_left hlt]
      cases ℓ with
      | zero => exact j.elim0
      | succ _ =>
        exact Fin.cases (by simp [Radix.intDecomp, valMinAbs_of_size_lt hlt]) (fun i => by
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Radix.intDecomp,
            Fin.castSucc_succ, Fin.cons_succ, valMinAbs_of_size_lt hlt, sub_self, Int.zero_ediv]
          exact (Radix.intDecomp_zero (2 ^ b) i.castSucc).symm) j
    · rw [ite_eq_right hlt, Radix.intDecomp_castSucc_eq_ediv (2 ^ b) x j]
      by_cases hbig : (x.natAbs.size + b - 1) / b < j.val
      · rw [ite_eq_left hbig]
        set m := (x.natAbs.size + b - 1) / b
        have hmb : x.natAbs.size ≤ m * b := by
          have h1 : m * b + (x.natAbs.size + b - 1) % b = x.natAbs.size + b - 1 := by
            simpa [mul_comm] using Nat.div_add_mod (x.natAbs.size + b - 1) b
          have := Nat.mod_lt (x.natAbs.size + b - 1) (by omega : 0 < b)
          omega
        have hxle : |x| ≤ ((2 ^ b : ℕ) : ℤ) ^ m := by
          rw [← Int.natCast_natAbs, ← Nat.cast_pow, ← pow_mul, mul_comm b m]
          exact_mod_cast (Nat.lt_size_self x.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hmb)
        rw [Radix.signedCarry_eq_zero_of_lt hB3 m x hxle j.val hbig]
        simp
      · have hjble : j.val * b ≤ 2 * x.natAbs.size :=
          (Nat.mul_le_mul_right b (by omega : j.val ≤ (x.natAbs.size + b - 1) / b)).trans
            ((Nat.div_mul_le_self (x.natAbs.size + b - 1) b).trans (by omega))
        have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', show b - 1 + 1 = b by omega]
        have : NeZero (2 ^ b) := ⟨by positivity⟩
        simp only [ite_eq_right hbig, Nat.min_eq_left (by omega : b ≤ x.natAbs.size),
          Nat.min_eq_left hjble]
        rw [mul_comm j.val b, pow_mul, show (2 ^ b - 1) / 2 = 2 ^ (b - 1) - 1 by omega]
        exact valMinAbsResidue_emod (B := 2 ^ b) _

private theorem signedPolyDecompResidues_aux {d q : ℕ} [NeZero q] (b ℓ : ℕ)
    (a : Negacyclic (ZMod q) d) (f : ℤ → ℤ) :
    ((List.range ℓ).map fun j =>
      (List.range d).map fun i =>
        (signedBalancedDigit b j (f (valMinAbsResidue q ((polyResidues a.coeffs).getD i 0 % q))) %
          (q : ℤ)).toNat) =
      polyVecResidues fun j : Fin ℓ =>
        (castPoly (q := q) (Negacyclic.ofCoeffs fun i : Fin d =>
          Radix.intDecomp (2 ^ b) (ℓ + 1) (f (a.coeffs i).valMinAbs) j.castSucc)).coeffs := by
  apply List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa using hj
  apply List.ext_getElem (by simp [polyVecResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa using hi
  simp only [polyVecResidues, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some,
    Nat.mod_eq_of_lt (ZMod.val_lt _), valMinAbsResidue_val, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom]
  rw [signedBalancedDigit_eq_intDecomp _ ⟨j, hjℓ⟩, ZMod.toNat_emod_eq_val]

/-- `signedPolyDecompResidues` agrees with `castPoly (signedPolyDecomp b ℓ a j)` on canonical
residue lists for every nonzero modulus `q`. -/
theorem signedPolyDecompResidues_eq {d q : ℕ} [NeZero q] (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    signedPolyDecompResidues d q b ℓ (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := q) (signedPolyDecomp b ℓ a j)).coeffs :=
  signedPolyDecompResidues_aux b ℓ a id

/-- `approxSignedPolyDecompResidues` agrees with `castPoly (approxSignedPolyDecomp b ℓ shift a j)`
on canonical residue lists for every nonzero modulus `q`. -/
theorem approxSignedPolyDecompResidues_eq {d q : ℕ} [NeZero q] (b ℓ shift : ℕ)
    (a : Negacyclic (ZMod q) d) :
    approxSignedPolyDecompResidues d q b ℓ shift (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := q) (approxSignedPolyDecomp b ℓ shift a j)).coeffs :=
  by
  have h := signedPolyDecompResidues_aux b ℓ a (signedShiftQuot shift)
  simpa only [approxSignedPolyDecompResidues, signedShiftQuot_eq, approxSignedPolyDecomp] using h

/-- `keySwitchSignedResidues` agrees with `keySwitchSigned` on canonical residue lists. -/
theorem keySwitchSignedResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) :
    keySwitchSignedResidues d q b ℓ (kskResidues ksk) (ctResidues ct) =
      ctResidues (keySwitchSigned b ℓ ksk ct) := by
  have hlen : (kskResidues ksk).length = ℓ := by simp [kskResidues]
  rw [keySwitchSignedResidues, hlen, Nat.min_self, ctResidues, signedPolyDecompResidues_eq,
    keySwitchSigned]
  exact keySwitchWithResidues_eq (signedPolyDecomp b ℓ ct.mask) ksk ct

/-- `keySwitchApproxSignedResidues` agrees with `keySwitchApproxSigned` on canonical residue
lists. -/
theorem keySwitchApproxSignedResidues_eq {d q ℓ : ℕ} [NeZero q] (b shift : ℕ)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    keySwitchApproxSignedResidues d q b ℓ shift (kskResidues ksk) (ctResidues ct) =
      ctResidues (keySwitchApproxSigned b ℓ shift ksk ct) := by
  have hlen : (kskResidues ksk).length = ℓ := by simp [kskResidues]
  rw [keySwitchApproxSignedResidues, hlen, Nat.min_self, ctResidues,
    approxSignedPolyDecompResidues_eq, keySwitchApproxSigned]
  exact keySwitchWithResidues_eq (approxSignedPolyDecomp b ℓ shift ct.mask) ksk ct

private theorem modDownPolyResidues_zero {d t P Q : ℕ} :
    modDownPolyResidues d t P Q (List.replicate d 0) = List.replicate d 0 := by
  have hv0 (m : ℕ) : valMinAbsResidue m 0 = 0 := by
    by_cases hm : m = 0 <;> simp [valMinAbsResidue, hm]
  apply List.ext_getElem (by by_cases hP : P = 0 <;> simp [modDownPolyResidues, hP])
  intro i hi _
  by_cases hP : P = 0
  · simp [modDownPolyResidues, hP]
  · have hr0 : (List.replicate d 0)[i]?.getD 0 = 0 := by
      simp only [List.getElem?_replicate]
      split_ifs <;> rfl
    simp [modDownPolyResidues, hP, hr0, hv0]

/-- `modDownPolyResidues` agrees with `modDownPoly` on canonical residue lists for every nonzero
`Q`, guarding `Nat.Coprime t P` on `d ≠ 0 → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t →`. -/
theorem modDownPolyResidues_eq {d t P Q : ℕ} [NeZero Q]
    (hcop_t : d ≠ 0 → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (p : Negacyclic (ZMod (Q * P)) d) :
    modDownPolyResidues d t P Q (polyResidues p.coeffs) =
      polyResidues (modDownPoly t P Q p).coeffs := by
  cases d with
  | zero => simp [modDownPolyResidues, polyResidues]
  | succ d =>
    by_cases hQ1 : Q = 1
    · subst hQ1
      apply List.ext_getElem (by simp [modDownPolyResidues, polyResidues]) fun i hi _ => ?_
      have hz : ∀ x : ZMod 1, x.val = 0 := fun x => Subsingleton.elim x 0 ▸ rfl
      by_cases hP : P = 0
      · simp only [modDownPolyResidues, hP, ↓reduceIte, polyResidues, List.getElem_replicate,
          List.getElem_ofFn, hz]
      · simp only [modDownPolyResidues, hP, ↓reduceIte, polyResidues, List.getElem_map,
          List.getElem_ofFn, hz, Nat.cast_one, Int.emod_one, Int.toNat_zero]
    by_cases hP : P = 0
    · subst hP
      simp only [modDownPolyResidues, ↓reduceIte, modDownPoly, bgvRNSModDownPolyInt,
        bgvRNSModDownInt, Nat.cast_zero, Int.ediv_zero]
      exact polyResidues_zero.symm.trans
        (congrArg polyResidues (funext fun _ => by simp))
    have : NeZero P := ⟨hP⟩
    have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
    have hPpos : 0 < P := Nat.pos_of_ne_zero hP
    apply List.ext_getElem (by simp [modDownPolyResidues, hP, polyResidues]) fun i hi _ => ?_
    have hid : i < d + 1 := by simpa [modDownPolyResidues, hP] using hi
    simp only [modDownPolyResidues, hP, ↓reduceIte, polyResidues, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      hid, ↓reduceDIte, Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _), valMinAbsResidue_val,
      coeffs_modDownPoly, bgvRNSModDownInt]
    set c : ℤ := (p.coeffs ⟨i, hid⟩).valMinAbs
    by_cases hdiv : Q * P ∣ t
    · obtain ⟨m, rfl⟩ := hdiv
      have hdrop (δ : ℤ) :
          ((c + ((Q * P * m : ℕ) : ℤ) * δ) / (P : ℤ)) % (Q : ℤ) = (c / (P : ℤ)) % (Q : ℤ) := by
        rw [show c + ((Q * P * m : ℕ) : ℤ) * δ = c + ((Q : ℤ) * (m : ℤ) * δ) * (P : ℤ) by
              push_cast
              ring,
          Int.add_mul_ediv_right _ _ (by omega : (P : ℤ) ≠ 0),
          show c / (P : ℤ) + (Q : ℤ) * (m : ℤ) * δ = c / (P : ℤ) + ((m : ℤ) * δ) * (Q : ℤ) by ring,
          Int.add_mul_emod_self_right]
      change (((c + ((Q * P * m : ℕ) : ℤ) * _) / (P : ℤ)) % (Q : ℤ)).toNat =
        (((c + ((Q * P * m : ℕ) : ℤ) * _) / (P : ℤ) : ℤ) : ZMod Q).val
      rw [← ZMod.toNat_emod_eq_val, hdrop, hdrop]
    · have hneg : (P - (c % (P : ℤ)).toNat) % P = (-(c : ZMod P)).val := by
        rw [ZMod.toNat_emod_eq_val, ZMod.neg_val]
        split_ifs with hz
        · simp [hz]
        · exact Nat.mod_eq_of_lt (Nat.sub_lt hPpos (ZMod.val_pos.mpr hz))
      rw [hneg, BinaryGcd.modInv_eq_zmod_inv_val hPpos
            (hcop_t (Nat.succ_ne_zero d) hQ1 hP hdiv),
        ← ZMod.val_mul, valMinAbsResidue_val, ZMod.toNat_emod_eq_val]
      rfl

private theorem hybridKeySwitchWithResidues_zero {d t P Q ℓ : ℕ} [NeZero Q] (hP : P ≠ 0)
    (u : Fin ℓ → Negacyclic ℤ d) (ksk : KeySwitchKey d (Q * P) ℓ) (ct : Ciphertext d Q)
    (ha : ∀ j : Fin ℓ, u j = 0) :
    hybridKeySwitchWithResidues d t P Q
        (polyVecResidues fun j => (castPoly (q := Q * P) (u j)).coeffs)
        (kskResidues ksk) (ctResidues ct) =
      ctResidues (hybridKeySwitchWith t P u ksk ct) := by
  have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
  have hmd0 : modDownPoly t P Q (0 : Negacyclic (ZMod (Q * P)) d) = 0 := by
    ext i
    simp [modDownPoly, bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta]
  have hinner0 (v : Fin ℓ → Negacyclic (ZMod (Q * P)) d) :
      negacyclicInnerResidues d (Q * P)
        (polyVecResidues fun _ : Fin ℓ => (0 : Fin d → ZMod (Q * P)))
        (polyVecResidues fun j => (v j).coeffs) = polyResidues (0 : Fin d → ZMod (Q * P)) := by
    rw [negacyclicInnerResidues_polyVecResidues]
    simp [innerPoly]
  simp only [hybridKeySwitchWithResidues, hP, ↓reduceIte, ctResidues, kskResidues_map_fst,
    kskResidues_map_snd, ha, map_zero, Negacyclic.coeffs_zero, hinner0,
    ← polyResidues_zero (q := Q * P), padResidues_polyResidues,
    hybridKeySwitchWith, keySwitchWith, zero_mul, Finset.sum_const_zero,
    Ciphertext.body_zero, sub_self, hmd0, add_zero]
  rw [subResidues_polyResidues, sub_self, polyResidues_zero,
    modDownPolyResidues_zero, ← polyResidues_zero (q := Q),
    addResidues_polyResidues, add_zero, neg_zero, hmd0, Negacyclic.coeffs_zero]

private theorem hybridKeySwitchWithResidues_P_zero {d t Q ℓ : ℕ}
    (u : List (List ℕ)) (u' : Fin ℓ → Negacyclic ℤ d)
    (ksk : KeySwitchKey d (Q * 0) ℓ) (ct : Ciphertext d Q) :
    hybridKeySwitchWithResidues d t 0 Q u (kskResidues ksk) (ctResidues ct) =
      ctResidues (hybridKeySwitchWith t 0 u' ksk ct) := by
  simp only [hybridKeySwitchWithResidues, ↓reduceIte, ctResidues, padResidues_polyResidues,
    hybridKeySwitchWith, modDownPoly, bgvRNSModDownPolyInt, bgvRNSModDownInt, Nat.cast_zero,
    Int.ediv_zero, castPoly_mk_zero, add_zero, Negacyclic.coeffs_zero, polyResidues_zero]

private theorem rnsBasis_list_prod {k : ℕ} (B : RNSBasis k) :
    (List.ofFn B.q).prod = B.Q := by
  rw [List.prod_ofFn]
  rfl

private theorem ctResidues_zero_eq_replicate {d q : ℕ} :
    (List.replicate d 0, List.replicate d 0) = ctResidues (0 : Ciphertext d q) := by
  simp only [ctResidues, Ciphertext.mask_zero, Ciphertext.body_zero, Negacyclic.coeffs_zero,
    polyResidues_zero]

/-- `hybridKeySwitchWithResidues` agrees with `hybridKeySwitchWith` on canonical residue lists
for every nonzero `Q`, guarding `Nat.Coprime t P` on
`d ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → ¬ Q * P ∣ t →`. -/
theorem hybridKeySwitchWithResidues_eq {d t P Q ℓ : ℕ} [NeZero Q]
    (hcop_t : d ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (u : Fin ℓ → Negacyclic ℤ d) (ksk : KeySwitchKey d (Q * P) ℓ) (ct : Ciphertext d Q) :
    hybridKeySwitchWithResidues d t P Q
        (polyVecResidues fun j => (castPoly (q := Q * P) (u j)).coeffs)
        (kskResidues ksk) (ctResidues ct) =
      ctResidues (hybridKeySwitchWith t P u ksk ct) := by
  by_cases hP : P = 0
  · subst hP
    exact hybridKeySwitchWithResidues_P_zero _ u ksk ct
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exact hybridKeySwitchWithResidues_zero hP u ksk ct fun j => j.elim0
  have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
  simp only [hybridKeySwitchWithResidues, hP, ↓reduceIte, ctResidues, kskResidues_map_fst,
    kskResidues_map_snd, negacyclicInnerResidues_castPoly, negResidues_polyResidues,
    modDownPolyResidues_eq (fun hd hQ1 hP' ht => hcop_t hd hQ1 hP' hℓ ht),
    padResidues_polyResidues, addResidues_polyResidues,
    hybridKeySwitchWith, keySwitchWith, Ciphertext.body_zero, zero_sub, Negacyclic.coeffs_add]
  rfl

/-- Native base-`2^b` digit decomposition modulo `Q` agrees with canonical residue projections of
`polyDecomp b ℓ a` cast into modulus `Q'` under the sufficient guards
`d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → 0 < Q` and `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → Q ≤ Q'`
(smaller positive target moduli `Q'` that fit every digit also suffice). -/
theorem polyDecompResidues_cast_eq {d Q Q' b ℓ : ℕ}
    (hQ : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → 0 < Q)
    (hle : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → Q' ≠ 0 → Q ≤ Q')
    (a : Negacyclic (ZMod Q) d) :
    polyDecompResidues d Q b ℓ (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := Q') (polyDecomp b ℓ a j)).coeffs := by
  rw [polyDecompResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun j hj _ =>
    List.ext_getElem (by simp [polyVecResidues, polyResidues]) fun i hi _ => ?_
  have hℓ : ℓ ≠ 0 := Nat.ne_zero_of_lt (by simpa [polyVecResidues] using hj)
  have hid : i < d := by simpa [polyVecResidues, polyResidues] using hi
  have hd : d ≠ 0 := Nat.ne_zero_of_lt hid
  simp only [polyVecResidues, polyResidues, List.getElem_ofFn, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_polyDecomp, Int.cast_natCast]
  by_cases hb : b = 0
  · subst hb
    simp [Nat.mod_one]
  by_cases hQ' : Q' = 0
  · subst hQ'
    cases Q with
    | zero => rfl
    | succ Q =>
      have hlt := ((Nat.mod_le _ (2 ^ b)).trans (Nat.div_le_self _ (2 ^ (j * b)))).trans_lt
        (ZMod.val_lt (a.coeffs ⟨i, hid⟩))
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have : NeZero Q := ⟨(hQ hd hℓ hb hQ').ne'⟩
  have hlt := ((Nat.mod_le _ (2 ^ b)).trans (Nat.div_le_self _ (2 ^ (j * b)))).trans_lt
    (ZMod.val_lt (a.coeffs ⟨i, hid⟩))
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (hlt.trans_le (hle hd hℓ hb hQ'))]

/-- `hybridKeySwitchResidues` agrees with `hybridKeySwitch` on canonical residue lists for every
nonzero `Q`, guarding `Nat.Coprime t P` on
`d ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t →`. -/
theorem hybridKeySwitchResidues_eq {d t b ℓ P Q : ℕ} [NeZero Q]
    (hcop_t : d ≠ 0 → Q ≠ 1 → P ≠ 0 → ℓ ≠ 0 → b ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (ksk : KeySwitchKey d (Q * P) ℓ) (ct : Ciphertext d Q) :
    hybridKeySwitchResidues d t b ℓ P Q (kskResidues ksk) (ctResidues ct) =
      ctResidues (hybridKeySwitch t b ℓ P ksk ct) := by
  by_cases hP : P = 0
  · subst hP
    exact hybridKeySwitchWithResidues_P_zero _ (polyDecomp b ℓ ct.mask) ksk ct
  have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
  have hlen : (kskResidues ksk).length = ℓ := by simp [kskResidues]
  rw [hybridKeySwitchResidues, hlen, Nat.min_self, ctResidues, hybridKeySwitch,
    polyDecompResidues_cast_eq (fun _ _ _ _ => NeZero.pos Q)
      (fun _ _ _ _ => Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hP))]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exact hybridKeySwitchWithResidues_zero hP _ ksk ct fun j => j.elim0
  by_cases hb : b = 0
  · subst hb
    exact hybridKeySwitchWithResidues_zero hP _ ksk ct fun _ => by
      ext i
      simp [coeffs_polyDecomp]
  exact hybridKeySwitchWithResidues_eq (fun hd hQ1 hP' _ ht => hcop_t hd hQ1 hP' hℓ hb ht)
    (polyDecomp b ℓ ct.mask) ksk ct

/-- `hybridKeySwitchSingleResidues` agrees with `hybridKeySwitchSingle` on canonical residue lists
for every nonzero `Q`, guarding `Nat.Coprime t P` on `d ≠ 0 → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t →`. -/
theorem hybridKeySwitchSingleResidues_eq {d t P Q : ℕ} [NeZero Q]
    (hcop_t : d ≠ 0 → Q ≠ 1 → P ≠ 0 → ¬ Q * P ∣ t → Nat.Coprime t P)
    (ksk : Ciphertext d (Q * P)) (ct : Ciphertext d Q) :
    hybridKeySwitchSingleResidues d t P Q (ctResidues ksk) (ctResidues ct) =
      ctResidues (hybridKeySwitchSingle t P ksk ct) := by
  by_cases hP : P = 0
  · subst hP
    exact hybridKeySwitchWithResidues_P_zero _ (fun _ : Fin 1 => centerLiftPoly ct.mask)
      ⟨fun _ => ksk⟩ ct
  have : NeZero (Q * P) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hP⟩
  have hu : [(List.range d).map fun i =>
      (valMinAbsResidue Q ((polyResidues ct.mask.coeffs).getD i 0 % Q) % ((Q * P : ℕ) : ℤ)).toNat] =
      polyVecResidues fun _ : Fin 1 => (castPoly (q := Q * P) (centerLiftPoly ct.mask)).coeffs := by
    apply List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    apply List.ext_getElem (by simp [polyVecResidues, polyResidues]) fun i hi _ => ?_
    have hid : i < d := by simpa using hi
    simp only [polyVecResidues, polyResidues, List.getElem_cons_zero, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      hid, ↓reduceDIte, Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _), valMinAbsResidue_val,
      ZMod.toNat_emod_eq_val, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
      coeffs_centerLiftPoly]
  have hk : [ctResidues ksk] = kskResidues (⟨fun _ : Fin 1 => ksk⟩ : KeySwitchKey d (Q * P) 1) :=
    by simp [kskResidues]
  rw [hybridKeySwitchSingleResidues]
  dsimp only
  rw [ctResidues, hu, hk]
  exact hybridKeySwitchWithResidues_eq (fun hd hQ1 hP' _ ht => hcop_t hd hQ1 hP' ht)
    (fun _ : Fin 1 => centerLiftPoly ct.mask) ⟨fun _ => ksk⟩ ct

/-- `rnsDigitDecompResidues` agrees with `castPoly (q := M) (rnsDigitDecomp B a j)` on canonical
residue lists for every nonzero target modulus `M`. -/
theorem rnsDigitDecompResidues_eq {k d M : ℕ} [NeZero M] (B : RNSBasis k)
    (a : Negacyclic (ZMod B.Q) d) :
    rnsDigitDecompResidues d M (List.ofFn B.q) (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := M) (rnsDigitDecomp B a j)).coeffs := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rw [rnsDigitDecompResidues, rnsBasis_list_prod B, List.map_ofFn, polyVecResidues]
  refine congrArg List.ofFn <| funext fun j => ?_
  have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
  have hcof : B.Q / B.q j = B.cofactorNat j := by
    rw [← B.q_mul_cofactorNat j, Nat.mul_div_right _ (B.q_pos j)]
  have hinv : BinaryGcd.modInv (B.cofactorNat j) (B.q j) = (B.invZMod j).val := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (B.q_pos j) (B.coprime_cofactorNat j)]
    rfl
  rw [Function.comp_apply, polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  have hres : (a.coeffs r).val % B.q j = (rnsRingEquiv B (a.coeffs r) j).val := by
    have hcast : rnsRingEquiv B (a.coeffs r) j = ((a.coeffs r).val : ZMod (B.q j)) := by
      simpa only [rnsRingEquiv_apply, map_natCast] using
        congrArg (ZMod.castHom (B.q_dvd_Q j) (ZMod (B.q j)))
          (ZMod.natCast_zmod_val (a.coeffs r)).symm
    rw [hcast, ZMod.val_natCast]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, ↓reduceDIte,
    Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _), hcof, hinv, hres, ← ZMod.val_mul,
    valMinAbsResidue_val, ZMod.toNat_emod_eq_val, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_rnsDigitDecomp, rnsCoeffCentered]

/-- `rnsHybridKeySwitchResidues` agrees with `rnsHybridKeySwitch` on canonical residue lists,
including the `¬ Nat.Coprime t B.Q` fail-closed `0` branch, and guarding `Nat.Coprime t P` on
`d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsHybridKeySwitchResidues_eq {k d t P : ℕ} (B : RNSBasis k)
    (hcop_t : d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (ksk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) :
    rnsHybridKeySwitchResidues d t P (List.ofFn B.q) (kskResidues ksk) (ctResidues ct) =
      ctResidues (rnsHybridKeySwitch B t P ksk ct) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  by_cases hcopQ : Nat.Coprime t B.Q
  · have hcop' : d ≠ 0 → B.Q ≠ 1 → P ≠ 0 → Nat.Coprime t P := fun hd hQ1 hP =>
      hcop_t hd (fun hk0 => by
        subst hk0
        exact hQ1 rfl) hP hcopQ
    by_cases hP : P = 0
    · subst hP
      simp only [rnsHybridKeySwitchResidues, rnsBasis_list_prod B,
        show Nat.gcd t B.Q = 1 from hcopQ, ↓reduceIte, rnsHybridKeySwitch, ite_eq_left hcopQ]
      exact hybridKeySwitchWithResidues_P_zero _ (rnsDigitDecomp B ct.mask) ksk ct
    have : NeZero (B.Q * P) := ⟨Nat.mul_ne_zero B.Q_ne_zero hP⟩
    rw [rnsHybridKeySwitchResidues, rnsHybridKeySwitch]
    dsimp only
    rw [rnsBasis_list_prod B, ite_eq_left (show Nat.gcd t B.Q = 1 from hcopQ), ite_eq_left hcopQ,
      ctResidues, rnsDigitDecompResidues_eq B ct.mask]
    exact hybridKeySwitchWithResidues_eq (fun hd hQ1 hP' _ _ => hcop' hd hQ1 hP')
      (rnsDigitDecomp B ct.mask) ksk ct
  · simp only [rnsHybridKeySwitchResidues, rnsBasis_list_prod B,
      show Nat.gcd t B.Q ≠ 1 from hcopQ, ↓reduceIte, rnsHybridKeySwitch]
    exact ctResidues_zero_eq_replicate

/-- `rnsHybridRelinResidues` agrees with `rnsHybridRelin` on canonical residue lists, including the
`¬ Nat.Coprime t B.Q` fail-closed `0` branch, and guarding `Nat.Coprime t P` on
`d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsHybridRelinResidues_eq {k d t P : ℕ} (B : RNSBasis k)
    (hcop_t : d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (rlk : KeySwitchKey d (B.Q * P) k) (qct : QuadCiphertext (ZMod B.Q) d) :
    rnsHybridRelinResidues d t P (List.ofFn B.q) (kskResidues rlk) (quadCtResidues qct) =
      ctResidues (rnsHybridRelin B t P rlk qct) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  by_cases hcopQ : Nat.Coprime t B.Q
  · simp only [rnsHybridRelinResidues, rnsBasis_list_prod B, show Nat.gcd t B.Q = 1 from hcopQ,
      ↓reduceIte, quadCtResidues, padResidues_polyResidues, negResidues_polyResidues]
    have hsw := rnsHybridKeySwitchResidues_eq B hcop_t rlk ⟨-qct.c2, qct.c0⟩
    simp only [ctResidues, Negacyclic.coeffs_neg] at hsw
    rw [hsw, ← polyResidues_zero (q := B.Q), rnsHybridRelin, ite_eq_left hcopQ]
    have h1 := ctAddResidues_eq (⟨-qct.c1, 0⟩ : Ciphertext d B.Q)
      (rnsHybridKeySwitch B t P rlk ⟨-qct.c2, qct.c0⟩)
    simpa only [ctResidues, Negacyclic.coeffs_neg, Negacyclic.coeffs_zero] using h1
  · simp only [rnsHybridRelinResidues, rnsBasis_list_prod B, show Nat.gcd t B.Q ≠ 1 from hcopQ,
      ↓reduceIte, rnsHybridRelin]
    exact ctResidues_zero_eq_replicate

/-- `rnsHybridAutomorphKeySwitchResidues` agrees with `rnsHybridAutomorphKeySwitch` on canonical
residue lists, including the `¬ Nat.Coprime t B.Q` fail-closed `0` branch, and guarding
`Nat.Coprime t P` on `d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsHybridAutomorphKeySwitchResidues_eq {k d t P : ℕ} (B : RNSBasis k) (g : ℕ) (hg : Odd g)
    (hcop_t : d ≠ 0 → k ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (autk : KeySwitchKey d (B.Q * P) k) (ct : Ciphertext d B.Q) :
    rnsHybridAutomorphKeySwitchResidues d t P g (List.ofFn B.q) (kskResidues autk) (ctResidues ct) =
      ctResidues (rnsHybridAutomorphKeySwitch B t P g hg autk ct) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  by_cases hcopQ : Nat.Coprime t B.Q
  · rw [rnsHybridAutomorphKeySwitch, ite_eq_left hcopQ]
    cases d with
    | zero =>
      have hgal0 (p : Negacyclic (ZMod B.Q) 0) :
          galoisAutomorphResidues 0 B.Q 1 (polyResidues p.coeffs) =
            polyResidues (galoisAutomorph g hg p).coeffs := by
        rw [galoisAutomorphResidues_polyResidues 1 (by decide)]
        simp [polyResidues]
      simp only [rnsHybridAutomorphKeySwitchResidues, rnsBasis_list_prod B, ↓reduceIte,
        ctResidues, hgal0]
      exact rnsHybridKeySwitchResidues_eq B hcop_t autk (ct.mapAut g hg)
    | succ d =>
      simp only [rnsHybridAutomorphKeySwitchResidues, rnsBasis_list_prod B, Nat.succ_ne_zero,
        ↓reduceIte, ctResidues,
        galoisAutomorphResidues_mod_polyResidues (fun _ => B.Q_ne_zero) g hg]
      exact rnsHybridKeySwitchResidues_eq B hcop_t autk (ct.mapAut g hg)
  · simp only [rnsHybridAutomorphKeySwitchResidues, rnsHybridKeySwitchResidues,
      rnsBasis_list_prod B, show Nat.gcd t B.Q ≠ 1 from hcopQ, ↓reduceIte,
      rnsHybridAutomorphKeySwitch]
    exact ctResidues_zero_eq_replicate

/-! ### 5. Uniform Polynomial-Time Turing Machine Certificates -/

private theorem computableInPolyTime_min_size {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {x : α → ℤ}
    (hk : ComputableInPolyTime k enc encNat)
    (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => min (k a) (x a).natAbs.size) enc encUnary := by
  have hsz : ComputableInPolyTime (fun a => (x a).natAbs.size) enc encUnary := by realize_ppt
  exact (ComputableInPolyTime.binary_min_unary' hsz hk).of_enc_eq fun a => by rw [Nat.min_comm]

/-- `signedShiftQuot` is computable in polynomial time with binary `shift` and `x`. -/
@[fun_prop]
theorem computableInPolyTime_signedShiftQuot {α : Type} {enc : α ↪ List Bool}
    {shift : α → ℕ} {x : α → ℤ}
    (hshift : ComputableInPolyTime shift enc encNat)
    (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => signedShiftQuot (shift a) (x a)) enc encIntBin := by
  have _ : ComputableInPolyTime (fun a => 2 ^ min (shift a) (x a).natAbs.size) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_min_size hshift hx)
  unfold signedShiftQuot
  realize_ppt

private theorem computableInPolyTime_signedBalancedDigit_ge2 {α : Type} {enc : α ↪ List Bool}
    {b j : α → ℕ} {x : α → ℤ}
    (hb : ComputableInPolyTime b enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a =>
      let b' := min (b a) (x a).natAbs.size
      let jb' := min (j a * b') (2 * (x a).natAbs.size)
      let B : ℕ := 2 ^ b'
      let Bj : ℕ := 2 ^ jb'
      let h : ℕ := 2 ^ (b' - 1) - 1
      let g : ℕ := (Bj - 1) / (B - 1)
      let q : ℤ := (x a + (h : ℤ) * (g : ℤ)) / (Bj : ℤ)
      valMinAbsResidue B (q.emod (B : ℤ)).toNat) enc encIntBin := by
  have hsz : ComputableInPolyTime (fun a => (x a).natAbs.size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.intBin_natAbs.comp hx)
  have hb' := computableInPolyTime_min_size hb hx
  have h2sz : ComputableInPolyTime (fun a => 2 * (x a).natAbs.size) enc encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsz
  have hjb : ComputableInPolyTime (fun a => j a * min (b a) (x a).natAbs.size) enc encNat :=
    ComputableInPolyTime.binary_mul' hj (ComputableInPolyTime.unary_to_binary.comp hb')
  have hminjb : ComputableInPolyTime
      (fun a => min (j a * min (b a) (x a).natAbs.size) (2 * (x a).natAbs.size)) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' h2sz hjb).of_enc_eq fun a => by rw [Nat.min_comm]
  have hB : ComputableInPolyTime (fun a => 2 ^ min (b a) (x a).natAbs.size) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hb'
  have hBj : ComputableInPolyTime
      (fun a => 2 ^ min (j a * min (b a) (x a).natAbs.size) (2 * (x a).natAbs.size)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hminjb
  have hsub1 : ComputableInPolyTime (fun a => min (b a) (x a).natAbs.size - 1) enc encUnary :=
    ComputableInPolyTime.unary_sub' hb' (ComputableInPolyTime.const 1)
  have hh : ComputableInPolyTime (fun a => 2 ^ (min (b a) (x a).natAbs.size - 1) - 1)
      enc encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_two_pow.comp hsub1) (ComputableInPolyTime.const 1)
  have hg : ComputableInPolyTime (fun a =>
      (2 ^ min (j a * min (b a) (x a).natAbs.size) (2 * (x a).natAbs.size) - 1) /
        (2 ^ min (b a) (x a).natAbs.size - 1)) enc encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub' hBj (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_sub' hB (ComputableInPolyTime.const 1))
  have hq : ComputableInPolyTime (fun a =>
      (x a + ((2 ^ (min (b a) (x a).natAbs.size - 1) - 1 : ℕ) : ℤ) *
        (((2 ^ min (j a * min (b a) (x a).natAbs.size) (2 * (x a).natAbs.size) - 1) /
          (2 ^ min (b a) (x a).natAbs.size - 1) : ℕ) : ℤ)) /
        ((2 ^ min (j a * min (b a) (x a).natAbs.size) (2 * (x a).natAbs.size) : ℕ) : ℤ))
      enc encIntBin := by
    realize_ppt
  dsimp only
  realize_ppt

/-- `signedBalancedDigit` is computable in polynomial time with binary `b`, `j`, and `x`. -/
@[fun_prop]
theorem computableInPolyTime_signedBalancedDigit {α : Type} {enc : α ↪ List Bool}
    {b j : α → ℕ} {x : α → ℤ}
    (hb : ComputableInPolyTime b enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => signedBalancedDigit (b a) (j a) (x a)) enc encIntBin := by
  have _ : ComputableInPolyTime (fun a => 2 ^ min (j a) (x a).natAbs.size) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_min_size hj hx)
  have hge2 := computableInPolyTime_signedBalancedDigit_ge2 hb hj hx
  have hb1 : ComputableInPolyTime (fun a =>
      if (x a).natAbs.size ≤ j a then (if x a < 0 then (1 : ℤ) else 0)
      else valMinAbsResidue 2 ((x a / (2 ^ min (j a) (x a).natAbs.size : ℕ)).emod 2).toNat)
      enc encIntBin := by
    realize_ppt
  have hc1 : ComputableInPolyTime (fun a => decide ((x a).natAbs.size < b a)) enc encBool := by
    realize_ppt
  have hc2 : ComputableInPolyTime
      (fun a => decide (((x a).natAbs.size + b a - 1) / b a < j a)) enc encBool := by
    realize_ppt
  have hb0c : ComputableInPolyTime (fun a => decide (b a = 0)) enc encBool := by realize_ppt
  have hb1c : ComputableInPolyTime (fun a => decide (b a = 1)) enc encBool := by realize_ppt
  have hj0 : ComputableInPolyTime (fun a => if j a = 0 then x a else 0) enc encIntBin := by
    realize_ppt
  have hgt1_b : ComputableInPolyTime (fun a =>
      if decide ((x a).natAbs.size < b a) = true then (if j a = 0 then x a else 0)
      else if decide (((x a).natAbs.size + b a - 1) / b a < j a) = true then 0
      else
        let b' := min (b a) (x a).natAbs.size
        let jb' := min (j a * b') (2 * (x a).natAbs.size)
        let B : ℕ := 2 ^ b'
        let Bj : ℕ := 2 ^ jb'
        let h : ℕ := 2 ^ (b' - 1) - 1
        let g : ℕ := (Bj - 1) / (B - 1)
        let q : ℤ := (x a + (h : ℤ) * (g : ℤ)) / (Bj : ℤ)
        valMinAbsResidue B (q.emod (B : ℤ)).toNat) enc encIntBin :=
    ComputableInPolyTime.ite hc1 hj0
      (ComputableInPolyTime.ite hc2 (ComputableInPolyTime.const 0) hge2)
  exact (ComputableInPolyTime.ite hb0c (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.ite hb1c hb1 hgt1_b)).of_enc_eq fun a => by
    simp only [signedBalancedDigit, decide_eq_true_eq]

/-- `signedPolyDecompResidues` is computable in polynomial time with unary `d`, `ℓ` and binary `q`,
`b`. -/
@[fun_prop]
theorem computableInPolyTime_signedPolyDecompResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => signedPolyDecompResidues (d x) (q x) (b x) (ℓ x) (p x))
      enc encPolyVecResidues := by
  unfold signedPolyDecompResidues
  realize_ppt

/-- `approxSignedPolyDecompResidues` is computable in polynomial time with unary `d`, `ℓ` and
binary `q`, `b`, `shift`. -/
@[fun_prop]
theorem computableInPolyTime_approxSignedPolyDecompResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ shift : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => approxSignedPolyDecompResidues (d x) (q x) (b x) (ℓ x) (shift x) (p x))
      enc encPolyVecResidues := by
  unfold approxSignedPolyDecompResidues
  realize_ppt

/-- `keySwitchSignedResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_keySwitchSignedResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => keySwitchSignedResidues (d x) (q x) (b x) (ℓ x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [keySwitchSignedResidues]

/-- `keySwitchApproxSignedResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `shift`. -/
@[fun_prop]
theorem computableInPolyTime_keySwitchApproxSignedResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ shift : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => keySwitchApproxSignedResidues (d x) (q x) (b x) (ℓ x) (shift x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [keySwitchApproxSignedResidues]

/-- `modDownPolyResidues` is computable in polynomial time with unary `d` and binary `t`, `P`,
`Q`. -/
@[fun_prop]
theorem computableInPolyTime_modDownPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d t P Q : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => modDownPolyResidues (d x) (t x) (P x) (Q x) (p x))
      enc (encList encNat) := by
  realize_ppt [modDownPolyResidues]

/-- `hybridKeySwitchWithResidues` is computable in polynomial time with unary `d` and binary `t`,
`P`, `Q`. -/
@[fun_prop]
theorem computableInPolyTime_hybridKeySwitchWithResidues {α : Type} {enc : α ↪ List Bool}
    {d t P Q : α → ℕ} {u : α → List (List ℕ)} {ksk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hu : ComputableInPolyTime u enc encPolyVecResidues)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => hybridKeySwitchWithResidues (d x) (t x) (P x) (Q x) (u x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [hybridKeySwitchWithResidues]

/-- `hybridKeySwitchResidues` is computable in polynomial time with unary `d` and binary `t`, `b`,
`ℓ`, `P`, `Q`. -/
@[fun_prop]
theorem computableInPolyTime_hybridKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t b ℓ P Q : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => hybridKeySwitchResidues (d x) (t x) (b x) (ℓ x) (P x) (Q x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [hybridKeySwitchResidues]

/-- `hybridKeySwitchSingleResidues` is computable in polynomial time with unary `d` and binary `t`,
`P`, `Q`. -/
@[fun_prop]
theorem computableInPolyTime_hybridKeySwitchSingleResidues {α : Type} {enc : α ↪ List Bool}
    {d t P Q : α → ℕ} {ksk ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hksk : ComputableInPolyTime ksk enc encCtResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => hybridKeySwitchSingleResidues (d x) (t x) (P x) (Q x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [hybridKeySwitchSingleResidues]

/-- `rnsDigitDecompResidues` is computable in polynomial time with unary `d` and binary `M` and
`qs`. -/
@[fun_prop]
theorem computableInPolyTime_rnsDigitDecompResidues {α : Type} {enc : α ↪ List Bool}
    {d M : α → ℕ} {qs p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hM : ComputableInPolyTime M enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => rnsDigitDecompResidues (d x) (M x) (qs x) (p x))
      enc encPolyVecResidues := by
  have _ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  realize_ppt [rnsDigitDecompResidues]

/-- `rnsHybridKeySwitchResidues` is computable in polynomial time with unary `d` and binary `t`,
`P`, `qs`. -/
@[fun_prop]
theorem computableInPolyTime_rnsHybridKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t P : α → ℕ} {qs : α → List ℕ} {ksk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rnsHybridKeySwitchResidues (d x) (t x) (P x) (qs x) (ksk x) (ct x))
      enc encCtResidues := by
  have hQ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  have _ : ComputableInPolyTime (fun x => Nat.gcd (t x) (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_gcd' ht hQ
  realize_ppt [rnsHybridKeySwitchResidues]

/-- `rnsHybridRelinResidues` is computable in polynomial time with unary `d` and binary `t`, `P`,
`qs`. -/
@[fun_prop]
theorem computableInPolyTime_rnsHybridRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d t P : α → ℕ} {qs : α → List ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {qct : α → List ℕ × List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hqct : ComputableInPolyTime qct enc encQuadCtResidues) :
    ComputableInPolyTime
      (fun x => rnsHybridRelinResidues (d x) (t x) (P x) (qs x) (rlk x) (qct x))
      enc encCtResidues := by
  have hQ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  have _ : ComputableInPolyTime (fun x => Nat.gcd (t x) (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_gcd' ht hQ
  realize_ppt [rnsHybridRelinResidues]

/-- `rnsHybridAutomorphKeySwitchResidues` is computable in polynomial time with unary `d` and binary
`t`, `P`, `g`, `qs`. -/
@[fun_prop]
theorem computableInPolyTime_rnsHybridAutomorphKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t P g : α → ℕ} {qs : α → List ℕ} {autk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hg : ComputableInPolyTime g enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hautk : ComputableInPolyTime autk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rnsHybridAutomorphKeySwitchResidues (d x) (t x) (P x) (g x) (qs x) (autk x) (ct x))
      enc encCtResidues := by
  have _ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  have hg' : ComputableInPolyTime
      (fun x => if d x = 0 then 1 else g x % (2 * d x)) enc encUnary := by
    have hmin : (fun x => if d x = 0 then 1 else g x % (2 * d x)) =
        fun x => if d x = 0 then 1 else min (2 * d x) (g x % (2 * d x)) := by
      funext x
      by_cases hdx : d x = 0
      · simp [hdx]
      · simp only [hdx, ↓reduceIte]
        exact (Nat.min_eq_right
          (Nat.mod_lt (g x) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hdx))).le).symm
    rw [hmin]
    have h2d : ComputableInPolyTime (fun x => 2 * d x) enc encUnary := by fun_prop
    have hmod : ComputableInPolyTime (fun x => g x % (2 * d x)) enc encNat :=
      ComputableInPolyTime.binary_mod' hg (ComputableInPolyTime.unary_to_binary.comp h2d)
    have hcap : ComputableInPolyTime (fun x => min (2 * d x) (g x % (2 * d x))) enc encUnary :=
      ComputableInPolyTime.binary_min_unary' h2d hmod
    realize_ppt
  unfold rnsHybridAutomorphKeySwitchResidues
  dsimp only
  realize_ppt

/-! ### 6. Closed Nonzero and Boundary Witnesses -/

private def witHB : RNSBasis 2 where
  q := ![7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

-- W1: Nonzero `d = 2`, `B = [7, 11]` (`Q = 77`), `P = 13`, `t = 5` exercising signed balanced
-- (`b = 2`, `ℓ = 2`, `shift = 2`), hybrid (`b = 3`, `ℓ = 2`), single-hybrid, RNS-hybrid KS,
-- RNS-hybrid relin, and RNS-hybrid odd Galois substitution (`g = 3`).
private example :
    let B := witHB
    let p64 : Negacyclic (ZMod 64) 2 := Negacyclic.ofCoeffs ![14, 39]
    let ct64 : Ciphertext 2 64 := ⟨p64, Negacyclic.ofCoeffs ![7, 19]⟩
    let ksk64 : KeySwitchKey 2 64 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![3, 2], Negacyclic.ofCoeffs ![1, 5]⟩,
         ⟨Negacyclic.ofCoeffs ![4, 7], Negacyclic.ofCoeffs ![2, 9]⟩]⟩
    let ct77 : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![13, 59], Negacyclic.ofCoeffs ![7, 41]⟩
    let qct77 : QuadCiphertext (ZMod B.Q) 2 :=
      ⟨Negacyclic.ofCoeffs ![3, 19], Negacyclic.ofCoeffs ![5, 29], Negacyclic.ofCoeffs ![11, 43]⟩
    let kskQP : KeySwitchKey 2 (B.Q * 13) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![5, 11]⟩,
         ⟨Negacyclic.ofCoeffs ![7, 13], Negacyclic.ofCoeffs ![17, 19]⟩]⟩
    let hg : Odd 3 := by decide
    signedPolyDecompResidues 2 64 2 2 (polyResidues p64.coeffs) =
        polyVecResidues (fun j => (castPoly (q := 64) (signedPolyDecomp 2 2 p64 j)).coeffs) ∧
      approxSignedPolyDecompResidues 2 64 2 2 2 (polyResidues p64.coeffs) =
        polyVecResidues
          (fun j => (castPoly (q := 64) (approxSignedPolyDecomp 2 2 2 p64 j)).coeffs) ∧
      keySwitchSignedResidues 2 64 2 2 (kskResidues ksk64) (ctResidues ct64) =
        ctResidues (keySwitchSigned 2 2 ksk64 ct64) ∧
      keySwitchApproxSignedResidues 2 64 2 2 2 (kskResidues ksk64) (ctResidues ct64) =
        ctResidues (keySwitchApproxSigned 2 2 2 ksk64 ct64) ∧
      hybridKeySwitchResidues 2 5 3 2 13 B.Q (kskResidues kskQP) (ctResidues ct77) =
        ctResidues (hybridKeySwitch 5 3 2 13 kskQP ct77) ∧
      hybridKeySwitchSingleResidues 2 5 13 B.Q (ctResidues (kskQP.entries 0)) (ctResidues ct77) =
        ctResidues (hybridKeySwitchSingle 5 13 (kskQP.entries 0) ct77) ∧
      rnsHybridKeySwitchResidues 2 5 13 (List.ofFn B.q) (kskResidues kskQP) (ctResidues ct77) =
        ctResidues (rnsHybridKeySwitch B 5 13 kskQP ct77) ∧
      rnsHybridRelinResidues 2 5 13 (List.ofFn B.q) (kskResidues kskQP) (quadCtResidues qct77) =
        ctResidues (rnsHybridRelin B 5 13 kskQP qct77) ∧
      rnsHybridAutomorphKeySwitchResidues 2 5 13 3 (List.ofFn B.q) (kskResidues kskQP)
          (ctResidues ct77) =
        ctResidues (rnsHybridAutomorphKeySwitch B 5 13 3 hg kskQP ct77) := by
  intro B p64 ct64 ksk64 ct77 qct77 kskQP hg
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  refine ⟨signedPolyDecompResidues_eq 2 2 p64,
    approxSignedPolyDecompResidues_eq 2 2 2 p64,
    keySwitchSignedResidues_eq 2 ksk64 ct64,
    keySwitchApproxSignedResidues_eq 2 2 ksk64 ct64,
    hybridKeySwitchResidues_eq (fun _ _ _ _ _ _ => by decide) kskQP ct77,
    hybridKeySwitchSingleResidues_eq (fun _ _ _ _ => by decide) (kskQP.entries 0) ct77,
    rnsHybridKeySwitchResidues_eq B (fun _ _ _ _ => by decide) kskQP ct77,
    rnsHybridRelinResidues_eq B (fun _ _ _ _ => by decide) kskQP qct77,
    rnsHybridAutomorphKeySwitchResidues_eq B 3 hg (fun _ _ _ _ => by decide) kskQP ct77⟩

-- W2: Boundary cases (`d = 0`, `k = 0`, `ℓ = 0`, `b = 0`, `P = 0`, `P = 1`, `t = 0`, `t = 1`,
-- `Q * P ∣ t`, non-coprime `(t, Q)` fail-closed branch), including concrete `decide` checks of
-- `signedPolyDecompResidues` at `b = 1` (negative tie) and `b = 100` (huge binary bit-width).
private example :
    let B0 : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let ct0 : Ciphertext 0 13 := ⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩
    let p77 : Negacyclic (ZMod 77) 2 := Negacyclic.ofCoeffs ![13, 64]
    let p26 : Negacyclic (ZMod (13 * 2)) 2 := Negacyclic.ofCoeffs ![5, 7]
    signedPolyDecompResidues 2 77 1 5 (polyResidues p77.coeffs) =
        [[1, 1], [0, 1], [1, 0], [1, 0], [0, 1]] ∧
      signedPolyDecompResidues 2 77 100 2 (polyResidues p77.coeffs) = [[13, 64], [0, 0]] ∧
      signedPolyDecompResidues 2 77 0 2 (polyResidues p77.coeffs) = [[0, 0], [0, 0]] ∧
      signedPolyDecompResidues 0 77 2 2 [] = [[], []] ∧
      signedPolyDecompResidues 2 77 2 0 [13, 64] = [] ∧
      modDownPolyResidues 0 2 2 1 [] = [] ∧
      modDownPolyResidues 2 2 0 13 [5, 7] = [0, 0] ∧
      modDownPolyResidues 2 26 2 13 (polyResidues p26.coeffs) =
        polyResidues (modDownPoly 26 2 13 p26).coeffs ∧
      rnsDigitDecompResidues 2 1 [] [13, 64] = [] ∧
      rnsHybridKeySwitchResidues 0 2 2 (List.ofFn B0.q) [] ([], []) = ([], []) ∧
      rnsHybridKeySwitchResidues 2 17 2 [17, 19] [([1, 2], [3, 4]), ([5, 6], [7, 8])]
          ([9, 10], [11, 12]) = ([0, 0], [0, 0]) ∧
      rnsHybridRelinResidues 2 17 2 [17, 19] [([1, 2], [3, 4]), ([5, 6], [7, 8])]
          ([9, 10], [11, 12], [13, 14]) = ([0, 0], [0, 0]) ∧
      rnsHybridAutomorphKeySwitchResidues 2 17 2 3 [17, 19] [([1, 2], [3, 4]), ([5, 6], [7, 8])]
          ([9, 10], [11, 12]) = ([0, 0], [0, 0]) ∧
      hybridKeySwitchResidues 2 4 0 1 2 13 [([1, 2], [3, 4])] ([5, 6], [7, 8]) = ([0, 0], [7, 8]) ∧
      hybridKeySwitchResidues 2 0 2 0 1 13 [] ([1, 2], [3, 4]) = ([0, 0], [3, 4]) ∧
      hybridKeySwitchResidues 2 1 2 0 1 13 [] ([1, 2], [3, 4]) = ([0, 0], [3, 4]) ∧
      hybridKeySwitchResidues 0 2 2 0 2 13 [] (ctResidues ct0) = ([], []) := by
  intro B0 ct0 p77 p26
  let ct1 : Ciphertext 2 13 := ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩
  have hct1 : ctResidues ct1 = ([1, 2], [3, 4]) := by decide
  have hz1 : ∀ x : ZMod 1, x.valMinAbs = 0 := fun x => by
    rw [Subsingleton.elim x 0, ZMod.valMinAbs_zero]
  have h0ℓ (t : ℕ) : hybridKeySwitchResidues 2 t 2 0 1 13 [] ([1, 2], [3, 4]) =
      ([0, 0], [3, 4]) := by
    rw [← hct1, ← show kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 2 (13 * 1) 0) = [] from rfl,
      hybridKeySwitchResidues_eq (fun _ _ _ hℓ _ _ => absurd rfl hℓ)]
    simp only [ctResidues, hybridKeySwitch, hybridKeySwitchWith, keySwitchWith, modDownPoly,
      bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta, Nat.reduceMul,
      Finset.univ_eq_empty, Finset.sum_empty, Ciphertext.body_zero, sub_self, hz1, mul_zero,
      add_zero, Nat.cast_one, Int.ediv_one, ct1]
    decide
  have hb0 : hybridKeySwitchResidues 2 4 0 1 2 13 [([1, 2], [3, 4])] ([5, 6], [7, 8]) =
      ([0, 0], [7, 8]) := by
    let k1 : KeySwitchKey 2 (13 * 2) 1 :=
      ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩⟩
    let ct2 : Ciphertext 2 13 := ⟨Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]⟩
    have hpd0 : ∀ j : Fin 1, polyDecomp 0 1 ct2.mask j = 0 := fun j => by
      ext i
      simp [coeffs_polyDecomp]
    have hmd0 : modDownPoly 4 2 13 (0 : Negacyclic (ZMod (13 * 2)) 2) = 0 := by
      ext i
      simp [modDownPoly, bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta]
    rw [← show kskResidues k1 = [([1, 2], [3, 4])] by decide,
      ← show ctResidues ct2 = ([5, 6], [7, 8]) by decide,
      hybridKeySwitchResidues_eq (fun _ _ _ _ hb _ => absurd rfl hb)]
    simp only [ctResidues, hybridKeySwitch, hybridKeySwitchWith, keySwitchWith, hpd0, map_zero,
      zero_mul, Finset.sum_const_zero, neg_zero, Ciphertext.body_zero, sub_self, hmd0, add_zero,
      Negacyclic.coeffs_zero, ct2]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    modDownPolyResidues_eq (fun _ _ _ hnd => absurd (by decide) hnd) p26,
    by decide, by decide, by decide, by decide, by decide, hb0, h0ℓ 0, h0ℓ 1, by decide⟩

-- Degenerate agreements and `≠` separations for `polyDecompResidues_cast_eq`:
-- `Q' = 0` at `Q = 2`, `b = 0` at `Q = 0, Q' = 1`, `d = 0`, `ℓ = 0`, and non-agreements at
-- `d = ℓ = b = 1, Q = 0, Q' = 1` and `d = ℓ = b = 1, Q = 2, Q' = 1`.
private example :
    let a0 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
    let a2 : Negacyclic (ZMod 2) 1 := Negacyclic.ofCoeffs ![1]
    let z0 : Negacyclic (ZMod 0) 0 := Negacyclic.ofCoeffs Fin.elim0
    polyDecompResidues 1 2 1 1 (polyResidues a2.coeffs) =
        polyVecResidues (fun j => (castPoly (q := 0) (polyDecomp 1 1 a2 j)).coeffs) ∧
      polyDecompResidues 1 0 0 1 (polyResidues a0.coeffs) =
        polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 0 1 a0 j)).coeffs) ∧
      polyDecompResidues 0 0 1 1 (polyResidues z0.coeffs) =
        polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 1 1 z0 j)).coeffs) ∧
      polyDecompResidues 1 0 1 0 (polyResidues a0.coeffs) =
        polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 1 0 a0 j)).coeffs) ∧
      polyDecompResidues 1 0 1 1 (polyResidues a0.coeffs) ≠
        polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 1 1 a0 j)).coeffs) ∧
      polyDecompResidues 1 2 1 1 (polyResidues a2.coeffs) ≠
        polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 1 1 a2 j)).coeffs) := by
  intro a0 a2 z0
  have h1 (q : ℕ) (a : Negacyclic (ZMod q) 1) :
      polyVecResidues (fun j => (castPoly (q := 1) (polyDecomp 1 1 a j)).coeffs) = [[0]] := by
    simp [polyVecResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
  refine ⟨polyDecompResidues_cast_eq (fun _ _ _ h => absurd rfl h)
      (fun _ _ _ h => absurd rfl h) a2,
    polyDecompResidues_cast_eq (fun _ _ h _ => absurd rfl h)
      (fun _ _ h _ => absurd rfl h) a0,
    polyDecompResidues_cast_eq (fun h _ _ _ => absurd rfl h)
      (fun h _ _ _ => absurd rfl h) z0,
    polyDecompResidues_cast_eq (fun _ h _ _ => absurd rfl h)
      (fun _ h _ _ => absurd rfl h) a0, ?_, ?_⟩
  · rw [h1 0 a0, show polyDecompResidues 1 0 1 1 (polyResidues a0.coeffs) = [[1]] by decide]
    decide
  · rw [h1 2 a2, show polyDecompResidues 1 2 1 1 (polyResidues a2.coeffs) = [[1]] by decide]
    decide

end Cslib.Crypto.RLWE
