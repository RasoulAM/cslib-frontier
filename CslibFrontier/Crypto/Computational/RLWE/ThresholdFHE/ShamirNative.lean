/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.DecryptNative
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Lagrange
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Shamir Threshold BFV and BGV Decryption

Provides full-input uniform polynomial-time native `List ℕ` realizations, exact semantic
equivalences, and `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the
coalition-independent `(k + 1)`-of-`n` Shamir threshold BFV and BGV decryption operations in
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean`, reusing
`ThresholdFHE.partialScaledResidues`, `ThresholdFHE.combineResidues`, `BFV.bfvDecryptResidues`,
`BGV.bgvDecryptResidues`, `ThresholdRSA.lagrangeIntList`, `BinaryGcd.modInv`, `scaleResidues`,
`padResidues`, and `encCtResidues` (background: [Shamir1979], [Shoup2000Threshold],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[FanVercauteren2012]):

1. **Shamir partial decryption (`shamirPartialResidues`, `shamirPartialsZip`)**: scales party `i`'s
   share by `n! % q` and delegates directly to `partialScaledResidues`; `shamirPartialsZip` maps
   it linearly across `shares.zip e_sm` (padding `e_sm` with `[]`).
   `shamirPartialResidues_eq` agrees under `d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q`, and
   `shamirPartialsZip_eq` also gates on `n ≠ 0 →` (including `d = 0`, `n = 0`, and
   `d = 1, scale = 0, q = 0`).
2. **Integer-Lagrange combination (`shamirCombineResidues`)**: caps coalition indices by unary `n`
   via `min j n` so `coalition` remains binary while `ThresholdRSA.lagrangeIntList` and
   `partials.getD` run in unary, scales `ct.2` by `(n! ^ 2) % q`, and delegates to
   `combineResidues`. Agrees under `d ≠ 0 → S.Nonempty → 0 < q` with coalition hypotheses gated on
   `q ≠ 1` (`hS`) and `1 < q ∧ S.Nonempty` (`hnodup`, `hbound`).
3. **Threshold BFV and BGV decryption (`shamirBfvDecryptResidues`, `shamirBgvDecryptResidues`)**:
   delegates directly to `BFV.bfvDecryptResidues` and `BGV.bgvDecryptResidues` on
   `shamirCombineResidues` and scales by `BinaryGcd.modInv (n! ^ 2 % t) t` (using `1` when
   `t = 0`, where `Nat.Coprime (n!) 0` forces `n! = 1`) modulo `t`.
   `shamirBfvDecryptResidues_eq` requires no modulus guard, with coalition hypotheses gated on
   `d ≠ 0 → 1 < t → 1 < q` (including `d = 0`, `t = 0`, `t = 1`, `q = 0`, `q = 1`, `n = 0`, and
   `S = ∅`); `shamirBgvDecryptResidues_eq` holds under
   `d ≠ 0 → t ≠ 1 → (S.Nonempty ∨ 2 < t) → 0 < q`.

## Scope

Reuses `encCtResidues`, `encPolyVecResidues`, `encList encNat`, and `encList encIntBin` directly
(no new encoding abbreviations). Only ring degree `d` and party count `n` are encoded in unary
`encUnary`; moduli `t, q`, scale `scale`, coalition indices `coalition`, polynomials, shares, and
ciphertexts use binary encodings (`min i n` converts coalition lookups and Lagrange arguments into
unary via `ComputableInPolyTime.binary_min_unary'`). All definitions are computable. Noise bounds,
smudging simulation, Shamir sharing, and security reductions belong to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Shamir.lean` and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ShamirThresholdFHE.lean`.

Wired into `CslibFrontier/Crypto/Computational/RLWE/PublicKey/ShamirPipelineNative.lean` and
registered under `shamir-threshold-native` in the results registry.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirPartialResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirPartialsZip`: native `n!`-scaled Shamir partial share and
  linear share-noise zip mapper.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCombineResidues`: native integer-Lagrange share combiner.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecryptResidues`: native Shamir BFV and BGV decryption.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirPartialResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirPartialsZip_eq`: agreement under
  `d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q` (with `n ≠ 0 →` for `shamirPartialsZip_eq`).
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCombineResidues_eq`: agreement under
  `d ≠ 0 → S.Nonempty → 0 < q` (with `1 < q`, `S.Nonempty` coalition guards).
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecryptResidues_eq`: no-modulus-guard BFV agreement
  (coalition guards gated on `1 < t`) and BGV agreement under
  `d ≠ 0 → t ≠ 1 → (S.Nonempty ∨ 2 < t) → 0 < q`.
* `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirPartialResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirPartialsZip`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirCombineResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBfvDecryptResidues`,
  `Cslib.Crypto.RLWE.ThresholdFHE.computableInPolyTime_shamirBgvDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.
* `Cslib.Crypto.RLWE.ThresholdFHE.scaleResidues_inv_factorial_sq`: scales a canonical mod-`t`
  residue list by `(n! ^ 2)⁻¹` modulo `t` (using `1` when `t = 0`).

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT 2012,
  LNCS 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology –
  CRYPTO 2018, LNCS 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], Advances in Cryptology –
  EUROCRYPT 2000, LNCS 1807, pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.ThresholdRSA Turing.MultiTapeTM

/-! ### 1. Native Shamir Threshold Decryption Operations -/

/-- Native residue-list realization of `shamirPartial`, scaling party `i`'s secret share by
`n! % q` and delegating directly to `partialScaledResidues`. -/
@[expose] def shamirPartialResidues (d q n : ℕ) (scale : ℤ) (ct : List ℕ × List ℕ)
    (s_i : List ℕ) (e_sm : List ℤ) : List ℕ :=
  partialScaledResidues d q scale ct (scaleResidues q (Nat.factorial n % q) s_i) e_sm

/-- Linear residue-list realization of partywise `shamirPartial`, zipping `shares` with `e_sm`
padded with `[]` to `shares.length`. -/
@[expose] def shamirPartialsZip (d q n : ℕ) (scale : ℤ) (ct : List ℕ × List ℕ)
    (shares : List (List ℕ)) (e_sm : List (List ℤ)) : List (List ℕ) :=
  let ePad := e_sm ++ List.replicate (shares.length - e_sm.length) []
  (shares.zip ePad).map fun p => shamirPartialResidues d q n scale ct p.1 p.2

/-- Native residue-list realization of `shamirCombine` over a binary party-index list `coalition`
and `Fin n`-aligned partial shares `partials`, capping index lookups and Lagrange arguments with
`min · n` so only `d` and `n` use unary encodings. -/
@[expose] def shamirCombineResidues (d q n : ℕ) (coalition : List ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  let cU := coalition.map fun j => min j n
  let body := scaleResidues q (Nat.factorial n ^ 2 % q) (padResidues d q ct.2)
  let weighted := coalition.map fun i =>
    let w := (lagrangeIntList n cU (min i n) % (q : ℤ)).toNat
    scaleResidues q w (padResidues d q (partials.getD (min i n) []))
  combineResidues d q (List.replicate d 0, body) weighted

/-- Native residue-list realization of `shamirBfvDecrypt`, delegating directly to
`BFV.bfvDecryptResidues` on `shamirCombineResidues` and multiplying by `(n! ^ 2)⁻¹` modulo `t`
(using `1` when `t = 0` since `Nat.Coprime (n!) 0` forces `n! = 1`). -/
@[expose] def shamirBfvDecryptResidues (d t q n : ℕ) (coalition : List ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  let inv := if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial n ^ 2 % t) t
  scaleResidues t inv
    (BFV.bfvDecryptResidues d t q (List.replicate d 0)
      (List.replicate d 0, shamirCombineResidues d q n coalition ct partials))

/-- Native residue-list realization of `shamirBgvDecrypt`, delegating directly to
`BGV.bgvDecryptResidues` on `shamirCombineResidues` and multiplying by `(n! ^ 2)⁻¹` modulo `t`
(using `1` when `t = 0` since `Nat.Coprime (n!) 0` forces `n! = 1`). -/
@[expose] def shamirBgvDecryptResidues (d t q n : ℕ) (coalition : List ℕ) (ct : List ℕ × List ℕ)
    (partials : List (List ℕ)) : List ℕ :=
  let inv := if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial n ^ 2 % t) t
  scaleResidues t inv
    (BGV.bgvDecryptResidues d t q (List.replicate d 0)
      (List.replicate d 0, shamirCombineResidues d q n coalition ct partials))

/-! ### 2. Exact Semantic Equivalences -/

/-- `shamirPartialResidues` agrees with `shamirPartial` on canonical residue lists whenever
`d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q` (including `d = 0`, `n = 0`, and `d = 1, scale = 0, q = 0`).
-/
theorem shamirPartialResidues_eq {d q n : ℕ} (scale : ℤ)
    (hq : d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q)
    (ct : Ciphertext d q) (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    shamirPartialResidues d q n scale (ctResidues ct) (polyResidues s_i.coeffs)
        (List.ofFn e_sm.coeffs) =
      polyResidues (shamirPartial n scale ct s_i e_sm).coeffs := by
  dsimp only [shamirPartialResidues, shamirPartial]
  rw [scaleResidues_polyResidues, ZMod.natCast_mod]
  exact partialScaledResidues_eq scale hq ct ((Nat.factorial n : ZMod q) • s_i) e_sm

/-- `shamirPartialsZip` agrees with partywise `shamirPartial` on canonical residue lists under
`d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q`. -/
theorem shamirPartialsZip_eq {d q n : ℕ} (scale : ℤ)
    (hq : d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q) (ct : Ciphertext d q)
    (shares : Fin n → Negacyclic (ZMod q) d) (e_sm : Fin n → Negacyclic ℤ d) :
    shamirPartialsZip d q n scale (ctResidues ct)
        (List.ofFn fun i => polyResidues (shares i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      List.ofFn fun i => polyResidues (shamirPartial n scale ct (shares i) (e_sm i)).coeffs := by
  dsimp only [shamirPartialsZip]
  simp only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  exact shamirPartialResidues_eq scale (fun hd h => hq hd (by omega) h) ct
    (shares ⟨i, hin⟩) (e_sm ⟨i, hin⟩)

/-- Scaling a canonical mod-`t` residue list by `if t = 0 then 1 else modInv (n! ^ 2 % t) t`
agrees with scalar multiplication by `(n! ^ 2)⁻¹` in `ZMod t` whenever `Nat.Coprime (n!) t`. -/
theorem scaleResidues_inv_factorial_sq {d t n : ℕ}
    (hcop : Nat.Coprime (Nat.factorial n) t) (m : Negacyclic (ZMod t) d) :
    scaleResidues t (if t = 0 then 1 else BinaryGcd.modInv (Nat.factorial n ^ 2 % t) t)
        (polyResidues m.coeffs) =
      polyResidues
        ((((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
          m).coeffs := by
  rw [scaleResidues_polyResidues, Negacyclic.coeffs_smul]
  cases t with
  | zero =>
    have hf : Nat.factorial n = 1 := Nat.factorial_eq_one.mpr (by simpa [Nat.Coprime] using hcop)
    have hsq : ((Nat.factorial n ^ 2 : ℕ) : ZMod 0) = 1 := by
      rw [hf]
      norm_num
    have hu : (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ :
        (ZMod 0)ˣ) : ZMod 0) = 1 := by
      have hv := congrArg Units.val (inv_mul_cancel (ZMod.unitOfCoprime (Nat.factorial n ^ 2)
        (hcop.pow_left 2)))
      simpa only [Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime, hsq, mul_one] using hv
    rw [ite_eq_left rfl, hu]
    simp
  | succ t' =>
    have hcop_sq : Nat.Coprime (Nat.factorial n ^ 2 % (t' + 1)) (t' + 1) := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop.pow_left 2
    rw [ite_eq_right (Nat.succ_ne_zero t'),
      BinaryGcd.natCast_modInv_eq_inv (Nat.succ_pos t') hcop_sq, ZMod.natCast_mod,
      ← ZMod.coe_unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2), ZMod.inv_coe_unit]

private theorem shamirCombineResidues_q1 (d n : ℕ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (partials : List (List ℕ)) :
    shamirCombineResidues d 1 n coalition ct partials = List.replicate d 0 := by
  dsimp only [shamirCombineResidues, combineResidues]
  have hsum : (coalition.map fun i =>
      scaleResidues 1 ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) %
        ((1 : ℕ) : ℤ)).toNat) (padResidues d 1 (partials.getD (min i n) []))).foldl (addResidues 1)
      (List.replicate d 0) = List.replicate d 0 :=
    foldl_addResidues_replicate_zero d 1 _ fun l hl => by
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      exact List.ext_getElem (by simp [scaleResidues, padResidues]) fun _ _ _ => by
        simp [scaleResidues]
  rw [hsum]
  exact List.ext_getElem (by simp [subResidues, scaleResidues, padResidues]) fun _ _ _ => by
    simp [subResidues]

private theorem shamirCombineResidues_empty_eq {d q n : ℕ} {coalition : List ℕ}
    (hout : ∀ i ∈ coalition, n ≤ i) (ct : Ciphertext d q)
    (partials : Fin n → Negacyclic (ZMod q) d) :
    shamirCombineResidues d q n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (shamirCombine (∅ : Finset (Fin n)) ct partials).coeffs := by
  have hsum : (coalition.map fun i =>
      scaleResidues q ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) %
        (q : ℤ)).toNat)
        (padResidues d q ((List.ofFn fun j => polyResidues (partials j).coeffs).getD
          (min i n) []))).foldl (addResidues q) (List.replicate d 0) = List.replicate d 0 :=
    foldl_addResidues_replicate_zero d q _ fun l hl => by
      rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
      rw [Nat.min_eq_right (hout i hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp), Option.getD_none]
      exact List.ext_getElem (by simp [scaleResidues, padResidues]) fun _ _ _ => by
        simp [scaleResidues, padResidues]
  dsimp only [shamirCombineResidues, shamirCombine, combine, combineResidues, ctResidues]
  rw [hsum]
  simp only [Finset.sum_empty, sub_zero]
  cases q with
  | zero =>
    refine List.ext_getElem (by simp [subResidues, padResidues, polyResidues]) fun j hj _ => ?_
    have hjd : j < d := by simpa [subResidues, padResidues, polyResidues] using hj
    simp only [subResidues, padResidues, scaleResidues, polyResidues, List.getElem_map,
      List.getElem_zip, List.getElem_range, List.getElem_replicate, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hjd,
      Option.map_some, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some,
      Nat.mod_zero, Nat.cast_zero, sub_zero, Int.emod_zero, Int.toNat_natCast,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    simp only [padResidues_polyResidues, scaleResidues_polyResidues, ZMod.natCast_mod,
      Negacyclic.coeffs_smul]
    refine List.ext_getElem (by simp [subResidues, polyResidues]) fun j hj _ => ?_
    have hjd : j < d := by simpa [subResidues, polyResidues] using hj
    have hv := ZMod.val_lt ((((Nat.factorial n ^ 2 : ℕ) : ZMod (q' + 1)) • ct.body.coeffs)
      ⟨j, hjd⟩)
    simp only [subResidues, polyResidues, List.getElem_map, List.getElem_zip,
      List.getElem_replicate, List.getElem_ofFn, Nat.cast_zero, sub_zero]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hv), Int.toNat_natCast]

private theorem shamirCombine_weighted_eq {d q n : ℕ} [NeZero q] {coalition : List ℕ}
    {S : Finset (Fin n)} (hnd : coalition.Nodup) (hb : ∀ i ∈ coalition, i < n)
    (hSm : ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition) (partials : Fin n → Negacyclic (ZMod q) d) :
    (coalition.map fun i =>
      scaleResidues q ((lagrangeIntList n (coalition.map fun j => min j n) (min i n) %
        (q : ℤ)).toNat)
        (padResidues d q ((List.ofFn fun j => polyResidues (partials j).coeffs).getD
          (min i n) []))) =
    List.ofFn fun idx : Fin coalition.length =>
      polyResidues (((Protocols.ThresholdRSA.lagrangeInt n S
        ⟨coalition[idx.val], hb _ (List.getElem_mem idx.isLt)⟩ : ZMod q) •
          partials ⟨coalition[idx.val], hb _ (List.getElem_mem idx.isLt)⟩)).coeffs := by
  have hcU : coalition.map (fun j => min j n) = coalition :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp [Nat.min_eq_left (hb _ (List.getElem_mem (by simpa using hj))).le]
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hlt : idx < coalition.length := by simpa using hidx
  have hi_lt : coalition[idx] < n := hb _ (List.getElem_mem hlt)
  simp only [List.getElem_map, List.getElem_ofFn, hcU, Nat.min_eq_left hi_lt.le,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi_lt, ↓reduceDIte, Option.getD_some,
    padResidues_polyResidues, scaleResidues_polyResidues]
  have hcast : (((lagrangeIntList n coalition coalition[idx] % (q : ℤ)).toNat : ℕ) : ZMod q) =
      (Protocols.ThresholdRSA.lagrangeInt n S ⟨coalition[idx], hi_lt⟩ : ZMod q) := by
    rw [← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne q))),
      show ((lagrangeIntList n coalition coalition[idx] % (q : ℤ) : ℤ) : ZMod q) =
        (lagrangeIntList n coalition coalition[idx] : ZMod q) by
        rw [Int.emod_def]
        push_cast
        simp]
    exact congrArg (Int.cast (R := ZMod q))
      (lagrangeIntList_eq hnd hb hSm ⟨coalition[idx], hi_lt⟩)
  rw [hcast]
  rfl

/-- `shamirCombineResidues` agrees with `shamirCombine` on canonical residue lists whenever
`d ≠ 0 → S.Nonempty → 0 < q`, with `hnodup`/`hbound` gated on `1 < q` and `S.Nonempty` and `hS`
gated on `q ≠ 1`. -/
theorem shamirCombineResidues_eq {d q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hq : d ≠ 0 → S.Nonempty → 0 < q)
    (hnodup : d ≠ 0 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    shamirCombineResidues d q n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (shamirCombine S ct partials).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirCombineResidues, combineResidues, subResidues, padResidues, polyResidues]
  · by_cases hq1 : q = 1
    · subst hq1
      rw [shamirCombineResidues_q1]
      exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
    · by_cases hne : S.Nonempty
      · have hpos : 0 < q := hq hd hne
        have hgt1 : 1 < q := by omega
        have : NeZero q := ⟨hpos.ne'⟩
        have hnd := hnodup hd hgt1 hne
        have hb := hbound hd hgt1 hne
        have hSm := hS hd hq1
        let cFin : List (Fin n) := coalition.attach.map fun x => ⟨x.val, hb x.val x.property⟩
        have hcFin_nd : cFin.Nodup :=
          (List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)).mpr fun _ _ _ _ h =>
            Subtype.ext (congrArg Fin.val h)
        have hcFin_toFinset : cFin.toFinset = S := by
          ext i
          simp only [cFin, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
            Subtype.exists]
          exact ⟨fun ⟨a, ha, he⟩ => (hSm i).mpr (he ▸ ha),
            fun hi => ⟨i.val, (hSm i).mp hi, Fin.ext rfl⟩⟩
        let wPart (i : Fin n) : Negacyclic (ZMod q) d :=
          (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q) • partials i
        have hbody : scaleResidues q (Nat.factorial n ^ 2 % q) (padResidues d q (ctResidues ct).2) =
            polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.body).coeffs := by
          rw [ctResidues, padResidues_polyResidues, scaleResidues_polyResidues, ZMod.natCast_mod]
          rfl
        have hct : (List.replicate d 0,
              polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.body).coeffs) =
            ctResidues (⟨0, ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.body⟩ : Ciphertext d q) :=
          Prod.ext polyResidues_zero.symm rfl
        dsimp only [shamirCombineResidues]
        rw [shamirCombine_weighted_eq hnd hb hSm partials, hbody, hct,
          combineResidues_eq (fun _ _ => hpos)]
        refine congrArg polyResidues (congrArg Negacyclic.coeffs ?_)
        dsimp only [combine, shamirCombine]
        congr 1
        calc ∑ idx : Fin coalition.length,
                wPart ⟨coalition[idx.val], hb _ (List.getElem_mem idx.isLt)⟩
            = (List.ofFn fun idx : Fin coalition.length =>
                wPart ⟨coalition[idx.val], hb _ (List.getElem_mem idx.isLt)⟩).sum :=
              List.sum_ofFn.symm
          _ = (cFin.map wPart).sum := congrArg List.sum
              (List.ext_getElem (by simp [cFin]) fun _ _ _ => by simp [cFin])
          _ = ∑ i ∈ cFin.toFinset, wPart i := (List.sum_toFinset wPart hcFin_nd).symm
          _ = ∑ i ∈ S, wPart i := by rw [hcFin_toFinset]
      · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hE
        exact shamirCombineResidues_empty_eq (fun i hi => not_lt.mp fun hlt =>
          by simpa using (hS hd hq1 ⟨i, hlt⟩).mpr hi) ct partials

/-- No-modulus-guard agreement between `shamirBfvDecryptResidues` and `shamirBfvDecrypt` (including
`d = 0`, `t = 0`, `t = 1`, `q = 0`, `q = 1`, `n = 0`, and `S = ∅`), with coalition hypotheses gated
on `d ≠ 0 → 1 < t → 1 < q`. -/
theorem shamirBfvDecryptResidues_eq {d t q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (hnodup : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → 1 < q → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    shamirBfvDecryptResidues d t q n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (shamirBfvDecrypt t hcop S ct partials).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirCombineResidues,
      combineResidues, subResidues, padResidues, scaleResidues, polyResidues]
  · by_cases ht : t ≤ 1
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · have hqdiv : (q : ℤ) / (2 * (q : ℤ)) = 0 := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp
          · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
        refine List.ext_getElem
          (by simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirCombineResidues,
            combineResidues, subResidues, padResidues, scaleResidues, polyResidues]) fun _ _ _ => ?_
        simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirBfvDecrypt, BFV.decrypt,
          ZMod.modulusSwitchResidue, ZMod.modulusSwitch, scaleResidues, polyResidues, hqdiv]
      · refine List.ext_getElem
          (by simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirCombineResidues,
            combineResidues, subResidues, padResidues, scaleResidues, polyResidues]) fun _ _ _ => ?_
        simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, scaleResidues, polyResidues,
          Nat.mod_one, Subsingleton.elim _ (0 : ZMod 1)]
    · have ht1 : 1 < t := by omega
      by_cases hq : q = 0 ∨ q = 1
      · rcases hq with rfl | rfl
        · refine List.ext_getElem
            (by simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirCombineResidues,
              combineResidues, subResidues, padResidues, scaleResidues, polyResidues]) fun _ _ _ =>
              ?_
          simp [shamirBfvDecryptResidues, BFV.bfvDecryptResidues, shamirBfvDecrypt, BFV.decrypt,
            ZMod.modulusSwitchResidue, ZMod.modulusSwitch, scaleResidues, polyResidues]
        · rw [shamirBfvDecryptResidues, shamirCombineResidues_q1,
            show (List.replicate d 0, List.replicate d 0) =
              ctResidues (⟨0, shamirCombine S ct partials⟩ : Ciphertext d 1) from
              Prod.ext polyResidues_zero.symm
                (List.ext_getElem (by simp [ctResidues, polyResidues]) fun _ _ _ => by
                  simp [ctResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1)]),
            show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod 1) d).coeffs from
              polyResidues_zero.symm,
            BFV.bfvDecryptResidues_eq 0 ⟨0, shamirCombine S ct partials⟩]
          exact scaleResidues_inv_factorial_sq hcop _
      · have hgt1 : 1 < q := by omega
        have hpos : 0 < q := by omega
        have : NeZero q := ⟨hpos.ne'⟩
        rw [shamirBfvDecryptResidues,
          shamirCombineResidues_eq (fun _ _ => hpos) (fun _ _ hne => hnodup hd ht1 hgt1 hne)
            (fun _ _ hne => hbound hd ht1 hgt1 hne) (fun _ _ => hS hd ht1 hgt1),
          show (List.replicate d 0, polyResidues (shamirCombine S ct partials).coeffs) =
            ctResidues (⟨0, shamirCombine S ct partials⟩ : Ciphertext d q) from
            Prod.ext polyResidues_zero.symm rfl,
          show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs from
            polyResidues_zero.symm,
          BFV.bfvDecryptResidues_eq 0 ⟨0, shamirCombine S ct partials⟩]
        exact scaleResidues_inv_factorial_sq hcop _

private theorem shamirBgvDecryptResidues_q0_empty {d t n : ℕ} {coalition : List ℕ}
    (ht02 : t = 0 ∨ t = 2) (hout : ∀ i ∈ coalition, n ≤ i)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ct : Ciphertext d 0)
    (partials : Fin n → Negacyclic (ZMod 0) d) :
    shamirBgvDecryptResidues d t 0 n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop (∅ : Finset (Fin n)) ct partials).coeffs := by
  have hbgv := bgvDecryptResidues_eq (d := d) (t := t) (q := 0) (k := 0)
    (fun _ _ h => by rcases ht02 with rfl | rfl <;> omega)
    (⟨0, ((Nat.factorial n ^ 2 : ℕ) : ZMod 0) • ct.body⟩ : Ciphertext d 0) Fin.elim0
  have hsub0 := subResidues_polyResidues_replicate_zero
    (((Nat.factorial n ^ 2 : ℕ) : ZMod 0) • ct.body).coeffs
  have hcb : shamirCombine (∅ : Finset (Fin n)) ct partials =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod 0) • ct.body := by simp [shamirCombine, combine]
  have hbgv_simp : BGV.bgvDecryptResidues d t 0 (List.replicate d 0)
      (List.replicate d 0, shamirCombineResidues d 0 n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs)) =
      polyResidues (BGV.decrypt t 0 ⟨0, shamirCombine (∅ : Finset (Fin n)) ct partials⟩).coeffs :=
    by
    rw [shamirCombineResidues_empty_eq hout ct partials, hcb,
      show (List.replicate d 0, polyResidues (((Nat.factorial n ^ 2 : ℕ) : ZMod 0) •
          ct.body).coeffs) =
        (List.replicate d 0, subResidues 0 (polyResidues (((Nat.factorial n ^ 2 : ℕ) :
          ZMod 0) • ct.body).coeffs) (List.replicate d 0)) from congrArg (Prod.mk _) hsub0.symm]
    simpa only [bgvDecryptResidues, combineResidues, ctResidues, List.ofFn_zero, List.foldl_nil,
      ← polyResidues_zero (d := d) (q := 0), padResidues_polyResidues, bgvDecrypt, combine,
      Finset.sum_empty, sub_zero, Fin.sum_univ_zero] using hbgv
  rw [shamirBgvDecryptResidues, hbgv_simp]
  exact scaleResidues_inv_factorial_sq hcop _

/-- `shamirBgvDecryptResidues` agrees with `shamirBgvDecrypt` whenever
`d ≠ 0 → t ≠ 1 → (S.Nonempty ∨ 2 < t) → 0 < q`, with `hnodup`/`hbound` gated on `1 < q` and
`S.Nonempty` and `hS` gated on `q ≠ 1`. -/
theorem shamirBgvDecryptResidues_eq {d t q n : ℕ} {coalition : List ℕ} {S : Finset (Fin n)}
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (hq : d ≠ 0 → t ≠ 1 → (S.Nonempty ∨ 2 < t) → 0 < q)
    (hnodup : d ≠ 0 → t ≠ 1 → 1 < q → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → 1 < q → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → q ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (partials : Fin n → Negacyclic (ZMod q) d) :
    shamirBgvDecryptResidues d t q n coalition (ctResidues ct)
        (List.ofFn fun i => polyResidues (partials i).coeffs) =
      polyResidues (shamirBgvDecrypt t hcop S ct partials).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBgvDecryptResidues, BGV.bgvDecryptResidues, shamirCombineResidues,
      combineResidues, subResidues, padResidues, scaleResidues, polyResidues]
  · by_cases ht : t = 1
    · subst ht
      refine List.ext_getElem
        (by simp [shamirBgvDecryptResidues, BGV.bgvDecryptResidues, shamirCombineResidues,
          combineResidues, subResidues, padResidues, scaleResidues, polyResidues]) fun _ _ _ => ?_
      simp [shamirBgvDecryptResidues, BGV.bgvDecryptResidues, scaleResidues, polyResidues,
        Subsingleton.elim _ (0 : ZMod 1)]
    · by_cases hq0 : q = 0 ∧ ¬ S.Nonempty ∧ (t = 0 ∨ t = 2)
      · rcases hq0 with ⟨rfl, hne, ht02⟩
        have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hE
        exact shamirBgvDecryptResidues_q0_empty ht02 (fun i hi => not_lt.mp fun hlt =>
          by simpa using (hS hd ht (by decide) ⟨i, hlt⟩).mpr hi) hcop ct partials
      · have hpos : 0 < q := by
          by_cases hcond : S.Nonempty ∨ 2 < t
          · exact hq hd ht hcond
          · push Not at hcond
            exact Nat.pos_of_ne_zero fun hqz =>
              hq0 ⟨hqz, Finset.not_nonempty_iff_eq_empty.mpr hcond.1, by omega⟩
        have : NeZero q := ⟨hpos.ne'⟩
        rw [shamirBgvDecryptResidues,
          shamirCombineResidues_eq (fun _ _ => hpos) (fun _ hgt1 hne => hnodup hd ht hgt1 hne)
            (fun _ hgt1 hne => hbound hd ht hgt1 hne) (fun _ hq1 => hS hd ht hq1),
          show (List.replicate d 0, polyResidues (shamirCombine S ct partials).coeffs) =
            ctResidues (⟨0, shamirCombine S ct partials⟩ : Ciphertext d q) from
            Prod.ext polyResidues_zero.symm rfl,
          show List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs from
            polyResidues_zero.symm,
          BGV.bgvDecryptResidues_eq 0 ⟨0, shamirCombine S ct partials⟩]
        exact scaleResidues_inv_factorial_sq hcop _

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

attribute [local fun_prop] ComputableInPolyTime.binary_factorial
  ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.binary_modInv'

/-- `shamirPartialResidues` is computable in uniform polynomial time with unary `d, n` and binary
`q`, `scale`, `ct`, `s_i`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirPartialResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {scale : α → ℤ} {ct : α → List ℕ × List ℕ}
    {s_i : α → List ℕ} {e_sm : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => shamirPartialResidues (d x) (q x) (n x) (scale x) (ct x) (s_i x) (e_sm x))
      enc (encList encNat) := by
  unfold shamirPartialResidues
  realize_ppt

/-- `shamirPartialsZip` is computable in uniform polynomial time with unary `d, n` and binary
`q`, `scale`, `ct`, `shares`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirPartialsZip {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {scale : α → ℤ} {ct : α → List ℕ × List ℕ}
    {shares : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hsh : ComputableInPolyTime shares enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc (encList (encList encIntBin))) :
    ComputableInPolyTime
      (fun x => shamirPartialsZip (d x) (q x) (n x) (scale x) (ct x) (shares x) (e_sm x))
      enc encPolyVecResidues := by
  have hstep : ComputableInPolyTime
      (fun p : α × (List ℕ × List ℤ) =>
        shamirPartialResidues (d p.1) (q p.1) (n p.1) (scale p.1) (ct p.1) p.2.1 p.2.2)
      (encProd enc (encProd (encList encNat) (encList encIntBin))) (encList encNat) := by
    realize_ppt
  have hrep : ComputableInPolyTime
      (fun x => List.replicate ((shares x).length - (e_sm x).length) ([] : List ℤ))
      enc (encList (encList encIntBin)) := by realize_ppt
  have hePad : ComputableInPolyTime
      (fun x => e_sm x ++ List.replicate ((shares x).length - (e_sm x).length) ([] : List ℤ))
      enc (encList (encList encIntBin)) := by realize_ppt
  have hzip := (ComputableInPolyTime.zip (encList encNat) (encList encIntBin)).comp
    (hsh.prod hePad)
  exact ComputableInPolyTime.mapWith hstep (by fun_prop) hzip

/-- `shamirCombineResidues` is computable in uniform polynomial time with unary `d, n` and binary
`q`, `coalition`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_shamirCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirCombineResidues (d x) (q x) (n x) (coalition x) (ct x) (partials x))
      enc (encList encNat) := by
  have hcU : ComputableInPolyTime (fun x => (coalition x).map fun j => min j (n x))
      enc (encList encUnary) := by
    have hmin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.2 p.1)
        (encProd encUnary encNat) encUnary :=
      (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.fst encUnary encNat)
        (ComputableInPolyTime.snd encUnary encNat)).of_enc_eq fun p => by
        rw [Nat.min_comm]
    exact ComputableInPolyTime.mapWith hmin hn hc
  have hbody : ComputableInPolyTime
      (fun x => scaleResidues (q x) ((n x).factorial ^ 2 % q x) (padResidues (d x) (q x) (ct x).2))
      enc (encList encNat) := by realize_ppt
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ =>
        let cU := (coalition p.1).map fun j => min j (n p.1)
        let w := (lagrangeIntList (n p.1) cU (min p.2 (n p.1)) % (q p.1 : ℤ)).toNat
        scaleResidues (q p.1) w
          (padResidues (d p.1) (q p.1) ((partials p.1).getD (min p.2 (n p.1)) [])))
      (encProd enc encNat) (encList encNat) := by
    have hcU' : ComputableInPolyTime (fun p : α × ℕ => (coalition p.1).map fun j => min j (n p.1))
        (encProd enc encNat) (encList encUnary) :=
      hcU.comp (ComputableInPolyTime.fst enc encNat)
    have hiU : ComputableInPolyTime (fun p : α × ℕ => min p.2 (n p.1))
        (encProd enc encNat) encUnary :=
      (ComputableInPolyTime.binary_min_unary'
        (hn.comp (ComputableInPolyTime.fst enc encNat))
        (ComputableInPolyTime.snd enc encNat)).of_enc_eq fun p => by
        rw [Nat.min_comm]
        rfl
    have hL : ComputableInPolyTime
        (fun p : α × ℕ => lagrangeIntList (n p.1) ((coalition p.1).map fun j => min j (n p.1))
          (min p.2 (n p.1)))
        (encProd enc encNat) encIntBin :=
      computableInPolyTime_lagrangeIntList
        (hn.comp (ComputableInPolyTime.fst enc encNat)) hcU' hiU
    have hw : ComputableInPolyTime
        (fun p : α × ℕ =>
          (lagrangeIntList (n p.1) ((coalition p.1).map fun j => min j (n p.1))
            (min p.2 (n p.1)) % (q p.1 : ℤ)).toNat)
        (encProd enc encNat) encNat :=
      ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_emod' hL (by realize_ppt))
    realize_ppt
  have hweighted : ComputableInPolyTime
      (fun x => (coalition x).map fun i =>
        let cU := (coalition x).map fun j => min j (n x)
        let w := (lagrangeIntList (n x) cU (min i (n x)) % (q x : ℤ)).toNat
        scaleResidues (q x) w (padResidues (d x) (q x) ((partials x).getD (min i (n x)) [])))
      enc encPolyVecResidues :=
    ComputableInPolyTime.mapWith hstep (by fun_prop) hc
  have hzero : ComputableInPolyTime (fun x => List.replicate (d x) 0) enc (encList encNat) := by
    realize_ppt
  exact computableInPolyTime_combineResidues hd hq (hzero.prod hbody) hweighted

/-- `shamirBfvDecryptResidues` is computable in uniform polynomial time with unary `d, n` and binary
`t`, `q`, `coalition`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirBfvDecryptResidues (d x) (t x) (q x) (n x) (coalition x) (ct x) (partials x))
      enc (encList encNat) := by
  unfold shamirBfvDecryptResidues
  realize_ppt

/-- `shamirBgvDecryptResidues` is computable in uniform polynomial time with unary `d, n` and binary
`t`, `q`, `coalition`, `ct`, and `partials`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBgvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q n : α → ℕ} {coalition : α → List ℕ} {ct : α → List ℕ × List ℕ}
    {partials : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hp : ComputableInPolyTime partials enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => shamirBgvDecryptResidues (d x) (t x) (q x) (n x) (coalition x) (ct x) (partials x))
      enc (encList encNat) := by
  unfold shamirBgvDecryptResidues
  realize_ppt

/-! ### 4. Concrete Active, Boundary, and Separation Witnesses -/

-- W1: Active 2-of-3 witness (`d = 2, t = 11, q = 37, n = 3, S = {0, 2}`, nontrivial
-- `n!^2 % 11 = 3`, `modInv 3 11 = 4 ≠ 1`, nonzero mask, shares, and signed smudging noise)
-- pinning exact literals across all four operations and linking all `_eq` theorems.
private example :
    let p2 (a b : ℕ) : Negacyclic (ZMod 37) 2 := Negacyclic.ofCoeffs ![a, b]
    let z2 (a b : ℤ) : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![a, b]
    let ct : Ciphertext 2 37 := ⟨p2 3 5, p2 19 23⟩
    let s : Fin 3 → Negacyclic (ZMod 37) 2 := ![p2 2 1, p2 4 3, p2 1 5]
    let eSm : Fin 3 → Negacyclic ℤ 2 := ![z2 1 (-1), z2 0 1, z2 (-1) 2]
    let hcop : Nat.Coprime (Nat.factorial 3) 11 := by decide
    let S : Finset (Fin 3) := {0, 2}
    let coal : List ℕ := [0, 2]
    let partsSpec (scale : ℤ) : Fin 3 → Negacyclic (ZMod 37) 2 :=
      fun i => shamirPartial 3 scale ct (s i) (eSm i)
    let partsNat (scale : ℤ) : List (List ℕ) :=
      shamirPartialsZip 2 37 3 scale (ctResidues ct)
        (List.ofFn fun i => polyResidues (s i).coeffs)
        (List.ofFn fun i => List.ofFn (eSm i).coeffs)
    shamirPartialResidues 2 37 3 1 ([3, 5], [19, 23]) [2, 1] [1, -1] = [7, 3] ∧
    shamirPartialResidues 2 37 3 11 ([3, 5], [19, 23]) [2, 1] [1, -1] = [17, 30] ∧
    shamirCombineResidues 2 37 3 coal ([3, 5], [19, 23]) [[7, 3], [19, 27], [15, 11]] = [0, 20] ∧
    shamirBfvDecryptResidues 2 11 37 3 coal ([3, 5], [19, 23]) [[7, 3], [19, 27], [15, 11]] =
        [0, 2] ∧
    shamirBgvDecryptResidues 2 11 37 3 coal ([3, 5], [19, 23]) [[17, 30], [19, 0], [5, 31]] =
        [8, 6] ∧
    shamirCombineResidues 2 37 3 coal (ctResidues ct) (partsNat 1) =
        polyResidues (shamirCombine S ct (partsSpec 1)).coeffs ∧
    shamirBfvDecryptResidues 2 11 37 3 coal (ctResidues ct) (partsNat 1) =
        polyResidues (shamirBfvDecrypt 11 hcop S ct (partsSpec 1)).coeffs ∧
    shamirBgvDecryptResidues 2 11 37 3 coal (ctResidues ct) (partsNat 11) =
        polyResidues (shamirBgvDecrypt 11 hcop S ct (partsSpec 11)).coeffs := by
  intro p2 z2 ct s eSm hcop S coal partsSpec partsNat
  have hpart (scale : ℤ) : partsNat scale =
      List.ofFn fun i => polyResidues (partsSpec scale i).coeffs :=
    shamirPartialsZip_eq (n := 3) scale (fun _ _ _ => by decide) ct s eSm
  have hnd : coal.Nodup := by decide
  have hb : ∀ i ∈ coal, i < 3 := by decide
  have hSm : ∀ i : Fin 3, i ∈ S ↔ i.val ∈ coal := by decide
  have hinv11 : BinaryGcd.modInv (Nat.factorial 3 ^ 2 % 11) 11 = 4 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shamirBfvDecryptResidues, ite_eq_right (by decide : (11 : ℕ) ≠ 0), hinv11]
    decide +kernel
  · simp only [shamirBgvDecryptResidues, ite_eq_right (by decide : (11 : ℕ) ≠ 0), hinv11]
    decide +kernel
  · rw [hpart 1]
    exact shamirCombineResidues_eq (fun _ _ => by decide) (fun _ _ _ => hnd)
      (fun _ _ _ => hb) (fun _ _ => hSm) ct (partsSpec 1)
  · rw [hpart 1]
    exact shamirBfvDecryptResidues_eq hcop (fun _ _ _ _ => hnd)
      (fun _ _ _ _ => hb) (fun _ _ _ => hSm) ct (partsSpec 1)
  · rw [hpart 11]
    exact shamirBgvDecryptResidues_eq hcop (fun _ _ _ => by decide)
      (fun _ _ _ _ => hnd) (fun _ _ _ _ => hb) (fun _ _ _ => hSm) ct (partsSpec 11)

-- W2: Boundary agreements (d = 0, n = 0, t = 0, t = 1, q = 0, q = 1 with invalid coalition,
-- S = ∅ with out-of-range coalition, d = 1 / scale = 0 / q = 0).
private example :
    let ct10 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![(-2 : ZMod 0)], Negacyclic.ofCoeffs ![3]⟩
    let s10 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![(-5 : ZMod 0)]
    let e10 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![7]
    let ct15 : Ciphertext 1 5 := ⟨Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![3]⟩
    shamirPartialResidues 1 0 2 0 (ctResidues ct10) (polyResidues s10.coeffs)
        (List.ofFn e10.coeffs) = polyResidues (shamirPartial 2 0 ct10 s10 e10).coeffs ∧
    shamirPartialsZip 2 0 0 1 (ctResidues (0 : Ciphertext 2 0)) [] [] =
        (List.ofFn fun i : Fin 0 => polyResidues (shamirPartial 0 1 (0 : Ciphertext 2 0)
          (Fin.elim0 i) (Fin.elim0 i)).coeffs) ∧
    shamirCombineResidues 1 0 1 [5] (ctResidues ct10) [[0]] =
        polyResidues (shamirCombine (∅ : Finset (Fin 1)) ct10 fun _ => 0).coeffs ∧
    shamirCombineResidues 1 1 1 [99, 99] (ctResidues (0 : Ciphertext 1 1)) [[0]] =
        polyResidues (shamirCombine ({0} : Finset (Fin 1)) (0 : Ciphertext 1 1) fun _ => 0).coeffs ∧
    shamirBfvDecryptResidues 1 0 0 1 [99] (ctResidues ct10) [] =
        polyResidues (shamirBfvDecrypt 0 (by decide : Nat.Coprime (Nat.factorial 1) 0)
          (∅ : Finset (Fin 1)) ct10 fun _ => 0).coeffs ∧
    shamirBfvDecryptResidues 1 0 5 1 [99, 99] (ctResidues ct15) [[0]] =
        polyResidues (shamirBfvDecrypt 0 (by decide : Nat.Coprime (Nat.factorial 1) 0)
          {0} ct15 fun _ => 0).coeffs ∧
    shamirBfvDecryptResidues 1 1 0 1 [99] (ctResidues ct10) [] =
        polyResidues (shamirBfvDecrypt 1 (by decide : Nat.Coprime (Nat.factorial 1) 1)
          {0} ct10 fun _ => 0).coeffs ∧
    shamirBfvDecryptResidues 1 5 1 1 [99, 99] (ctResidues (0 : Ciphertext 1 1)) [] =
        polyResidues (shamirBfvDecrypt 5 (by decide : Nat.Coprime (Nat.factorial 1) 5)
          {0} (0 : Ciphertext 1 1) fun _ => 0).coeffs ∧
    shamirBgvDecryptResidues 1 0 5 1 [0] (ctResidues ct15) [[4]] =
        polyResidues (shamirBgvDecrypt 0 (by decide : Nat.Coprime (Nat.factorial 1) 0) {0} ct15
          fun _ => Negacyclic.ofCoeffs ![4]).coeffs ∧
    shamirBgvDecryptResidues 1 0 0 1 [5] (ctResidues ct10) [] =
        polyResidues (shamirBgvDecrypt 0 (by decide : Nat.Coprime (Nat.factorial 1) 0)
          (∅ : Finset (Fin 1)) ct10 fun _ => 0).coeffs ∧
    shamirBgvDecryptResidues 0 5 0 0 [] (ctResidues (0 : Ciphertext 0 0)) [] =
        polyResidues (shamirBgvDecrypt (d := 0) (q := 0) 5
          (by decide : Nat.Coprime (Nat.factorial 0) 5)
          (∅ : Finset (Fin 0)) (0 : Ciphertext 0 0) Fin.elim0).coeffs := by
  intro ct10 s10 e10 ct15
  refine ⟨shamirPartialResidues_eq 0 (fun _ h => by omega) ct10 s10 e10,
    shamirPartialsZip_eq 1 (fun _ hn _ => absurd rfl hn) 0 Fin.elim0 Fin.elim0,
    shamirCombineResidues_eq (d := 1) (q := 0) (n := 1) (coalition := [5]) (S := ∅)
      (fun _ h => absurd h Finset.not_nonempty_empty)
      (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
      (fun _ _ i => by
        fin_cases i
        simp) ct10 (fun _ => 0),
    shamirCombineResidues_eq (d := 1) (q := 1) (n := 1) (coalition := [99, 99]) (S := {0})
      (fun _ _ => by decide) (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide)) (fun _ h => absurd rfl h) 0 (fun _ => 0),
    shamirBfvDecryptResidues_eq (d := 1) (t := 0) (q := 0) (n := 1) (coalition := [99]) (S := ∅)
      (by decide) (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide)) ct10 (fun _ => 0),
    shamirBfvDecryptResidues_eq (d := 1) (t := 0) (q := 5) (n := 1) (coalition := [99, 99])
      (S := {0}) (by decide) (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide)) ct15 (fun _ => 0),
    shamirBfvDecryptResidues_eq (d := 1) (t := 1) (q := 0) (n := 1) (coalition := [99]) (S := {0})
      (by decide) (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide)) ct10 (fun _ => 0),
    shamirBfvDecryptResidues_eq (d := 1) (t := 5) (q := 1) (n := 1) (coalition := [99, 99])
      (S := {0}) (by decide) (fun _ _ h => absurd h (by decide))
      (fun _ _ h => absurd h (by decide)) (fun _ _ h => absurd h (by decide)) 0 (fun _ => 0),
    shamirBgvDecryptResidues_eq (d := 1) (t := 0) (q := 5) (n := 1) (coalition := [0]) (S := {0})
      (by decide) (fun _ _ _ => by decide) (fun _ _ _ _ => by decide) (fun _ _ _ _ _ hm => by
        simp only [List.mem_singleton] at hm
        omega) (fun _ _ _ i => by
        fin_cases i
        simp) ct15 (fun _ => Negacyclic.ofCoeffs ![4]),
    shamirBgvDecryptResidues_eq (d := 1) (t := 0) (q := 0) (n := 1) (coalition := [5]) (S := ∅)
      (by decide) (fun _ _ h => by simp at h) (fun _ _ h => absurd h (by decide))
      (fun _ _ h => absurd h (by decide)) (fun _ _ _ i => by
        fin_cases i
        simp) ct10 (fun _ => 0),
    shamirBgvDecryptResidues_eq (d := 0) (t := 5) (q := 0) (n := 0) (coalition := []) (S := ∅)
      (by decide) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) 0 Fin.elim0⟩

-- W3a: Concrete ≠ separations for `partial` (d=1/scale=-1/q=0, d=2/scale=0/q=0) and
-- `combine` (S={0}/q=0).
private example :
    let ct10 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let p10 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => Negacyclic.ofCoeffs ![1]
    let ct20 : Ciphertext 2 0 :=
      ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![0, 0]⟩
    let s20 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![0, 1]
    let e1 : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let e2 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 0]
    shamirPartialResidues 1 0 1 (-1) (ctResidues ct10)
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) (List.ofFn e1.coeffs) ≠
        polyResidues (shamirPartial 1 (-1) ct10 0 e1).coeffs ∧
    shamirPartialResidues 2 0 1 0 (ctResidues ct20) (polyResidues s20.coeffs)
        (List.ofFn e2.coeffs) ≠ polyResidues (shamirPartial 1 0 ct20 s20 e2).coeffs ∧
    shamirCombineResidues 1 0 1 [0] (ctResidues ct10) [polyResidues (p10 0).coeffs] ≠
        polyResidues (shamirCombine {0} ct10 p10).coeffs := by
  intro ct10 p10 ct20 s20 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · have hL : shamirPartialResidues 1 0 1 (-1) (ctResidues ct10)
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) (List.ofFn e1.coeffs) = [0] := by decide
    have hR : polyResidues (shamirPartial 1 (-1) ct10 0 e1).coeffs = [1] := by
      simp [shamirPartial, partialScaled, polyResidues, ct10, e1]
    rw [hL, hR]
    decide
  · have hL : shamirPartialResidues 2 0 1 0 (ctResidues ct20) (polyResidues s20.coeffs)
        (List.ofFn e2.coeffs) = [0, 0] := by decide
    have hR : polyResidues (shamirPartial 1 0 ct20 s20 e2).coeffs = [1, 0] := by
      have h0 : (shamirPartial 1 0 ct20 s20 e2).coeffs 0 = -1 := by
        simp [shamirPartial, partialScaled, ct20, s20, e2, Negacyclic.coeffs_mul,
          negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (shamirPartial 1 0 ct20 s20 e2).coeffs 1 = 0 := by
        simp [shamirPartial, partialScaled, ct20, s20, e2, Negacyclic.coeffs_mul,
          negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [polyResidues, List.ofFn_succ, List.ofFn_zero, h0, h1]
    rw [hL, hR]
    decide
  · have hL : shamirCombineResidues 1 0 1 [0] (ctResidues ct10) [polyResidues (p10 0).coeffs] =
        [0] := by decide
    have hR : polyResidues (shamirCombine {0} ct10 p10).coeffs = [1] := by
      simp [shamirCombine, combine, polyResidues, ct10, p10, Protocols.ThresholdRSA.lagrangeInt,
        Protocols.ThresholdRSA.lagrangeNum, Protocols.ThresholdRSA.lagrangeDenom]
    rw [hL, hR]
    decide

-- W3b: Concrete ≠ separations for `bgv` (t=2/S={0}/q=0 and t=3/S=∅/q=0).
private example :
    let ct10 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let ct10m : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![(-1 : ZMod 0)]⟩
    let p10 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => Negacyclic.ofCoeffs ![1]
    shamirBgvDecryptResidues 1 2 0 1 [0] (ctResidues ct10) [polyResidues (p10 0).coeffs] ≠
        polyResidues (shamirBgvDecrypt 2 (by decide) {0} ct10 p10).coeffs ∧
    shamirBgvDecryptResidues 1 3 0 1 [] (ctResidues ct10m) [] ≠
        polyResidues (shamirBgvDecrypt 3 (by decide) (∅ : Finset (Fin 1)) ct10m
          fun _ => 0).coeffs := by
  intro ct10 ct10m p10
  have hinv2 : BinaryGcd.modInv (Nat.factorial 1 ^ 2 % 2) 2 = 1 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  have hinv3 : BinaryGcd.modInv (Nat.factorial 1 ^ 2 % 3) 3 = 1 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
    decide +kernel
  refine ⟨?_, ?_⟩
  · have hL : shamirBgvDecryptResidues 1 2 0 1 [0] (ctResidues ct10)
        [polyResidues (p10 0).coeffs] = [0] := by
      simp only [shamirBgvDecryptResidues, ite_eq_right (by decide : (2 : ℕ) ≠ 0), hinv2]
      decide
    have hR : polyResidues (shamirBgvDecrypt 2 (by decide) {0} ct10 p10).coeffs = [1] := by
      simp only [shamirBgvDecrypt, BGV.decrypt, shamirCombine, combine, polyResidues, ct10, p10,
        Protocols.ThresholdRSA.lagrangeInt, Protocols.ThresholdRSA.lagrangeNum,
        Protocols.ThresholdRSA.lagrangeDenom, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub, Pi.sub_apply,
        Ciphertext.phase, mul_zero, sub_zero, Finset.sum_singleton, Finset.erase_singleton,
        Finset.prod_empty, Int.ediv_one, mul_one, Int.cast_one, one_mul, Nat.factorial_one,
        one_pow, Nat.cast_one, Matrix.cons_val_zero, zero_sub,
        coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, List.cons.injEq, and_true]
      rw [show (ZMod.unitOfCoprime 1 (by decide) : (ZMod 2)ˣ) = 1 from Units.ext (by simp),
        inv_one, Units.val_one, one_mul]
      decide
    rw [hL, hR]
    decide
  · have hL : shamirBgvDecryptResidues 1 3 0 1 [] (ctResidues ct10m) [] = [1] := by
      simp only [shamirBgvDecryptResidues, ite_eq_right (by decide : (3 : ℕ) ≠ 0), hinv3]
      decide
    have hR : polyResidues (shamirBgvDecrypt 3 (by decide) (∅ : Finset (Fin 1)) ct10m
        fun _ => 0).coeffs = [2] := by
      simp only [shamirBgvDecrypt, BGV.decrypt, shamirCombine, combine, polyResidues, ct10m,
        List.ofFn_succ, List.ofFn_zero, Fin.isValue, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Finset.sum_empty, sub_zero, Ciphertext.phase, mul_zero, Nat.factorial_one,
        one_pow, Nat.cast_one, one_mul, Matrix.cons_val_zero,
        coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, List.cons.injEq, and_true]
      rw [show (ZMod.unitOfCoprime 1 (by decide) : (ZMod 3)ˣ) = 1 from Units.ext (by simp),
        inv_one, Units.val_one, one_mul]
      decide
    rw [hL, hR]
    decide

end Cslib.Crypto.RLWE.ThresholdFHE
