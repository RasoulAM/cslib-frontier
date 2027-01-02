/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key Ring-LWE FHE

Provides full-input polynomial-time native residue-list realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the `n`-party
multi-key Ring-LWE operations and non-interactive CRS-based relinearization in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], and [BrakerskiGentryVaikuntanathan2014]):

1. **Named residue records** (`MKCtResidues`, `MKQuadCtResidues`, `MKRelinKeyResidues`):
   `@[ext]` structures paired with `enc_structure` binary encodings (`encMKCtResidues`,
   `encMKQuadCtResidues`, `encMKRelinKeyResidues`) and canonical projections (`mkCtResidues`,
   `mkQuadCtResidues`, `mkRelinKeyResidues`).
2. **Linear ciphertext operations** (`mkAddResidues`, `mkMulConstResidues`, `mkOfSingleResidues`):
   componentwise addition (linear `zip`, all-binary PPT), plaintext-polynomial scaling (`d` unary),
   and single-key lifting (`d`, `n` unary, unconditional agreement).
3. **Multiplication and non-interactive relinearization** (`mkTensorMulResidues`,
   `mkRelinResidues`, `mkBGVMulResidues`): tensor product, CRS-based relinearization deriving
   `n := rks.length` and capping gadget decomposition lengths at `min` of the relevant key/CRS
   lengths and `ℓ` (keeping `q`, `b`, `ℓ`, keys, and ciphertexts binary with only `d` unary),
   and BGV multiplication composing tensoring with relinearization.

## Scope

This module reuses `polyDecompResidues`, `negacyclicMulResidues`, `negacyclicInnerResidues`,
`addResidues`, `subResidues`, `padResidues`, `polyResidues`, `polyVecResidues`, and
`encPolyVecResidues` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` and
`CslibFrontier/Crypto/Computational/SIS/Native.lean`, and reuses `foldl_addResidues_eq`,
`computableInPolyTime_foldl_addResidues`, and `computableInPolyTime_foldl_zipAdd` privately from
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`. Only the ring degree
`d` uses unary
`encUnary` (plus party count `n` in `mkOfSingleResidues`); `q`, `b`, `ℓ`, party index `i`,
relinearization keys, CRS vectors, and ciphertexts use binary encodings (`encNat`). Short
`qct.c2` rows/columns and `qct.c1` lists are right-padded with empty lists to `n := rks.length`,
and `zip` truncates extra entries beyond `n`. On the degenerate modulus `q = 0` (`ZMod 0 = ℤ`),
the exact agreement guards are `d ≠ 0 → 0 < q` for `mkAddResidues_eq`, `1 < d → 0 < q` for
`mkMulConstResidues_eq`, unconditional for `mkOfSingleResidues_eq`,
`d ≠ 0 → (n ≠ 0 ∨ 1 < d) → 0 < q` for `mkTensorMulResidues_eq` and `mkBGVMulResidues_eq`, and
`d ≠ 0 → n ≠ 0 → 0 < q` for `mkRelinResidues_eq`. Noise bounds, partial decryption, combination,
final BFV/BGV decryption, smudging simulation, and computational security belong to separate
modules.

`CslibFrontier/Crypto/Computational/RLWE/PublicKey/MultiKey.lean` consumes this module (sharing
`MKCtResidues` / `encMKCtResidues` and composing the operations, exact equivalences, and
polynomial-time witnesses in `mkBGVEvalPipelineResidues`), with headline results registered in
`CslibFrontierResults.Entries.MultiKeyRLWE`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKCtResidues`, `Cslib.Crypto.RLWE.MultiKey.MKQuadCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.MKRelinKeyResidues`: named native residue-list records.
* `Cslib.Crypto.RLWE.MultiKey.encMKCtResidues`, `Cslib.Crypto.RLWE.MultiKey.encMKQuadCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKRelinKeyResidues`: binary encodings via `enc_structure`.
* `Cslib.Crypto.RLWE.MultiKey.mkCtResidues`, `Cslib.Crypto.RLWE.MultiKey.mkQuadCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelinKeyResidues`: canonical projections of the algebraic records.
* `Cslib.Crypto.RLWE.MultiKey.mkAddResidues`, `Cslib.Crypto.RLWE.MultiKey.mkMulConstResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkOfSingleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTensorMulResidues`, `Cslib.Crypto.RLWE.MultiKey.mkRelinResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMulResidues`: native residue-list multi-key operations.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkAddResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkMulConstResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkOfSingleResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTensorMulResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelinResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkAddResidues_bounds`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelinResidues_zero_ct`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelinResidues_lengths`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMulResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMulResidues_lengths`,
  `Cslib.Crypto.RLWE.MultiKey.length_encMKCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKCtResidues_length_le_of_bounds`: exact agreement with
  `MKCiphertext.add`, `MKCiphertext.mulConst`, `MKCiphertext.ofSingle`, `tensorMul`, `mkRelin`,
  and `bgvMul` on canonical residue projections under their zero-collapse guards, zero-ciphertext
  preservation for `mkRelinResidues` (for all `q : ℕ`), output-length and range invariants for
  `mkAddResidues`, `mkRelinResidues`, and `mkBGVMulResidues`, and the encoded-length formula and
  bound for `encMKCtResidues`.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkAddResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkMulConstResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkOfSingleResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTensorMulResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRelinResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVMulResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT
  2012, Lecture Notes in Computer Science, vol. 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology – CRYPTO
  2018, Lecture Notes in Computer Science, vol. 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Residue Records, Encodings, and Projections -/

/-- Native residue-list representation of an `n`-party `MKCiphertext n d q`. -/
@[ext] structure MKCtResidues where
  /-- Per-party mask polynomial residue lists `a_i`. -/
  masks : List (List ℕ)
  /-- Shared ciphertext body polynomial residue list `b`. -/
  body : List ℕ

/-- Binary encoding of `MKCtResidues` via `enc_structure`: `encPolyVecResidues` for `masks` and
`encList encNat` for `body`. -/
enc_structure encMKCtResidues : MKCtResidues where
  masks : encPolyVecResidues, body : (encList encNat)

/-- Native residue-list representation of a quadratic `n`-party `MKQuadCiphertext n d q`. -/
@[ext] structure MKQuadCtResidues where
  /-- Constant polynomial residue list `c0`. -/
  c0 : List ℕ
  /-- Linear polynomial residue lists `c1 i`. -/
  c1 : List (List ℕ)
  /-- Quadratic polynomial residue matrix `c2 i j`. -/
  c2 : List (List (List ℕ))

/-- Binary encoding of `MKQuadCtResidues` via `enc_structure`: `encList encNat` for `c0`,
`encPolyVecResidues` for `c1`, and `encList encPolyVecResidues` for `c2`. -/
enc_structure encMKQuadCtResidues : MKQuadCtResidues where
  c0 : (encList encNat), c1 : encPolyVecResidues, c2 : (encList encPolyVecResidues)

/-- Native residue-list representation of a party's `MKRelinKey d q ℓ`. -/
@[ext] structure MKRelinKeyResidues where
  /-- Public-key-like residue vector `bVec k`. -/
  bVec : List (List ℕ)
  /-- Gadget-shifted secret encryption residue vector `dVec k`. -/
  dVec : List (List ℕ)
  /-- Auxiliary-randomness re-encryption residue vector `fVec k`. -/
  fVec : List (List ℕ)

/-- Binary encoding of `MKRelinKeyResidues` via `enc_structure`: `encPolyVecResidues` for each
of `bVec`, `dVec`, and `fVec`. -/
enc_structure encMKRelinKeyResidues : MKRelinKeyResidues where
  bVec : encPolyVecResidues, dVec : encPolyVecResidues, fVec : encPolyVecResidues

/-- Canonical residue-list projection of an `n`-party `MKCiphertext`. -/
@[expose] def mkCtResidues {n d q : ℕ} (ct : MKCiphertext n d q) : MKCtResidues where
  masks := polyVecResidues fun i => (ct.masks i).coeffs
  body := polyResidues ct.body.coeffs

/-- Canonical residue-list projection of an `n`-party `MKQuadCiphertext`. -/
@[expose] def mkQuadCtResidues {n d q : ℕ} (qct : MKQuadCiphertext n d q) : MKQuadCtResidues where
  c0 := polyResidues qct.c0.coeffs
  c1 := polyVecResidues fun i => (qct.c1 i).coeffs
  c2 := List.ofFn fun i => polyVecResidues fun j => (qct.c2 i j).coeffs

/-- Canonical residue-list projection of a party's `MKRelinKey`. -/
@[expose] def mkRelinKeyResidues {d q ℓ : ℕ} (rk : MKRelinKey d q ℓ) : MKRelinKeyResidues where
  bVec := polyVecResidues fun k => (rk.bVec k).coeffs
  dVec := polyVecResidues fun k => (rk.dVec k).coeffs
  fVec := polyVecResidues fun k => (rk.fVec k).coeffs

/-! ### 2. Native Multi-Key Residue Operations -/

/-- Native componentwise addition of two multi-key ciphertexts modulo `q`, zipping their mask
lists (truncating to the shorter list) and adding their bodies with `addResidues`. -/
@[expose] def mkAddResidues (q : ℕ) (ct₁ ct₂ : MKCtResidues) : MKCtResidues where
  masks := (ct₁.masks.zip ct₂.masks).map fun p => addResidues q p.1 p.2
  body := addResidues q ct₁.body ct₂.body

/-- Native componentwise multiplication of a multi-key ciphertext by a plaintext polynomial
residue list `c` modulo `q`. -/
@[expose] def mkMulConstResidues (d q : ℕ) (c : List ℕ) (ct : MKCtResidues) : MKCtResidues where
  masks := ct.masks.map fun m => negacyclicMulResidues d q c m
  body := negacyclicMulResidues d q c ct.body

/-- Native lifting of a single-key `Ciphertext` residue pair to slot `i` of an `n`-party
`MKCtResidues`, placing `ct.1` at index `i` and zero polynomials elsewhere. -/
@[expose] def mkOfSingleResidues (n d i : ℕ) (ct : List ℕ × List ℕ) : MKCtResidues where
  masks := (List.range n).map fun j => if j = i then ct.1 else List.replicate d 0
  body := ct.2

/-- Native tensor product of two multi-key ciphertexts modulo `q`. -/
@[expose] def mkTensorMulResidues (d q : ℕ) (ct₁ ct₂ : MKCtResidues) : MKQuadCtResidues where
  c0 := negacyclicMulResidues d q ct₁.body ct₂.body
  c1 := (ct₁.masks.zip ct₂.masks).map fun p =>
    subResidues q (List.replicate d 0)
      (addResidues q
        (negacyclicMulResidues d q p.1 ct₂.body)
        (negacyclicMulResidues d q p.2 ct₁.body))
  c2 := ct₁.masks.map fun m₁ => ct₂.masks.map fun m₂ => negacyclicMulResidues d q m₁ m₂

/-- Native non-interactive CRS-based multi-key relinearization of a quadratic ciphertext `qct`,
deriving `n := rks.length` via linear `zip` (right-padding short `qct.c2` / `qct.c1` lists with
empty lists) and capping each gadget decomposition length at `min` of the relevant key/CRS list
lengths and `ℓ` so `ℓ` stays binary (`encNat`). -/
@[expose] def mkRelinResidues (d q b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (qct : MKQuadCtResidues) : MKCtResidues :=
  let n := rks.length
  let zero := List.replicate d 0
  let c2Pad := qct.c2 ++ List.replicate (n - qct.c2.length) []
  let c1Pad := qct.c1 ++ List.replicate (n - qct.c1.length) []
  let pairs := (rks.zip c2Pad).map fun ((rkI : MKRelinKeyResidues), c2Row) =>
    let rowPad := c2Row ++ List.replicate (n - c2Row.length) []
    (rks.zip rowPad).map fun ((rkJ : MKRelinKeyResidues), c2ij) =>
      let u := polyDecompResidues d q b (min (max rkI.dVec.length rkJ.bVec.length) ℓ) c2ij
      let z := negacyclicInnerResidues d q u rkI.dVec
      let x := negacyclicInnerResidues d q u rkJ.bVec
      let v := polyDecompResidues d q b (min (max rkI.fVec.length a'.length) ℓ) x
      let yBody := negacyclicInnerResidues d q v rkI.fVec
      let yMask := negacyclicInnerResidues d q v a'
      (z, yBody, yMask)
  let sumZs := (pairs.map fun row => row.map Prod.fst).foldl
    (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2) (List.replicate n zero)
  let sumYMs := pairs.map fun row =>
    (row.map fun (_, _, yMask) => yMask).foldl (addResidues q) zero
  let masks := (c1Pad.zip (sumZs.zip sumYMs)).map fun (c1t, sumZ, sumYM) =>
    subResidues q (subResidues q (subResidues q zero (padResidues d q c1t)) sumZ) sumYM
  let sumYB := (pairs.map fun row =>
    (row.map fun (_, yBody, _) => yBody).foldl (addResidues q) zero).foldl (addResidues q) zero
  ⟨masks, subResidues q (padResidues d q qct.c0) sumYB⟩

/-- Native multi-key BGV multiplication: `mkTensorMulResidues` followed by `mkRelinResidues`. -/
@[expose] def mkBGVMulResidues (d q b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (ct₁ ct₂ : MKCtResidues) : MKCtResidues :=
  mkRelinResidues d q b ℓ a' rks (mkTensorMulResidues d q ct₁ ct₂)

/-! ### 3. Exact Semantic Equivalences -/

private theorem negacyclicMulResidues_one_zero (a b : ZMod 0) :
    negacyclicMulResidues 1 0 [a.val] [b.val] = [(a * b).val] := by
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hi0 : i = 0 := by
    have : i < 1 := by simpa using hi
    omega
  subst hi0
  have hget := getD_negacyclicMulResidues 1 0 [a.val] [b.val] 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ite_eq_left (by decide : 0 < 1)] at hget
  simp only [List.getElem_cons_zero] at hget ⊢
  rw [hget]
  have h0 : (mulZJet 2 [((a.val : ℕ) : ℤ)] [((b.val : ℕ) : ℤ)]).getD 0 0 =
      (a.val : ℤ) * (b.val : ℤ) := by
    have ha : [((a.val : ℕ) : ℤ)] = List.ofFn fun _ : Fin 1 => (a.val : ℤ) := rfl
    have hb : [((b.val : ℕ) : ℤ)] = List.ofFn fun _ : Fin 1 => (b.val : ℤ) := rfl
    rw [ha, hb, ← Polynomial.coeff_ofCoeffList,
      coeff_ofCoeffList_mulZJet (by decide : 0 < 2)]
    simp [Polynomial.coeff_mul, Polynomial.coeff_ofCoeffList]
  have h1 : (mulZJet 2 [((a.val : ℕ) : ℤ)] [((b.val : ℕ) : ℤ)]).getD 1 0 = 0 := by
    have ha : [((a.val : ℕ) : ℤ)] = List.ofFn fun _ : Fin 1 => (a.val : ℤ) := rfl
    have hb : [((b.val : ℕ) : ℤ)] = List.ofFn fun _ : Fin 1 => (b.val : ℤ) := rfl
    rw [ha, hb, ← Polynomial.coeff_ofCoeffList,
      coeff_ofCoeffList_mulZJet (by decide : 1 < 2)]
    simp [Polynomial.coeff_mul, Polynomial.coeff_ofCoeffList,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  have hmap : ([a.val].take 1).map Int.ofNat = [((a.val : ℕ) : ℤ)] := rfl
  have hmap' : ([b.val].take 1).map Int.ofNat = [((b.val : ℕ) : ℤ)] := rfl
  rw [show 2 * 1 = 2 by decide, show 1 + 0 = 1 by decide, hmap, hmap', h0, h1]
  simp only [sub_zero, Nat.cast_zero, Int.emod_zero]
  exact_mod_cast (Int.natAbs_mul a b).symm

private theorem negacyclicMulResidues_poly_eq {d q : ℕ} (hq : 1 < d → 0 < q)
    (p₁ p₂ : Negacyclic (ZMod q) d) :
    negacyclicMulResidues d q (polyResidues p₁.coeffs) (polyResidues p₂.coeffs) =
      polyResidues (p₁ * p₂).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [negacyclicMulResidues, polyResidues]
  by_cases h1 : d = 1
  · subst h1
    by_cases hq0 : q = 0
    · subst hq0
      have hmul : (p₁ * p₂).coeffs 0 = p₁.coeffs 0 * p₂.coeffs 0 := by
        simp [Negacyclic.coeffs_mul, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]
      simp only [polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue, hmul]
      exact negacyclicMulResidues_one_zero (p₁.coeffs 0) (p₂.coeffs 0)
    · simpa [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (Nat.pos_of_ne_zero hq0) p₁.coeffs p₂.coeffs
  · simpa [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (hq (by omega)) p₁.coeffs p₂.coeffs

private theorem negacyclicInnerResidues_polyDecomp {d q ℓ : ℕ} [NeZero q]
    (b m : ℕ) (hm : ℓ ≤ m) (c : Negacyclic (ZMod q) d) (g : Fin ℓ → Negacyclic (ZMod q) d) :
    negacyclicInnerResidues d q (polyDecompResidues d q b (min m ℓ) (polyResidues c.coeffs))
        (polyVecResidues fun k => (g k).coeffs) =
      polyResidues (∑ k : Fin ℓ, castPoly (polyDecomp b ℓ c k) * g k).coeffs := by
  rw [Nat.min_eq_right hm, polyDecompResidues_eq, negacyclicInnerResidues_castPoly]

/-- `mkAddResidues` agrees with `MKCiphertext.add` on canonical projections whenever
`d ≠ 0 → 0 < q` (holding unconditionally when `d = 0`, including `q = 0`). -/
theorem mkAddResidues_eq {n d q : ℕ} (hq : d ≠ 0 → 0 < q)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkAddResidues q (mkCtResidues ct₁) (mkCtResidues ct₂) = mkCtResidues (ct₁.add ct₂) := by
  by_cases hd : d = 0
  · subst hd
    ext : 1
    · simp only [mkAddResidues, mkCtResidues, MKCiphertext.add, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, polyResidues,
        List.ofFn_zero, addResidues, List.zip_nil_left, List.map_nil]
    · simp [mkAddResidues, mkCtResidues, MKCiphertext.add, polyResidues, addResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    ext : 1
    · simp only [mkAddResidues, mkCtResidues, MKCiphertext.add, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        addResidues_polyResidues, Negacyclic.coeffs_add]
    · simp only [mkAddResidues, mkCtResidues, MKCiphertext.add, addResidues_polyResidues,
        Negacyclic.coeffs_add]

/-- `mkMulConstResidues` agrees with `MKCiphertext.mulConst` on canonical projections whenever
`1 < d → 0 < q` (holding unconditionally when `d ≤ 1`, including `q = 0`). -/
theorem mkMulConstResidues_eq {n d q : ℕ} (hq : 1 < d → 0 < q)
    (c : Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) :
    mkMulConstResidues d q (polyResidues c.coeffs) (mkCtResidues ct) =
      mkCtResidues (ct.mulConst c) := by
  ext : 1
  · simp only [mkMulConstResidues, mkCtResidues, MKCiphertext.mulConst, polyVecResidues,
      List.map_ofFn, Function.comp_def, negacyclicMulResidues_poly_eq hq]
  · simp only [mkMulConstResidues, mkCtResidues, MKCiphertext.mulConst,
      negacyclicMulResidues_poly_eq hq]

/-- `mkOfSingleResidues` agrees with `MKCiphertext.ofSingle` unconditionally for all `n, d, q`. -/
theorem mkOfSingleResidues_eq {n d q : ℕ} (i : Fin n) (ct : Ciphertext d q) :
    mkOfSingleResidues n d i.val (ctResidues ct) = mkCtResidues (MKCiphertext.ofSingle i ct) := by
  ext : 1
  · simp only [mkOfSingleResidues, mkCtResidues, MKCiphertext.ofSingle, ctResidues,
      polyVecResidues, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hv, Pi.single_eq_of_ne hji, ← polyResidues_zero (q := q)]
  · rfl

/-- `mkTensorMulResidues` agrees with `tensorMul` on canonical projections whenever
`d ≠ 0 → (n ≠ 0 ∨ 1 < d) → 0 < q` (holding unconditionally when `d = 0`, or when `d = 1` and
`n = 0`, including `q = 0`). -/
theorem mkTensorMulResidues_eq {n d q : ℕ} (hq : d ≠ 0 → (n ≠ 0 ∨ 1 < d) → 0 < q)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkTensorMulResidues d q (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkQuadCtResidues (tensorMul ct₁ ct₂) := by
  by_cases hd : d = 0
  · subst hd
    ext : 1
    · simp [mkTensorMulResidues, mkQuadCtResidues, negacyclicMulResidues, polyResidues]
    · simp [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, polyVecResidues,
        subResidues, polyResidues]
    · simp [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, polyVecResidues,
        negacyclicMulResidues, polyResidues]
  · by_cases hn : n = 0
    · subst hn
      have h1 : 1 < d → 0 < q := fun h => hq hd (Or.inr h)
      ext : 1
      · simp only [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, tensorMul,
          negacyclicMulResidues_poly_eq h1]
      · simp [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, polyVecResidues]
      · simp [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, polyVecResidues]
    · have : NeZero q := ⟨(hq hd (Or.inl hn)).ne'⟩
      ext : 1
      · simp only [mkTensorMulResidues, mkQuadCtResidues, mkCtResidues, tensorMul,
          negacyclicMulResidues_poly_eq fun _ => NeZero.pos q]
      · simp only [mkTensorMulResidues, mkQuadCtResidues, tensorMul, mkCtResidues, polyVecResidues,
          Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
          negacyclicMulResidues_poly_eq fun _ => NeZero.pos q, addResidues_polyResidues,
          negResidues_polyResidues, Negacyclic.coeffs_add, Negacyclic.coeffs_neg]
      · simp only [mkTensorMulResidues, mkQuadCtResidues, tensorMul, mkCtResidues, polyVecResidues,
          List.map_ofFn, Function.comp_def, negacyclicMulResidues_poly_eq fun _ => NeZero.pos q]

private theorem mkRelinResidues_eq_pos {n d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (qct : MKQuadCiphertext n d q) :
    mkRelinResidues d q b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkQuadCtResidues qct) =
      mkCtResidues (mkRelin b a' rks qct) := by
  let z (i j : Fin n) := ∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks i).dVec k
  have hsum (f : Fin n → Negacyclic (ZMod q) d) :
      (List.ofFn fun i => polyResidues (f i).coeffs).foldl (addResidues q) (List.replicate d 0) =
        polyResidues (∑ i, f i).coeffs := by
    rw [show (List.ofFn fun i => polyResidues (f i).coeffs) =
        (List.ofFn f).map fun p => polyResidues p.coeffs by simp [List.map_ofFn, Function.comp_def],
      ← polyResidues_zero (q := q), ← Negacyclic.coeffs_zero,
      foldl_addResidues_eq _ (fun _ _ => NeZero.pos q), zero_add, List.sum_ofFn]
  have hcol (xs : List (Fin n → Negacyclic (ZMod q) d)) (init : Fin n → Negacyclic (ZMod q) d) :
      (xs.map fun r => List.ofFn fun t => polyResidues (r t).coeffs).foldl
        (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
        (List.ofFn fun t => polyResidues (init t).coeffs) =
        List.ofFn fun t => polyResidues (init t + (xs.map (· t)).sum).coeffs := by
    induction xs generalizing init with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons, List.foldl_cons, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
        Function.comp_def, addResidues_polyResidues, ← Negacyclic.coeffs_add, ih, List.sum_cons,
        add_assoc]
  have hpd (c : Negacyclic (ZMod q) d) (g : Fin ℓ → Negacyclic (ZMod q) d) :
      negacyclicInnerResidues d q (polyDecompResidues d q b ℓ (polyResidues c.coeffs))
        (List.ofFn fun k => polyResidues (g k).coeffs) =
        polyResidues (∑ k, castPoly (polyDecomp b ℓ c k) * g k).coeffs := by
    simpa only [Nat.min_self, polyVecResidues] using
      negacyclicInnerResidues_polyDecomp (q := q) b ℓ le_rfl c g
  have hzSum : (List.ofFn fun i => List.ofFn fun j => polyResidues (z i j).coeffs).foldl
      (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
      (List.replicate n (List.replicate d 0)) =
      List.ofFn fun t => polyResidues (∑ i, z i t).coeffs := by
    simpa [List.map_ofFn, Function.comp_def, polyResidues_zero, List.sum_ofFn] using
      hcol (List.ofFn z) 0
  unfold mkRelinResidues
  dsimp only [mkQuadCtResidues]
  simp only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, mkRelinKeyResidues,
    polyVecResidues, Nat.max_self, Nat.min_self, hpd]
  simp only [show ∀ i j, (∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks i).dVec k) = z i j
    from fun _ _ => rfl, hzSum]
  refine MKCtResidues.ext ?_ ?_ <;>
    simp only [z, mkCtResidues, mkRelin, polyVecResidues, List.map_ofFn,
      Cslib.ForMathlib.List.zip_ofFn, Function.comp_def, hsum, padResidues_polyResidues,
      negResidues_polyResidues, subResidues_polyResidues, Negacyclic.coeffs_neg,
      Negacyclic.coeffs_sub]

/-- `mkRelinResidues` agrees with `mkRelin` on canonical projections whenever
`d ≠ 0 → n ≠ 0 → 0 < q` (holding unconditionally when `d = 0` or `n = 0`, including `q = 0`). -/
theorem mkRelinResidues_eq {n d q ℓ : ℕ} (hq : d ≠ 0 → n ≠ 0 → 0 < q) (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (qct : MKQuadCiphertext n d q) :
    mkRelinResidues d q b ℓ (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkQuadCtResidues qct) =
      mkCtResidues (mkRelin b a' rks qct) := by
  by_cases hd : d = 0
  · subst hd
    have hfold (xs : List (List (List ℕ))) (hxs : ∀ r ∈ xs, r.length = n) :
        xs.foldl (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
          (List.replicate n []) = List.replicate n [] := by
      induction xs with
      | nil => rfl
      | cons r xs ih =>
        rw [List.foldl_cons, show ((List.replicate n []).zip r).map
            (fun p => addResidues q p.1 p.2) = List.replicate n [] from
          List.ext_getElem (by simp [hxs r (by simp)]) fun _ _ _ => by simp [addResidues]]
        exact ih fun r' hr' => hxs r' (by simp [hr'])
    refine MKCtResidues.ext ?_ (by simp [mkRelinResidues, mkCtResidues, polyResidues,
      subResidues, padResidues])
    unfold mkRelinResidues
    dsimp only [mkQuadCtResidues, mkCtResidues, polyVecResidues]
    simp only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [hfold _ fun _ hr => by
      obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
      simp only [List.length_map, List.length_zip, List.length_ofFn, List.length_append,
        List.length_replicate]
      omega]
    simp [subResidues, polyResidues]
  by_cases hn : n = 0
  · subst hn
    refine MKCtResidues.ext (by simp [mkRelinResidues, mkCtResidues, polyVecResidues]) ?_
    simpa [mkRelinResidues, mkCtResidues, mkRelin, mkQuadCtResidues, padResidues_polyResidues]
      using subResidues_polyResidues_replicate_zero qct.c0.coeffs
  · let : NeZero q := ⟨(hq hd hn).ne'⟩
    exact mkRelinResidues_eq_pos b a' rks qct

/-- `mkBGVMulResidues` agrees with `bgvMul` on canonical projections whenever
`d ≠ 0 → (n ≠ 0 ∨ 1 < d) → 0 < q` (holding unconditionally when `d = 0`, or when `d = 1` and
`n = 0`, including `q = 0`). -/
theorem mkBGVMulResidues_eq {n d q ℓ : ℕ} (hq : d ≠ 0 → (n ≠ 0 ∨ 1 < d) → 0 < q) (b : ℕ)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkBGVMulResidues d q b ℓ
        (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkCtResidues (bgvMul b a' rks ct₁ ct₂) := by
  rw [mkBGVMulResidues, bgvMul, mkTensorMulResidues_eq hq,
    mkRelinResidues_eq (fun hd hn => hq hd (Or.inl hn))]

private theorem foldl_zipAdd_replicate_zero (q n d : ℕ) (xs : List (List (List ℕ)))
    (hxs : ∀ r ∈ xs, r = List.replicate n (List.replicate d 0)) :
    xs.foldl (fun a r => (a.zip r).map fun p => addResidues q p.1 p.2)
      (List.replicate n (List.replicate d 0)) = List.replicate n (List.replicate d 0) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    have hzip : ((List.replicate n (List.replicate d 0)).zip
        (List.replicate n (List.replicate d 0))).map (fun p => addResidues q p.1 p.2) =
        List.replicate n (List.replicate d 0) :=
      List.eq_replicate_iff.mpr ⟨by simp, fun _ hx => by
        obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hx
        rw [List.eq_of_mem_replicate (List.of_mem_zip hp).1,
          List.eq_of_mem_replicate (List.of_mem_zip hp).2, addResidues_replicate_zero]⟩
    rw [List.foldl_cons, hxs r (by simp), hzip]
    exact ih fun r' hr' => hxs r' (by simp [hr'])

private theorem foldl_zipAdd_len {q n d : ℕ} (xs : List (List (List ℕ))) (acc : List (List ℕ))
    (ha : acc.length = n) (hrl : ∀ r ∈ xs, r.length = n)
    (hrd : ∀ r ∈ xs, ∀ x ∈ r, x.length = d) (hd : ∀ x ∈ acc, x.length = d) :
    let out := xs.foldl (fun a r => (a.zip r).map fun p => addResidues q p.1 p.2) acc
    out.length = n ∧ ∀ x ∈ out, x.length = d := by
  induction xs generalizing acc with
  | nil => exact ⟨ha, hd⟩
  | cons r xs ih =>
    exact ih _ (by simp [ha, hrl r (by simp)]) (fun r' h => hrl r' (by simp [h]))
      (fun r' h => hrd r' (by simp [h])) fun _ hx => by
        obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := List.mem_map.mp hx
        rw [length_addResidues, hd p1 (List.of_mem_zip hp).1,
          hrd r (by simp) p2 (List.of_mem_zip hp).2, min_self]

/-- `mkRelinResidues` maps an all-zero quadratic ciphertext with `rks.length = n` to the canonical
all-zero ciphertext for all `q : ℕ` (including `q = 0`). -/
theorem mkRelinResidues_zero_ct (n d q b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (hrks : rks.length = n) :
    mkRelinResidues d q b ℓ a' rks
        ⟨List.replicate d 0, List.replicate n (List.replicate d 0),
          List.replicate n (List.replicate n (List.replicate d 0))⟩ =
      ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ := by
  have hpad0 : padResidues d q (List.replicate d 0) = List.replicate d 0 :=
    padResidues_eq_replicate_zero d q _ fun _ hx => List.eq_of_mem_replicate hx
  have hdec (k : ℕ) : polyDecompResidues d q b k (List.replicate d 0) =
      List.replicate k (List.replicate d 0) :=
    polyDecompResidues_eq_replicate_zero d q b k _
      (Or.inr (Or.inr fun _ hx => List.eq_of_mem_replicate hx))
  have hin (k : ℕ) (v : List (List ℕ)) :
      negacyclicInnerResidues d q (List.replicate k (List.replicate d 0)) v =
        List.replicate d 0 :=
    negacyclicInnerResidues_zero_left d q _ v fun _ hp _ hx => by
      rw [List.eq_of_mem_replicate hp] at hx
      exact List.eq_of_mem_replicate hx
  unfold mkRelinResidues
  dsimp only
  simp only [hrks, List.length_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
  generalize hP : List.map _ (rks.zip (List.replicate n (List.replicate n (List.replicate d 0)))) =
    pairs
  have hrow : ∀ row ∈ pairs,
      row = List.replicate n (List.replicate d 0, List.replicate d 0, List.replicate d 0) :=
    fun _ hr => by
      obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp (hP.symm ▸ hr)
      rw [List.eq_of_mem_replicate (List.of_mem_zip hp).2]
      exact List.ext_getElem (by simp [hrks]) fun _ _ _ => by simp [hdec, hin]
  have hRS (sel : List ℕ × List ℕ × List ℕ → List ℕ)
      (hsel : sel (List.replicate d 0, List.replicate d 0, List.replicate d 0) = List.replicate d 0)
      : ∀ s ∈ pairs.map (fun row => (row.map sel).foldl (addResidues q) (List.replicate d 0)),
        s = List.replicate d 0 := fun _ hs => by
    obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp hs
    rw [hrow row hrm, List.map_replicate, hsel]
    exact foldl_addResidues_replicate_zero d q _ fun _ hx => List.eq_of_mem_replicate hx
  have hYM : pairs.map (fun row => (row.map fun (_, _, y) => y).foldl (addResidues q)
      (List.replicate d 0)) = List.replicate n (List.replicate d 0) :=
    List.eq_replicate_iff.mpr ⟨by simp [← hP, hrks], hRS (fun (_, _, y) => y) rfl⟩
  rw [foldl_zipAdd_replicate_zero q n d _ fun _ hr => by
      obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp hr
      simp [hrow row hrm],
    hYM, foldl_addResidues_replicate_zero d q _ (hRS (fun (_, y, _) => y) rfl)]
  exact MKCtResidues.ext
    (List.ext_getElem (by simp) fun _ _ _ => by simp [hpad0, subResidues_replicate_zero])
    (by rw [hpad0, subResidues_replicate_zero])

/-- Output mask count, polynomial length, and residue-range invariants for `mkAddResidues` at
nonzero modulus `q`. -/
theorem mkAddResidues_bounds {K M q : ℕ} (hq : q ≠ 0) {ct₁ ct₂ : MKCtResidues}
    (hk : ct₁.masks.length ≤ K) (hm : ∀ m ∈ ct₁.masks, m.length ≤ M) (hb : ct₁.body.length ≤ M) :
    let out := mkAddResidues q ct₁ ct₂
    out.masks.length ≤ K ∧ (∀ m ∈ out.masks, m.length ≤ M ∧ ∀ r ∈ m, r < q) ∧
      out.body.length ≤ M ∧ ∀ r ∈ out.body, r < q := by
  have hb' p1 p2 hp := addResidues_bounds M q (fun _ => hq) p1 p2 hp
  refine ⟨(List.length_map _).trans_le ((List.length_zip ▸ Nat.min_le_left _ _).trans hk),
    fun _ h => let ⟨⟨p1, p2⟩, hp, e⟩ := List.mem_map.mp h
      e ▸ hb' p1 p2 (hm _ (List.of_mem_zip hp).1),
    (hb' _ _ hb).1, (hb' _ _ hb).2⟩

/-- Exact encoded length of `encMKCtResidues`. -/
theorem length_encMKCtResidues (ct : MKCtResidues) :
    (encMKCtResidues ct).length =
      2 * (encList (encList encNat) ct.masks).length + 1 + (encList encNat ct.body).length := by
  simp only [encMKCtResidues, encMKCtResiduesFields, Function.Embedding.trans_apply,
    encProd_apply, List.length_append, length_delimit, encPolyVecResidues]
  rfl

/-- Encoded-length upper bound for `encMKCtResidues` from mask-count, degree, and modulus bounds.
-/
theorem encMKCtResidues_length_le_of_bounds (k d q : ℕ) (acc : MKCtResidues)
    (hk : acc.masks.length ≤ k)
    (hm : ∀ m ∈ acc.masks, m.length ≤ d ∧ ∀ r ∈ m, r < q)
    (hb : acc.body.length ≤ d ∧ ∀ r ∈ acc.body, r < q) :
    (encMKCtResidues acc).length ≤
      2 * (k * (2 * (d * (2 * (encNat q).length + 1)) + 1)) + 1 +
        d * (2 * (encNat q).length + 1) := by
  have hrow (l : List ℕ) (hl : l.length ≤ d ∧ ∀ r ∈ l, r < q) :=
    length_encList_le_mul encNat hl.1 fun _ hr => length_encNat_mono (hl.2 _ hr).le
  have h1 := length_encList_le_mul (encList encNat) hk fun m hmem => hrow m (hm m hmem)
  have h2 := hrow acc.body hb
  rw [length_encMKCtResidues]
  omega

private theorem mkRelin_pairs_info {d : ℕ} (rks : List MKRelinKeyResidues)
    (c2 : List (List (List ℕ)))
    (f : MKRelinKeyResidues → List ℕ → MKRelinKeyResidues → List ℕ × List ℕ × List ℕ)
    (hf : ∀ a c b, (f a c b).1.length = d ∧ (f a c b).2.1.length = d ∧ (f a c b).2.2.length = d) :
    let pairs := (rks.zip (c2 ++ List.replicate (rks.length - c2.length) [])).map
      fun p => (rks.zip (p.2 ++ List.replicate (rks.length - p.2.length) [])).map
        fun q => f p.1 q.2 q.1
    pairs.length = rks.length ∧ ∀ row ∈ pairs, row.length = rks.length ∧
      ∀ t ∈ row, t.1.length = d ∧ t.2.1.length = d ∧ t.2.2.length = d := by
  refine ⟨by
    simp only [List.length_map, List.length_zip, List.length_append, List.length_replicate]
    omega, fun _ hr => ?_⟩
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨by
    simp only [List.length_map, List.length_zip, List.length_append, List.length_replicate]
    omega, fun _ ht => by
    obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp ht
    exact hf _ _ _⟩

/-- Output mask count and polynomial length invariants for `mkRelinResidues`. -/
theorem mkRelinResidues_lengths {d q b ℓ : ℕ} {a' : List (List ℕ)}
    {rks : List MKRelinKeyResidues} {qct : MKQuadCtResidues} :
    (mkRelinResidues d q b ℓ a' rks qct).masks.length = rks.length ∧
      (∀ m ∈ (mkRelinResidues d q b ℓ a' rks qct).masks, m.length = d) ∧
      (mkRelinResidues d q b ℓ a' rks qct).body.length = d := by
  have hinfo := mkRelin_pairs_info (d := d) rks qct.c2
    (fun rkI c2IJ rkJ =>
      let u := polyDecompResidues d q b (min (max rkI.dVec.length rkJ.bVec.length) ℓ) c2IJ
      let v := polyDecompResidues d q b (min (max rkI.fVec.length a'.length) ℓ)
        (negacyclicInnerResidues d q u rkJ.bVec)
      (negacyclicInnerResidues d q u rkI.dVec,
        negacyclicInnerResidues d q v rkI.fVec,
        negacyclicInnerResidues d q v a'))
    (fun _ _ _ => by simp [negacyclicInnerResidues])
  unfold mkRelinResidues
  dsimp only at hinfo ⊢
  generalize hP : List.map _ (rks.zip (qct.c2 ++ List.replicate (rks.length - qct.c2.length) [])) =
    pairs
  have ⟨hlenP, hrow⟩ : pairs.length = rks.length ∧ ∀ row ∈ pairs, row.length = rks.length ∧
      ∀ t ∈ row, t.1.length = d ∧ t.2.1.length = d ∧ t.2.2.length = d := by
    rwa [← hP]
  have hZ := foldl_zipAdd_len (q := q) (n := rks.length) (d := d)
    (pairs.map fun row => row.map Prod.fst) (List.replicate rks.length (List.replicate d 0))
    (by simp) (fun _ hr => by
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp hr
      simp [(hrow r h).1])
    (fun _ hr _ hx => by
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact ((hrow r h).2 t ht).1)
    (fun _ hx => by simp [List.eq_of_mem_replicate hx])
  have hRS (sel : List ℕ × List ℕ × List ℕ → List ℕ)
      (hsel : ∀ r ∈ pairs, ∀ t ∈ r, (sel t).length = d) :
      ∀ s ∈ pairs.map (fun r => (r.map sel).foldl (addResidues q) (List.replicate d 0)),
        s.length = d := fun _ hs => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact length_foldl_addResidues q d _ _ (by simp) fun _ hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hsel r hr t ht
  refine ⟨by
      simp only [List.length_map, List.length_zip, List.length_append, List.length_replicate,
        hZ.1, hlenP]
      omega, fun _ hm => ?_, by
    rw [length_subResidues, (by simp [padResidues] : (padResidues d q qct.c0).length = d),
      length_foldl_addResidues q d _ _ (by simp)
        (hRS (fun (_, y, _) => y) fun r hr t ht => ((hrow r hr).2 t ht).2.1), min_self]⟩
  obtain ⟨⟨_, sZ, sYM⟩, hp, rfl⟩ := List.mem_map.mp hm
  rw [length_subResidues, length_subResidues, length_subResidues, List.length_replicate,
    (by simp [padResidues] : (padResidues d q _).length = d), min_self,
    hZ.2 sZ (List.of_mem_zip (List.of_mem_zip hp).2).1, min_self,
    hRS (fun (_, _, y) => y) (fun r hr t ht => ((hrow r hr).2 t ht).2.2)
      sYM (List.of_mem_zip (List.of_mem_zip hp).2).2, min_self]

/-- Output mask count and polynomial length invariants for `mkBGVMulResidues` on canonical
projections. -/
theorem mkBGVMulResidues_lengths {n d q b ℓ : ℕ}
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) :
    let out := mkBGVMulResidues d q b ℓ (polyVecResidues fun m => (a' m).coeffs)
      (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkCtResidues ct₁) (mkCtResidues ct₂)
    out.masks.length = n ∧ (∀ m ∈ out.masks, m.length = d) ∧ out.body.length = d := by
  simpa [mkBGVMulResidues] using mkRelinResidues_lengths (d := d) (q := q) (b := b) (ℓ := ℓ)
    (a' := polyVecResidues fun m => (a' m).coeffs)
    (rks := List.ofFn fun i => mkRelinKeyResidues (rks i))
    (qct := mkTensorMulResidues d q (mkCtResidues ct₁) (mkCtResidues ct₂))

/-! ### 4. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `mkAddResidues` is computable in uniform polynomial time with all inputs binary (no degree or
party-count parameter). -/
@[fun_prop]
theorem computableInPolyTime_mkAddResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → MKCtResidues}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkAddResidues (q x) (ct₁ x) (ct₂ x)) enc encMKCtResidues := by
  realize_ppt [mkAddResidues]

/-- `mkMulConstResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`c`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkMulConstResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {c : α → List ℕ} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkMulConstResidues (d x) (q x) (c x) (ct x))
      enc encMKCtResidues := by
  realize_ppt [mkMulConstResidues]

/-- `mkOfSingleResidues` is computable in uniform polynomial time with unary `n`, `d` and binary
party index `i` and single-key ciphertext `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkOfSingleResidues {α : Type} {enc : α ↪ List Bool}
    {n d i : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hi : ComputableInPolyTime i enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => mkOfSingleResidues (n x) (d x) (i x) (ct x))
      enc encMKCtResidues := by
  have heq : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = i p.1))
      (encProd enc encUnary) encBool := by
    have hj : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
    have hi' : ComputableInPolyTime (fun p : α × ℕ => i p.1) (encProd enc encUnary) encNat :=
      hi.comp (ComputableInPolyTime.fst enc encUnary)
    realize_ppt
  have hcell : ComputableInPolyTime
      (fun p : α × ℕ => if p.2 = i p.1 then (ct p.1).1 else List.replicate (d p.1) 0)
      (encProd enc encUnary) (encList encNat) := by
    have : (fun p : α × ℕ => if p.2 = i p.1 then (ct p.1).1 else List.replicate (d p.1) 0) =
        fun p : α × ℕ =>
          if decide (p.2 = i p.1) then (ct p.1).1 else List.replicate (d p.1) 0 :=
      funext fun p => by simp
    rw [this]
    realize_ppt
  have hmasks : ComputableInPolyTime
      (fun x => (List.range (n x)).map fun j =>
        if j = i x then (ct x).1 else List.replicate (d x) 0)
      enc encPolyVecResidues :=
    ComputableInPolyTime.mapWith hcell
      (by realize_ppt : ComputableInPolyTime (fun x => x) enc enc)
      (by realize_ppt : ComputableInPolyTime (fun x => List.range (n x)) enc (encList encUnary))
  exact encMKCtResidues_mk_polyTime hmasks (by realize_ppt)

/-- `mkTensorMulResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkTensorMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkTensorMulResidues (d x) (q x) (ct₁ x) (ct₂ x))
      enc encMKQuadCtResidues := by
  realize_ppt [mkTensorMulResidues]

/-- `mkRelinResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `a'`, `rks`, and `qct` (deriving `n := rks.length`). -/
@[fun_prop]
theorem computableInPolyTime_mkRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {a' : α → List (List ℕ)}
    {rks : α → List MKRelinKeyResidues} {qct : α → MKQuadCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (hqct : ComputableInPolyTime qct enc encMKQuadCtResidues) :
    ComputableInPolyTime (fun x => mkRelinResidues (d x) (q x) (b x) (ℓ x) (a' x) (rks x) (qct x))
      enc encMKCtResidues := by
  let P := List (List (List ℕ × List ℕ × List ℕ))
  let encP := encList (encList encQuadCtResidues)
  let encRow := encProd enc (encProd encMKRelinKeyResidues encPolyVecResidues)
  let encC := encProd encRow (encProd encMKRelinKeyResidues (encList encNat))
  let encT := encProd enc encP
  have hcell : ComputableInPolyTime
      (fun p : (α × (MKRelinKeyResidues × List (List ℕ))) × (MKRelinKeyResidues × List ℕ) =>
        let u := polyDecompResidues (d p.1.1) (q p.1.1) (b p.1.1)
          (min (max p.1.2.1.dVec.length p.2.1.bVec.length) (ℓ p.1.1)) p.2.2
        let v := polyDecompResidues (d p.1.1) (q p.1.1) (b p.1.1)
          (min (max p.1.2.1.fVec.length (a' p.1.1).length) (ℓ p.1.1))
          (negacyclicInnerResidues (d p.1.1) (q p.1.1) u p.2.1.bVec)
        (negacyclicInnerResidues (d p.1.1) (q p.1.1) u p.1.2.1.dVec,
          negacyclicInnerResidues (d p.1.1) (q p.1.1) v p.1.2.1.fVec,
          negacyclicInnerResidues (d p.1.1) (q p.1.1) v (a' p.1.1))) encC encQuadCtResidues := by
    have hℓC : ComputableInPolyTime (fun p => ℓ p.1.1) encC encNat := by realize_ppt
    have _ := ComputableInPolyTime.binary_min_unary' (by realize_ppt : ComputableInPolyTime
      (fun p => max p.1.2.1.dVec.length p.2.1.bVec.length) encC encUnary) hℓC
    have _ := ComputableInPolyTime.binary_min_unary' (by realize_ppt : ComputableInPolyTime
      (fun p => max p.1.2.1.fVec.length (a' p.1.1).length) encC encUnary) hℓC
    realize_ppt
  have hpairs := ComputableInPolyTime.mapWith (ComputableInPolyTime.mapWith hcell
      ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime (fun p => (rks p.1).zip
        (p.2.2 ++ List.replicate ((rks p.1).length - p.2.2.length) [])) encRow _))
    ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime (fun x => (rks x).zip
      ((qct x).c2 ++ List.replicate ((rks x).length - (qct x).c2.length) [])) enc _)
  have hdT := hd.comp (ComputableInPolyTime.fst enc encP)
  have hqT := hq.comp (ComputableInPolyTime.fst enc encP)
  have hsumZ := computableInPolyTime_foldl_zipAdd hdT hqT
    (by realize_ppt : ComputableInPolyTime (fun t => (rks t.1).length) encT encUnary)
    (by realize_ppt : ComputableInPolyTime (fun t => t.2.map (·.map Prod.fst)) encT _)
  have hsumRow (sel : List ℕ × List ℕ × List ℕ → List ℕ)
      (hsel : ComputableInPolyTime sel encQuadCtResidues (encList encNat)) :=
    ComputableInPolyTime.mapWith (computableInPolyTime_foldl_addResidues
      (hdT.comp (ComputableInPolyTime.fst encT _)) (hqT.comp (ComputableInPolyTime.fst encT _))
      (by realize_ppt : ComputableInPolyTime (fun p => p.2.map sel) (encProd encT _) _))
      ComputableInPolyTime.id' (ComputableInPolyTime.snd enc encP)
  have hmasksT := (by realize_ppt : ComputableInPolyTime (fun p : (α × P) × (_ × _) =>
      (((qct p.1.1).c1 ++ List.replicate ((rks p.1.1).length - (qct p.1.1).c1.length) []).zip
        (p.2.1.zip p.2.2)).map fun (c1t, sZ, sYM) => subResidues (q p.1.1) (subResidues (q p.1.1)
          (subResidues (q p.1.1) (List.replicate (d p.1.1) 0) (padResidues (d p.1.1) (q p.1.1) c1t))
          sZ) sYM) (encProd encT (encProd encPolyVecResidues encPolyVecResidues)) _).comp
    (ComputableInPolyTime.id'.prod (hsumZ.prod (hsumRow (fun (_, _, yM) => yM) (by realize_ppt))))
  have hbodyT := (by realize_ppt : ComputableInPolyTime
    (fun p : (α × P) × List ℕ => subResidues (q p.1.1)
      (padResidues (d p.1.1) (q p.1.1) (qct p.1.1).c0) p.2) (encProd encT (encList encNat)) _).comp
    (ComputableInPolyTime.id'.prod (computableInPolyTime_foldl_addResidues hdT hqT
      (hsumRow (fun (_, yB, _) => yB) (by realize_ppt))))
  exact (encMKCtResidues_mk_polyTime hmasksT hbodyT).comp (ComputableInPolyTime.id'.prod hpairs)

/-- `mkBGVMulResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `a'`, `rks`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {a' : α → List (List ℕ)}
    {rks : α → List MKRelinKeyResidues} {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkBGVMulResidues (d x) (q x) (b x) (ℓ x) (a' x) (rks x) (ct₁ x) (ct₂ x))
      enc encMKCtResidues := by
  realize_ppt [mkBGVMulResidues]

/-! ### 5. Active, Zero-Corner, and Guard-Separation Witnesses -/

private def mkWitPoly (a b c d : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def mkWitCt₁ : MKCiphertext 2 4 17 where
  masks := ![mkWitPoly 1 3 5 7, mkWitPoly 2 4 6 8]
  body := mkWitPoly 9 11 13 15

private def mkWitCt₂ : MKCiphertext 2 4 17 where
  masks := ![mkWitPoly 4 1 9 2, mkWitPoly 3 8 5 12]
  body := mkWitPoly 6 10 2 14

private def mkWitA' : Fin 2 → Negacyclic (ZMod 17) 4 :=
  ![mkWitPoly 5 2 1 6, mkWitPoly 3 7 4 9]

private def mkWitRks : Fin 2 → MKRelinKey 4 17 2 :=
  ![{ bVec := ![mkWitPoly 1 2 3 4, mkWitPoly 5 6 7 8]
      dVec := ![mkWitPoly 2 5 1 9, mkWitPoly 4 3 8 2]
      fVec := ![mkWitPoly 7 1 4 3, mkWitPoly 6 2 9 5] },
    { bVec := ![mkWitPoly 3 1 6 2, mkWitPoly 8 4 2 7]
      dVec := ![mkWitPoly 9 2 5 1, mkWitPoly 1 7 3 6]
      fVec := ![mkWitPoly 4 8 3 5, mkWitPoly 2 6 1 9] }]

private def mkWitSingle : Ciphertext 4 17 :=
  ⟨mkWitPoly 3 5 7 9, mkWitPoly 11 13 15 1⟩

-- Active `n = 2, d = 4, q = 17, b = 2, ℓ = 2` pinned outputs and agreements for all 6 ops.
private example :
    mkAddResidues 17 (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) =
        ⟨[[5, 4, 14, 9], [5, 12, 11, 3]], [15, 4, 15, 12]⟩ ∧
      mkCtResidues (mkWitCt₁.add mkWitCt₂) =
        ⟨[[5, 4, 14, 9], [5, 12, 11, 3]], [15, 4, 15, 12]⟩ := by
  have h : mkAddResidues 17 (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) =
      ⟨[[5, 4, 14, 9], [5, 12, 11, 3]], [15, 4, 15, 12]⟩ :=
    MKCtResidues.ext (by decide) (by decide)
  exact ⟨h, (mkAddResidues_eq (by decide) mkWitCt₁ mkWitCt₂).symm.trans h⟩

private example :
    let c := mkWitPoly 2 3 5 7
    mkMulConstResidues 4 17 (polyResidues c.coeffs) (mkCtResidues mkWitCt₁) =
        ⟨[[3, 7, 9, 0], [7, 0, 12, 0]], [1, 2, 16, 0]⟩ ∧
      mkCtResidues (mkWitCt₁.mulConst c) = ⟨[[3, 7, 9, 0], [7, 0, 12, 0]], [1, 2, 16, 0]⟩ := by
  intro c
  have h : mkMulConstResidues 4 17 (polyResidues c.coeffs) (mkCtResidues mkWitCt₁) =
      ⟨[[3, 7, 9, 0], [7, 0, 12, 0]], [1, 2, 16, 0]⟩ :=
    MKCtResidues.ext (by decide) (by decide)
  exact ⟨h, (mkMulConstResidues_eq (by decide) c mkWitCt₁).symm.trans h⟩

private example :
    mkOfSingleResidues 2 4 1 (ctResidues mkWitSingle) =
        ⟨[[0, 0, 0, 0], [3, 5, 7, 9]], [11, 13, 15, 1]⟩ ∧
      mkCtResidues (MKCiphertext.ofSingle (1 : Fin 2) mkWitSingle) =
        ⟨[[0, 0, 0, 0], [3, 5, 7, 9]], [11, 13, 15, 1]⟩ := by
  have h : mkOfSingleResidues 2 4 1 (ctResidues mkWitSingle) =
      ⟨[[0, 0, 0, 0], [3, 5, 7, 9]], [11, 13, 15, 1]⟩ :=
    MKCtResidues.ext (by decide) (by decide)
  exact ⟨h, (mkOfSingleResidues_eq (1 : Fin 2) mkWitSingle).symm.trans h⟩

private example :
    let out : MKQuadCtResidues :=
      ⟨[13, 12, 13, 11], [[13, 11, 7, 4], [1, 12, 6, 3]],
        [[[14, 8, 1, 11], [5, 7, 11, 3]], [[6, 2, 13, 10], [0, 1, 15, 14]]]⟩
    mkTensorMulResidues 4 17 (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out ∧
      mkQuadCtResidues (tensorMul mkWitCt₁ mkWitCt₂) = out := by
  intro out
  have h : mkTensorMulResidues 4 17 (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out :=
    MKQuadCtResidues.ext (by decide) (by decide) (by decide)
  exact ⟨h, (mkTensorMulResidues_eq (by decide) mkWitCt₁ mkWitCt₂).symm.trans h⟩

private example :
    let aL := polyVecResidues fun m => (mkWitA' m).coeffs
    let rL := List.ofFn fun i => mkRelinKeyResidues (mkWitRks i)
    let out : MKCtResidues := ⟨[[2, 14, 9, 15], [9, 13, 2, 13]], [10, 7, 12, 13]⟩
    mkRelinResidues 4 17 2 2 aL rL (mkQuadCtResidues (tensorMul mkWitCt₁ mkWitCt₂)) = out ∧
      mkCtResidues (mkRelin 2 mkWitA' mkWitRks (tensorMul mkWitCt₁ mkWitCt₂)) = out ∧
      mkBGVMulResidues 4 17 2 2 aL rL (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out ∧
      mkCtResidues (bgvMul 2 mkWitA' mkWitRks mkWitCt₁ mkWitCt₂) = out := by
  intro aL rL out
  have hB : mkBGVMulResidues 4 17 2 2 aL rL (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out :=
    MKCtResidues.ext (by decide) (by decide)
  have hR : mkRelinResidues 4 17 2 2 aL rL (mkQuadCtResidues (tensorMul mkWitCt₁ mkWitCt₂)) =
      out := by
    rw [← mkTensorMulResidues_eq (by decide) mkWitCt₁ mkWitCt₂]
    exact hB
  exact ⟨hR,
    (mkRelinResidues_eq (by decide) 2 mkWitA' mkWitRks (tensorMul mkWitCt₁ mkWitCt₂)).symm.trans hR,
    hB, (mkBGVMulResidues_eq (by decide) 2 mkWitA' mkWitRks mkWitCt₁ mkWitCt₂).symm.trans hB⟩

-- Active `ℓ = 0, q = 17` boundary for `mkRelinResidues` and `mkBGVMulResidues`.
private example :
    let a0 : Fin 0 → Negacyclic (ZMod 17) 4 := Fin.elim0
    let rk0 : Fin 2 → MKRelinKey 4 17 0 := fun _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let out : MKCtResidues := ⟨[[4, 6, 10, 13], [16, 5, 11, 14]], [13, 12, 13, 11]⟩
    mkBGVMulResidues 4 17 2 0 (polyVecResidues fun m => (a0 m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rk0 i))
        (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out ∧
      mkCtResidues (bgvMul 2 a0 rk0 mkWitCt₁ mkWitCt₂) = out := by
  intro a0 rk0 out
  have h : mkBGVMulResidues 4 17 2 0 (polyVecResidues fun m => (a0 m).coeffs)
      (List.ofFn fun i => mkRelinKeyResidues (rk0 i))
      (mkCtResidues mkWitCt₁) (mkCtResidues mkWitCt₂) = out :=
    MKCtResidues.ext (by decide) (by decide)
  exact ⟨h, (mkBGVMulResidues_eq (by decide) 2 a0 rk0 mkWitCt₁ mkWitCt₂).symm.trans h⟩

-- Zero-corner agreements (`d = 0, n = 0, ℓ = 0, q = 0` and `d = 1, q = 0`).
private example :
    let z0 := fun {n : ℕ} =>
      (⟨fun _ => Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩ :
        MKCiphertext n 0 0)
    let rk0 := fun {n ℓ : ℕ} =>
      (fun _ => ⟨fun _ => Negacyclic.ofCoeffs Fin.elim0,
        fun _ => Negacyclic.ofCoeffs Fin.elim0,
        fun _ => Negacyclic.ofCoeffs Fin.elim0⟩ : Fin n → MKRelinKey 0 0 ℓ)
    let a0 : Fin 2 → Negacyclic (ZMod 0) 0 := fun _ => Negacyclic.ofCoeffs Fin.elim0
    mkAddResidues 0 (mkCtResidues (z0 (n := 2))) (mkCtResidues (z0 (n := 2))) =
        mkCtResidues ((z0 (n := 2)).add (z0 (n := 2))) ∧
      mkMulConstResidues 0 0
          (polyResidues (Negacyclic.ofCoeffs Fin.elim0 : Negacyclic (ZMod 0) 0).coeffs)
          (mkCtResidues (z0 (n := 2))) =
        mkCtResidues ((z0 (n := 2)).mulConst (Negacyclic.ofCoeffs Fin.elim0)) ∧
      mkOfSingleResidues 0 0 0 ([], []) = ⟨[], []⟩ ∧
      mkOfSingleResidues 1 0 0
          (ctResidues (⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩ :
            Ciphertext 0 0)) =
        mkCtResidues (MKCiphertext.ofSingle (0 : Fin 1)
          (⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩ : Ciphertext 0 0)) ∧
      mkTensorMulResidues 0 0 (mkCtResidues (z0 (n := 2))) (mkCtResidues (z0 (n := 2))) =
        mkQuadCtResidues (tensorMul (z0 (n := 2)) (z0 (n := 2))) ∧
      mkRelinResidues 0 0 2 2 (polyVecResidues fun m => (a0 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 (n := 2) (ℓ := 2) i))
          (mkQuadCtResidues (tensorMul (z0 (n := 2)) (z0 (n := 2)))) =
        mkCtResidues (mkRelin 2 a0 (rk0 (n := 2) (ℓ := 2))
          (tensorMul (z0 (n := 2)) (z0 (n := 2)))) ∧
      mkBGVMulResidues 0 0 2 2 (polyVecResidues fun m => (a0 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 (n := 2) (ℓ := 2) i))
          (mkCtResidues (z0 (n := 2))) (mkCtResidues (z0 (n := 2))) =
        mkCtResidues (bgvMul 2 a0 (rk0 (n := 2) (ℓ := 2)) (z0 (n := 2)) (z0 (n := 2))) :=
  ⟨mkAddResidues_eq (by decide) _ _,
    mkMulConstResidues_eq (by decide) _ _,
    rfl,
    mkOfSingleResidues_eq (0 : Fin 1) _,
    mkTensorMulResidues_eq (by decide) _ _,
    mkRelinResidues_eq (by decide) _ _ _ _,
    mkBGVMulResidues_eq (by decide) _ _ _ _ _⟩

private example :
    let ct1 : MKCiphertext 2 1 0 :=
      ⟨![Negacyclic.ofCoeffs ![-2], Negacyclic.ofCoeffs ![3]], Negacyclic.ofCoeffs ![-5]⟩
    let ct0a : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-3]⟩
    let ct0b : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![4]⟩
    let c : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![-7]
    let a0 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let rk0 : Fin 0 → MKRelinKey 1 0 0 := Fin.elim0
    mkMulConstResidues 1 0 (polyResidues c.coeffs) (mkCtResidues ct1) =
        mkCtResidues (ct1.mulConst c) ∧
      mkTensorMulResidues 1 0 (mkCtResidues ct0a) (mkCtResidues ct0b) =
        mkQuadCtResidues (tensorMul ct0a ct0b) ∧
      mkRelinResidues 1 0 2 0 (polyVecResidues fun m => (a0 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 i))
          (mkQuadCtResidues (tensorMul ct0a ct0b)) =
        mkCtResidues (mkRelin 2 a0 rk0 (tensorMul ct0a ct0b)) ∧
      mkBGVMulResidues 1 0 2 0 (polyVecResidues fun m => (a0 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 i))
          (mkCtResidues ct0a) (mkCtResidues ct0b) =
        mkCtResidues (bgvMul 2 a0 rk0 ct0a ct0b) :=
  ⟨mkMulConstResidues_eq (by decide) _ _,
    mkTensorMulResidues_eq (by decide) _ _,
    mkRelinResidues_eq (by decide) _ _ _ _,
    mkBGVMulResidues_eq (by decide) _ _ _ _ _⟩

-- Guard-separation witnesses at `q = 0` for every disjunct of every kept guard.
private example :
    let ct1 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let ct2 : MKCiphertext 0 1 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let x2 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![0, 1]
    let ct2a : MKCiphertext 0 2 0 := ⟨Fin.elim0, x2⟩
    let p1 : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![0]⟩
    let p2 : MKCiphertext 1 1 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![1]⟩
    let rk0 : Fin 1 → MKRelinKey 1 0 0 := fun _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let rk0d2 : Fin 0 → MKRelinKey 2 0 0 := Fin.elim0
    let a01 : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let a02 : Fin 0 → Negacyclic (ZMod 0) 2 := Fin.elim0
    let q1 : MKQuadCiphertext 1 1 0 :=
      ⟨Negacyclic.ofCoeffs ![0], ![Negacyclic.ofCoeffs ![1]], fun _ _ => Negacyclic.ofCoeffs ![0]⟩
    mkAddResidues 0 (mkCtResidues ct1) (mkCtResidues ct2) ≠ mkCtResidues (ct1.add ct2) ∧
      mkMulConstResidues 2 0 (polyResidues x2.coeffs) (mkCtResidues ct2a) ≠
        mkCtResidues (ct2a.mulConst x2) ∧
      mkTensorMulResidues 1 0 (mkCtResidues p1) (mkCtResidues p2) ≠
        mkQuadCtResidues (tensorMul p1 p2) ∧
      mkTensorMulResidues 2 0 (mkCtResidues ct2a) (mkCtResidues ct2a) ≠
        mkQuadCtResidues (tensorMul ct2a ct2a) ∧
      mkRelinResidues 1 0 2 0 (polyVecResidues fun m => (a01 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 i)) (mkQuadCtResidues q1) ≠
        mkCtResidues (mkRelin 2 a01 rk0 q1) ∧
      mkBGVMulResidues 1 0 2 0 (polyVecResidues fun m => (a01 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0 i))
          (mkCtResidues p1) (mkCtResidues p2) ≠
        mkCtResidues (bgvMul 2 a01 rk0 p1 p2) ∧
      mkBGVMulResidues 2 0 2 0 (polyVecResidues fun m => (a02 m).coeffs)
          (List.ofFn fun i => mkRelinKeyResidues (rk0d2 i))
          (mkCtResidues ct2a) (mkCtResidues ct2a) ≠
        mkCtResidues (bgvMul 2 a02 rk0d2 ct2a ct2a) :=
  ⟨fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKQuadCtResidues.c1 h) (by decide),
    fun h => absurd (congrArg MKQuadCtResidues.c0 h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide)⟩

end Cslib.Crypto.RLWE.MultiKey
