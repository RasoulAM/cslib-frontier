/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism.Native
public import CslibFrontier.Crypto.Computational.RLWE.RGSW
public import CslibFrontier.Crypto.Computational.RLWE.Tensor

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for RLWE Key-Switching, Relinearization, and RGSW

Provides full-input polynomial-time native `List ℕ` realizations and uniform
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the deterministic RLWE key-switching and
RGSW operations over `Negacyclic (ZMod q) d`:

1. **Residue representations** (`encCtResidues`, `encQuadCtResidues`, `encKeySwitchKeyResidues`,
   `encRGSWResidues`, `ctResidues`, `quadCtResidues`, `kskResidues`, `rgswResidues`):
   pair- and list-framed binary residue encodings for RLWE ciphertexts, quadratic ciphertexts,
   key-switching keys, and RGSW ciphertexts.
2. **Base-`2^b` gadget decomposition** (`polyDecompResidues`):
   exact realization of `fun j => castPoly (polyDecomp b ℓ a j)` with unary degree `d` and gadget
   length `ℓ`, and binary modulus `q` and digit bit-width `b` (capping the mask exponent at
   `min v.size b` so no unary encoding of `b` is required).
3. **Ciphertext arithmetic, key-switching, relinearization, and automorphisms**
   (`ctAddResidues`, `ctSubResidues`, `ctNegResidues`, `ctScalarMulResidues`, `ctMulConstResidues`,
   `monomialMulResidues`, `ctMonomialMulResidues`,
   `keySwitchWithResidues`, `keySwitchResidues`, `ctTensorResidues`, `relinResidues`,
   `mulRelinResidues`, `automorphKeySwitchResidues`).
   Monomial rotation reduces `e` modulo `2 * d` (using `0` when `d = 0`) so `e` stays binary
   (`encNat`).
   Key-switching caps the decomposition length at `min ksk.length ℓ` so `ℓ` is binary (`encNat`),
   and automorphism key-switching reduces `k` modulo `2 * d` (returning `0` when `d = 0`) so `k`
   is binary (`encNat`).
4. **RGSW external product and CMux** (`rgswExternalProductResidues`, `rgswCMuxResidues`),
   capping the mask and body decomposition lengths at `min C.1.length ℓ` and `min C.2.length ℓ` so
   `ℓ` is binary (`encNat`).

## Scope

This module supplies native residue-list representation arithmetic and uniform polynomial-time
Turing machine certificates for `polyDecomp`, `Ciphertext` operations, `keySwitch`, `tensorMul`,
`relin`, `mulRelin`, `automorphKeySwitch`, `rgswExternalProduct`, and `rgswCMux`.
Rounded rescaling (such as BFV integer multiplication/rescaling), sampling, and hardness or
security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.encCtResidues`, `Cslib.Crypto.RLWE.encQuadCtResidues`,
  `Cslib.Crypto.RLWE.encKeySwitchKeyResidues`, `Cslib.Crypto.RLWE.encRGSWResidues`:
  framed binary residue encodings for ciphertexts, quadratic ciphertexts, key-switching keys, and
  RGSW ciphertexts.
* `Cslib.Crypto.RLWE.ctResidues`, `Cslib.Crypto.RLWE.quadCtResidues`,
  `Cslib.Crypto.RLWE.kskResidues`, `Cslib.Crypto.RLWE.kskFamilyResidues`,
  `Cslib.Crypto.RLWE.rgswResidues`:
  canonical residue-list projections of the algebraic records and key-switching key families.
* `Cslib.Crypto.RLWE.polyDecompResidues`: native base-`2^b` gadget decomposition modulo `q`.
* `Cslib.Crypto.RLWE.ctAddResidues`, `Cslib.Crypto.RLWE.ctSubResidues`,
  `Cslib.Crypto.RLWE.ctNegResidues`, `Cslib.Crypto.RLWE.ctScalarMulResidues`,
  `Cslib.Crypto.RLWE.ctMulConstResidues`,
  `Cslib.Crypto.RLWE.monomialMulResidues`, `Cslib.Crypto.RLWE.ctMonomialMulResidues`:
  native RLWE ciphertext arithmetic and negacyclic multiplication by `X^e`.
* `Cslib.Crypto.RLWE.keySwitchWithResidues`, `Cslib.Crypto.RLWE.keySwitchResidues`,
  `Cslib.Crypto.RLWE.ctTensorResidues`, `Cslib.Crypto.RLWE.relinResidues`,
  `Cslib.Crypto.RLWE.mulRelinResidues`, `Cslib.Crypto.RLWE.automorphKeySwitchResidues`:
  native digit-vector and base-`2^b` key-switching, tensoring, relinearization, and automorphism
  key-switching.
* `Cslib.Crypto.RLWE.rgswExternalProductResidues`, `Cslib.Crypto.RLWE.rgswCMuxResidues`:
  native RGSW external product and homomorphic CMux.

## Main results

* `Cslib.Crypto.RLWE.ctResidues_cast`: `ctResidues` is invariant under casting along `q₁ = q₂`.
* `Cslib.Crypto.RLWE.keySwitchWithResidues_zero_q0`: at `q = 0`, `keySwitchWithResidues` returns
  `(List.replicate d 0, List.replicate d 0)` whenever the padded body is `List.replicate d 0`.
* `Cslib.Crypto.RLWE.polyDecompResidues_eq_replicate_zero`: `polyDecompResidues` collapses to
  `List.replicate ℓ (List.replicate d 0)` whenever `b = 0`, `ℓ = 0`, or every entry of `p` is `0`.
* `Cslib.Crypto.RLWE.polyDecompResidues_eq`, `Cslib.Crypto.RLWE.ctAddResidues_eq`,
  `Cslib.Crypto.RLWE.ctSubResidues_eq`, `Cslib.Crypto.RLWE.ctNegResidues_eq`,
  `Cslib.Crypto.RLWE.ctScalarMulResidues_eq`,
  `Cslib.Crypto.RLWE.ctMulConstResidues_eq`, `Cslib.Crypto.RLWE.monomialMulResidues_eq`,
  `Cslib.Crypto.RLWE.ctMonomialMulResidues_eq`, `Cslib.Crypto.RLWE.keySwitchWithResidues_eq`,
  `Cslib.Crypto.RLWE.keySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.ctTensorResidues_eq`, `Cslib.Crypto.RLWE.relinResidues_eq`,
  `Cslib.Crypto.RLWE.mulRelinResidues_eq`, `Cslib.Crypto.RLWE.automorphKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.automorphKeySwitchResidues_bounds`,
  `Cslib.Crypto.RLWE.rgswExternalProductResidues_eq`, `Cslib.Crypto.RLWE.rgswCMuxResidues_eq`:
  exact agreement with the corresponding algebraic operations on canonical residue projections
  (and output length/`< q` residue bounds for `automorphKeySwitchResidues` under
  `d ≠ 0 → q ≠ 0`).
* `Cslib.Crypto.RLWE.computableInPolyTime_polyDecompResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctAddResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctSubResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctNegResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctScalarMulResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctMulConstResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_monomialMulResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctMonomialMulResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_keySwitchWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_keySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ctTensorResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_relinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_mulRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_automorphKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rgswExternalProductResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rgswCMuxResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_minSizeSubOne`,
  `Cslib.Crypto.RLWE.computableInPolyTime_powMinSize`:
  uniform polynomial-time Turing machine witnesses.
* `Cslib.Crypto.RLWE.polyResidues_zero`, `Cslib.Crypto.RLWE.ctResidues_zero`,
  `Cslib.Crypto.RLWE.ctResidues_one`, `Cslib.Crypto.RLWE.negResidues_polyResidues`,
  `Cslib.Crypto.RLWE.padResidues_polyResidues`, `Cslib.Crypto.RLWE.kskResidues_map_fst`,
  `Cslib.Crypto.RLWE.kskResidues_map_snd`, `Cslib.Crypto.RLWE.kskFamilyResidues_length`,
  `Cslib.Crypto.RLWE.kskFamilyResidues_getD`, `Cslib.Crypto.RLWE.kskFamilyResidues_succ'`,
  `Cslib.Crypto.RLWE.negacyclicInnerResidues_castPoly`,
  `Cslib.Crypto.RLWE.galoisAutomorphResidues_mod_polyResidues`: auxiliary residue-list projection,
  inner-product, and reduced-exponent automorphism lemmas reused by key-switching realizations.
* `Cslib.Crypto.RLWE.padResidues_bounds`,
  `Cslib.Crypto.RLWE.ctAddResidues_bounds`, `Cslib.Crypto.RLWE.relinResidues_bounds`,
  `Cslib.Crypto.RLWE.monomialMulResidues_bounds`,
  `Cslib.Crypto.RLWE.encCtResidues_length_le_of_bounds`: length and residue-bound invariants for
  polynomial-time residue arithmetic, monomial-rotation, and ciphertext folds.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 6(3), 1–36, 2014.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, 3–33, 2016.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, 465–482, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, 850–867, 2012.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, 75–92, 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic Cslib.Crypto Turing.MultiTapeTM

/-! ### Residue-List Encodings and Projections -/

/-- Encoding of an RLWE ciphertext residue pair `(mask, body)`: `encProd` framing two
`encList encNat` coefficient lists with each residue in binary (`encNat`). -/
abbrev encCtResidues : (List ℕ × List ℕ) ↪ List Bool :=
  encProd (encList encNat) (encList encNat)

/-- Encoding of a degree-2 ciphertext residue triple `(c0, (c1, c2))`: right-nested `encProd`
framing three `encList encNat` coefficient lists with each residue in binary (`encNat`). -/
abbrev encQuadCtResidues : (List ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encProd (encList encNat) (encProd (encList encNat) (encList encNat))

/-- Encoding of a key-switching key residue list: `encList` framing `encCtResidues` entries in
gadget digit order, with each residue in binary (`encNat`). -/
abbrev encKeySwitchKeyResidues : List (List ℕ × List ℕ) ↪ List Bool :=
  encList encCtResidues

/-- Encoding of an RGSW ciphertext residue pair `(maskPart, bodyPart)`: `encProd` framing two
`encKeySwitchKeyResidues` lists, with each residue in binary (`encNat`). -/
abbrev encRGSWResidues : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ↪ List Bool :=
  encProd encKeySwitchKeyResidues encKeySwitchKeyResidues

/-- Canonical residue-list pair `(mask, body)` of an RLWE ciphertext. -/
@[expose] def ctResidues {d q : ℕ} (ct : Ciphertext d q) : List ℕ × List ℕ :=
  (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs)

/-- `ctResidues` is invariant under transporting a ciphertext along a modulus equality
`q₁ = q₂`. -/
theorem ctResidues_cast {d q₁ q₂ : ℕ} (h : q₁ = q₂) (ct : Ciphertext d q₁) :
    ctResidues (h ▸ ct) = ctResidues ct := by
  subst h
  rfl

/-- Canonical residue-list triple `(c0, (c1, c2))` of a degree-2 RLWE ciphertext. -/
@[expose] def quadCtResidues {d q : ℕ} (qct : QuadCiphertext (ZMod q) d) :
    List ℕ × List ℕ × List ℕ :=
  (polyResidues qct.c0.coeffs, polyResidues qct.c1.coeffs, polyResidues qct.c2.coeffs)

/-- Canonical residue-list vector of a base-`2^b` key-switching key, in gadget digit order. -/
@[expose] def kskResidues {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j => ctResidues (ksk.entries j)

/-- Canonical residue-list vector of a family of `n` base-`2^b` key-switching keys. -/
@[expose] def kskFamilyResidues {d q ℓ n : ℕ} (f : Fin n → KeySwitchKey d q ℓ) :
    List (List (List ℕ × List ℕ)) :=
  List.ofFn fun i => kskResidues (f i)

/-- `kskFamilyResidues` preserves the family length `n`. -/
@[simp] theorem kskFamilyResidues_length {d q ℓ n : ℕ} (f : Fin n → KeySwitchKey d q ℓ) :
    (kskFamilyResidues f).length = n := by
  simp [kskFamilyResidues]

/-- Looking up an in-bounds index `i < n` in `kskFamilyResidues f` returns
`kskResidues (f ⟨i, hi⟩)`. -/
theorem kskFamilyResidues_getD {d q ℓ n : ℕ} (f : Fin n → KeySwitchKey d q ℓ)
    {i : ℕ} (hi : i < n) (dflt : List (List ℕ × List ℕ)) :
    (kskFamilyResidues f).getD i dflt = kskResidues (f ⟨i, hi⟩) := by
  simp [kskFamilyResidues, List.getD_eq_getElem?_getD, hi]

/-- Splitting the last key off `kskFamilyResidues f` for `n + 1` keys. -/
theorem kskFamilyResidues_succ' {d q ℓ n : ℕ} (f : Fin (n + 1) → KeySwitchKey d q ℓ) :
    kskFamilyResidues f =
      kskFamilyResidues (fun i => f i.castSucc) ++ [kskResidues (f (Fin.last n))] := by
  rw [kskFamilyResidues, kskFamilyResidues, List.ofFn_succ', List.concat_eq_append]

/-- Canonical residue-list pair `(maskPart, bodyPart)` of an RGSW ciphertext. -/
@[expose] def rgswResidues {d q ℓ : ℕ} (C : RGSWCiphertext d q ℓ) :
    List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  (List.ofFn fun j => ctResidues (C.maskPart j), List.ofFn fun j => ctResidues (C.bodyPart j))

/-! ### Native Residue-List Operations -/

/-- Native base-`2^b` gadget decomposition modulo `q`, outputting `ℓ` residue lists of length
`d`. Each entry computes `((v >>> (j * b)) % 2 ^ min v.size b) % q` on `v = p.getD i 0 % q`,
which agrees with `((v / 2 ^ (j * b)) % 2 ^ b) % q` for all `v, b, q, j : ℕ` while keeping `b`
in binary (`encNat`). -/
@[expose] def polyDecompResidues (d q b ℓ : ℕ) (p : List ℕ) : List (List ℕ) :=
  (List.range ℓ).map fun j =>
    (List.range d).map fun i =>
      let v := p.getD i 0 % q
      ((v >>> (j * b)) % 2 ^ min v.size b) % q

/-- Native componentwise RLWE ciphertext addition modulo `q`, truncating each component to the
shorter input list. -/
@[expose] def ctAddResidues (q : ℕ) (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (addResidues q ct₁.1 ct₂.1, addResidues q ct₁.2 ct₂.2)

/-- Native componentwise RLWE ciphertext subtraction modulo `q`, truncating each component to the
shorter input list. -/
@[expose] def ctSubResidues (q : ℕ) (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (subResidues q ct₁.1 ct₂.1, subResidues q ct₁.2 ct₂.2)

/-- Native componentwise RLWE ciphertext negation modulo `q`, producing length-`d` canonical
residue lists. -/
@[expose] def ctNegResidues (d q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (subResidues q (List.replicate d 0) (padResidues d q ct.1),
   subResidues q (List.replicate d 0) (padResidues d q ct.2))

/-- Native componentwise scaling of an RLWE ciphertext by a signed binary integer scalar `c`
modulo `q` (independent of degree `d`). -/
@[expose] def ctScalarMulResidues (q : ℕ) (c : ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (ct.1.map fun (r : ℕ) => (c * (r : ℤ) % (q : ℤ)).toNat,
    ct.2.map fun (r : ℕ) => (c * (r : ℤ) % (q : ℤ)).toNat)

/-- Native componentwise scaling of an RLWE ciphertext by a plaintext polynomial `c` modulo `q`. -/
@[expose] def ctMulConstResidues (d q : ℕ) (c : List ℕ) (ct : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  (negacyclicMulResidues d q c ct.1, negacyclicMulResidues d q c ct.2)

/-- Native negacyclic multiplication by `X^e` modulo `q` on a length-`d` coefficient list. Reduces
`e` modulo `2 * d` (using `0` when `d = 0`), keeping `e` in binary (`encNat`). -/
@[expose] def monomialMulResidues (d q e : ℕ) (p : List ℕ) : List ℕ :=
  let e' := if d = 0 then 0 else e % (2 * d)
  let r := e' % d
  let qbit := e' / d
  (List.range d).map fun i =>
    let idx := if r ≤ i then i - r else d + i - r
    let v := p.getD idx 0 % q
    if (qbit + if r ≤ i then 0 else 1) % 2 = 0 then v else (q - v) % q

/-- Native negacyclic multiplication of an RLWE ciphertext residue pair by `X^e` modulo `q`. -/
@[expose] def ctMonomialMulResidues (d q e : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (monomialMulResidues d q e ct.1, monomialMulResidues d q e ct.2)

/-- Native RLWE key-switching of `ct` using precomputed gadget digit residue vectors `u` and
key-switching key `ksk`, producing length-`d` canonical residue lists. -/
@[expose] def keySwitchWithResidues (d q : ℕ) (u : List (List ℕ))
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (subResidues q (List.replicate d 0) (negacyclicInnerResidues d q u (ksk.map Prod.fst)),
   subResidues q (padResidues d q ct.2) (negacyclicInnerResidues d q u (ksk.map Prod.snd)))

/-- Native base-`2^b` RLWE key-switching of `ct` under key-switching key `ksk`, producing
length-`d` canonical residue lists. Caps the digit decomposition length at `min ksk.length ℓ`
because entries beyond `ksk.length` are dropped by the inner product zip. -/
@[expose] def keySwitchResidues (d q b ℓ : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  keySwitchWithResidues d q (polyDecompResidues d q b (min ksk.length ℓ) ct.1) ksk ct

/-- Native modular tensor product `(b₁ * b₂, -(a₁ * b₂ + a₂ * b₁), a₁ * a₂)` of two RLWE
ciphertexts modulo `q`. -/
@[expose] def ctTensorResidues (d q : ℕ) (ct₁ ct₂ : List ℕ × List ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let c0 := negacyclicMulResidues d q ct₁.2 ct₂.2
  let c1Pos := addResidues q
    (negacyclicMulResidues d q ct₁.1 ct₂.2)
    (negacyclicMulResidues d q ct₂.1 ct₁.2)
  let c1 := subResidues q (List.replicate d 0) c1Pos
  let c2 := negacyclicMulResidues d q ct₁.1 ct₂.1
  (c0, c1, c2)

/-- Native relinearization of a degree-2 ciphertext `(c0, c1, c2)` via `keySwitchResidues`. -/
@[expose] def relinResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (qct : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ :=
  let (c0, c1, c2) := qct
  let negC1 := subResidues q (List.replicate d 0) (padResidues d q c1)
  let ks := keySwitchResidues d q b ℓ rlk (c2, List.replicate d 0)
  ctSubResidues q (negC1, padResidues d q c0) ks

/-- Native modular homomorphic multiplication: `ctTensorResidues` followed by `relinResidues`. -/
@[expose] def mulRelinResidues (d q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  relinResidues d q b ℓ rlk (ctTensorResidues d q ct₁ ct₂)

/-- Native Galois automorphism `τ_k` followed by base-`2^b` key-switching. Reduces `k` modulo
`2 * d` (using `0` when `d = 0`), since `τ_k` depends on `k` only modulo `2 * d`. -/
@[expose] def automorphKeySwitchResidues (d q b ℓ k : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let k' := if d = 0 then 0 else k % (2 * d)
  keySwitchResidues d q b ℓ ksk
    (galoisAutomorphResidues d q k' ct.1, galoisAutomorphResidues d q k' ct.2)

/-- Native base-`2^b` RGSW external product `C ⊡ ct` modulo `q`. Caps the mask and body digit
decomposition lengths at `min C.1.length ℓ` and `min C.2.length ℓ` because trailing digits are
dropped by the inner product zip. -/
@[expose] def rgswExternalProductResidues (d q b ℓ : ℕ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let u₀ := polyDecompResidues d q b (min C.1.length ℓ) ct.1
  let u₁ := polyDecompResidues d q b (min C.2.length ℓ) ct.2
  let mask := addResidues q
    (negacyclicInnerResidues d q u₀ (C.1.map Prod.fst))
    (negacyclicInnerResidues d q u₁ (C.2.map Prod.fst))
  let body := addResidues q
    (negacyclicInnerResidues d q u₀ (C.1.map Prod.snd))
    (negacyclicInnerResidues d q u₁ (C.2.map Prod.snd))
  (mask, body)

/-- Native homomorphic CMux gate `ct₀ + C ⊡ (ct₁ - ct₀)` modulo `q`. -/
@[expose] def rgswCMuxResidues (d q b ℓ : ℕ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct₀ ct₁ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctAddResidues q ct₀ (rgswExternalProductResidues d q b ℓ C (ctSubResidues q ct₁ ct₀))

/-! ### Exact Semantic Equivalences -/

/-- `polyResidues` maps the zero polynomial over `ZMod q` to `List.replicate d 0`. -/
theorem polyResidues_zero {d q : ℕ} :
    polyResidues (0 : Fin d → ZMod q) = List.replicate d 0 :=
  List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]

/-- `ctResidues` maps the zero ciphertext over `ZMod q` to
`(List.replicate d 0, List.replicate d 0)`. -/
theorem ctResidues_zero {d q : ℕ} :
    ctResidues (0 : Ciphertext d q) = (List.replicate d 0, List.replicate d 0) :=
  Prod.ext polyResidues_zero polyResidues_zero

/-- At `q = 0`, `keySwitchWithResidues` equals `(List.replicate d 0, List.replicate d 0)` whenever
the padded body is `List.replicate d 0` (since `subResidues 0` truncates `(0 - v) % 0` to `0`). -/
theorem keySwitchWithResidues_zero_q0 (d : ℕ) (u : List (List ℕ))
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ)
    (hbody : padResidues d 0 ct.2 = List.replicate d 0) :
    keySwitchWithResidues d 0 u ksk ct = (List.replicate d 0, List.replicate d 0) := by
  have hsub (l : List ℕ) (hl : l.length = d) :
      subResidues 0 (List.replicate d 0) l = List.replicate d 0 :=
    List.ext_getElem (by simp [subResidues, hl]) fun _ _ _ => by simp [subResidues]
  dsimp only [keySwitchWithResidues]
  rw [hbody, hsub _ (by simp [negacyclicInnerResidues]),
    hsub _ (by simp [negacyclicInnerResidues])]

/-- `ctResidues` maps the unit ciphertext `⟨0, 1⟩` over `ZMod q` to
`(List.replicate d 0, (1 % q) :: List.replicate (d - 1) 0)` for any nonzero degree `d`. -/
theorem ctResidues_one {d q : ℕ} (hd : d ≠ 0) :
    ctResidues (⟨0, 1⟩ : Ciphertext d q) =
      (List.replicate d 0, (1 % q) :: List.replicate (d - 1) 0) := by
  refine Prod.ext polyResidues_zero ?_
  cases d with
  | zero => exact absurd rfl hd
  | succ d =>
    refine List.ext_getElem (by simp [ctResidues, polyResidues]) fun i _ _ => ?_
    cases i <;> simp [ctResidues, polyResidues, Negacyclic.coeffs_one, ZMod.val_one_eq_one_mod]

/-- Subtracting `polyResidues f` from `List.replicate d 0` modulo `q` equals `polyResidues (-f)`. -/
theorem negResidues_polyResidues {d q : ℕ} [NeZero q] (f : Fin d → ZMod q) :
    subResidues q (List.replicate d 0) (polyResidues f) = polyResidues (-f) := by
  rw [← polyResidues_zero (q := q), subResidues_polyResidues, zero_sub]

/-- `padResidues` is the identity on canonical `polyResidues f` for every modulus `q : ℕ`. -/
theorem padResidues_polyResidues {d q : ℕ} (f : Fin d → ZMod q) :
    padResidues d q (polyResidues f) = polyResidues f := by
  apply List.ext_getElem (by simp [padResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [padResidues] using hi
  simp only [padResidues, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some]
  cases q with
  | zero => exact Nat.mod_zero _
  | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)

/-- Mapping `Prod.fst` over `kskResidues ksk` yields the mask coefficient residue vectors. -/
theorem kskResidues_map_fst {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) :
    (kskResidues ksk).map Prod.fst = polyVecResidues (fun j => (ksk.entries j).mask.coeffs) := by
  simp [kskResidues, ctResidues, polyVecResidues, List.map_ofFn, Function.comp_def]

/-- Mapping `Prod.snd` over `kskResidues ksk` yields the body coefficient residue vectors. -/
theorem kskResidues_map_snd {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) :
    (kskResidues ksk).map Prod.snd = polyVecResidues (fun j => (ksk.entries j).body.coeffs) := by
  simp [kskResidues, ctResidues, polyVecResidues, List.map_ofFn, Function.comp_def]

/-- `negacyclicInnerResidues` agrees with `∑ j, castPoly (u j) * v j` on canonical residue
lists. -/
theorem negacyclicInnerResidues_castPoly {d q ℓ : ℕ} [NeZero q]
    (u : Fin ℓ → Negacyclic ℤ d) (v : Fin ℓ → Negacyclic (ZMod q) d) :
    negacyclicInnerResidues d q
        (polyVecResidues fun j => (castPoly (q := q) (u j)).coeffs)
        (polyVecResidues fun j => (v j).coeffs) =
      polyResidues (∑ j : Fin ℓ, castPoly (u j) * v j).coeffs := by
  rw [negacyclicInnerResidues_polyVecResidues]
  congr 1
  simp only [innerPoly, Negacyclic.coeffs_sum, Negacyclic.coeffs_mul]

/-- `polyDecompResidues` agrees with `castPoly (polyDecomp b ℓ a j)` on canonical residue lists
for every modulus `q : ℕ`. -/
theorem polyDecompResidues_eq {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    polyDecompResidues d q b ℓ (polyResidues a.coeffs) =
      polyVecResidues fun j => (castPoly (q := q) (polyDecomp b ℓ a j)).coeffs := by
  apply List.ext_getElem (by simp [polyDecompResidues, polyVecResidues]) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa [polyDecompResidues] using hj
  apply List.ext_getElem
    (by simp [polyDecompResidues, polyVecResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [polyDecompResidues] using hi
  simp only [polyDecompResidues, polyVecResidues, polyResidues, List.getElem_map,
    List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    hid, ↓reduceDIte, Option.getD_some, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
    coeffs_polyDecomp, Int.cast_natCast, Radix.digit_mod_min_size]
  have hmod : (a.coeffs ⟨i, hid⟩).val % q = (a.coeffs ⟨i, hid⟩).val := by
    cases q with
    | zero => exact Nat.mod_zero _
    | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  rw [hmod]
  cases q with
  | zero =>
    rw [Nat.mod_zero]
    exact (Int.natAbs_natCast _).symm
  | succ q => simp [ZMod.val_natCast]

/-- `polyDecompResidues` returns `List.replicate ℓ (List.replicate d 0)` whenever `b = 0`, `ℓ = 0`,
or every entry of `p` is `0`. -/
theorem polyDecompResidues_eq_replicate_zero (d q b ℓ : ℕ) (p : List ℕ)
    (h : b = 0 ∨ ℓ = 0 ∨ ∀ x ∈ p, x = 0) :
    polyDecompResidues d q b ℓ p = List.replicate ℓ (List.replicate d 0) :=
  List.ext_getElem (by simp [polyDecompResidues]) fun _ hj _ => by
    simp only [polyDecompResidues, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rcases h with rfl | rfl | hp
    · simp [Nat.mod_one, List.map_const']
    · simp [polyDecompResidues] at hj
    · exact List.ext_getElem (by simp) fun i _ _ => by
        simp [-List.getD_eq_getElem?_getD, (List.getD_mem_or p i 0).elim (hp _) id]

/-- `ctAddResidues` agrees with `Ciphertext` addition on canonical residue lists. -/
theorem ctAddResidues_eq {d q : ℕ} [NeZero q] (ct₁ ct₂ : Ciphertext d q) :
    ctAddResidues q (ctResidues ct₁) (ctResidues ct₂) = ctResidues (ct₁ + ct₂) := by
  simp only [ctAddResidues, ctResidues, addResidues_polyResidues, Ciphertext.mask_add,
    Ciphertext.body_add, Negacyclic.coeffs_add]

/-- `ctSubResidues` agrees with `Ciphertext` subtraction on canonical residue lists. -/
theorem ctSubResidues_eq {d q : ℕ} [NeZero q] (ct₁ ct₂ : Ciphertext d q) :
    ctSubResidues q (ctResidues ct₁) (ctResidues ct₂) = ctResidues (ct₁ - ct₂) := by
  simp only [ctSubResidues, ctResidues, subResidues_polyResidues, Ciphertext.mask_sub,
    Ciphertext.body_sub, Negacyclic.coeffs_sub]

/-- `ctNegResidues` agrees with `Ciphertext` negation on canonical residue lists. -/
theorem ctNegResidues_eq {d q : ℕ} [NeZero q] (ct : Ciphertext d q) :
    ctNegResidues d q (ctResidues ct) = ctResidues (-ct) := by
  simp only [ctNegResidues, ctResidues, padResidues_polyResidues, negResidues_polyResidues,
    Ciphertext.mask_neg, Ciphertext.body_neg, Negacyclic.coeffs_neg]

/-- `ctScalarMulResidues` computes `ctResidues ((c : ZMod q) • ct)` for all `d : ℕ` and `c : ℤ`
(including `d = 0`, `q = 1`, and negative `c`). -/
theorem ctScalarMulResidues_eq {d q : ℕ} [NeZero q] (c : ℤ) (ct : Ciphertext d q) :
    ctScalarMulResidues q c (ctResidues ct) = ctResidues ((c : ZMod q) • ct) := by
  have hmap (p : Negacyclic (ZMod q) d) :
      (polyResidues p.coeffs).map (fun (r : ℕ) => (c * (r : ℤ) % (q : ℤ)).toNat) =
        polyResidues (((c : ZMod q) • p).coeffs) := by
    rw [polyResidues, polyResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simp only [Function.comp_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    push_cast
    simp
  exact Prod.ext (hmap ct.mask) (hmap ct.body)

/-- `ctMulConstResidues` agrees with `Ciphertext.mulConst` on canonical residue lists. -/
theorem ctMulConstResidues_eq {d q : ℕ} [NeZero q] (c : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) :
    ctMulConstResidues d q (polyResidues c.coeffs) (ctResidues ct) =
      ctResidues (ct.mulConst c) := by
  simp only [ctMulConstResidues, ctResidues, Ciphertext.mulConst, polyResidues,
    negacyclicMulResidues_ofFn (NeZero.pos q), Negacyclic.coeffs_mul]

private theorem negOne_pow_mod_two_mul {q : ℕ} [NeZero q] (k : ℕ) (z : ZMod q) :
    ((-1 : ZMod q) ^ k * z).val = if k % 2 = 0 then z.val else (q - z.val) % q := by
  rw [← Nat.div_add_mod k 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, ← ZMod.neg_val']

/-- `monomialMulResidues` agrees with `negacyclicMonomial e * p` on canonical residue lists. -/
theorem monomialMulResidues_eq {d q : ℕ} [NeZero q] (e : ℕ) (p : Negacyclic (ZMod q) d) :
    monomialMulResidues d q e (polyResidues p.coeffs) =
      polyResidues (negacyclicMonomial e * p).coeffs := by
  cases d with
  | zero => simp [monomialMulResidues, polyResidues]
  | succ d =>
    have hd : 0 < d + 1 := Nat.succ_pos d
    have hmod : e % (2 * (d + 1)) % (d + 1) = e % (d + 1) :=
      Nat.mod_mod_of_dvd e (dvd_mul_left (d + 1) 2)
    have hqpar : e % (2 * (d + 1)) / (d + 1) % 2 = e / (d + 1) % 2 := by
      have hdiv : e = (e / (2 * (d + 1))) * (2 * (d + 1)) + e % (2 * (d + 1)) :=
        (Nat.div_add_mod' e (2 * (d + 1))).symm
      have he : e / (d + 1) = e / (2 * (d + 1)) * 2 + e % (2 * (d + 1)) / (d + 1) := by
        conv_lhs => rw [hdiv]
        rw [show e / (2 * (d + 1)) * (2 * (d + 1)) = (d + 1) * (e / (2 * (d + 1)) * 2) by ring,
          Nat.mul_add_div hd]
      rw [he]
      omega
    apply List.ext_getElem (by simp [monomialMulResidues, polyResidues]) fun i hi _ => ?_
    have hid : i < d + 1 := by simpa [monomialMulResidues] using hi
    have hidx : (if e % (d + 1) ≤ i then i - e % (d + 1) else d + 1 + i - e % (d + 1)) < d + 1 := by
      have := Nat.mod_lt e hd
      split_ifs <;> omega
    simp only [monomialMulResidues, Nat.succ_ne_zero, ↓reduceIte, hmod, polyResidues,
      List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Negacyclic.coeffs_negacyclicMonomial_mul,
      negOne_pow_mod_two_mul]
    have hpar : (e % (2 * (d + 1)) / (d + 1) + if e % (d + 1) ≤ i then 0 else 1) % 2 =
        (e / (d + 1) + if e % (d + 1) ≤ i then 0 else 1) % 2 := by
      omega
    rw [hpar]

/-- `ctMonomialMulResidues` agrees with `Ciphertext.mulConst (negacyclicMonomial e)` on canonical
residue lists. -/
theorem ctMonomialMulResidues_eq {d q : ℕ} [NeZero q] (e : ℕ) (ct : Ciphertext d q) :
    ctMonomialMulResidues d q e (ctResidues ct) =
      ctResidues (ct.mulConst (negacyclicMonomial e)) := by
  simp only [ctMonomialMulResidues, ctResidues, monomialMulResidues_eq, Ciphertext.mulConst,
    mul_comm]

/-- `keySwitchWithResidues` agrees with `keySwitchWith` on canonical residue lists. -/
theorem keySwitchWithResidues_eq {d q ℓ : ℕ} [NeZero q] (u : Fin ℓ → Negacyclic ℤ d)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    keySwitchWithResidues d q
        (polyVecResidues fun j => (castPoly (q := q) (u j)).coeffs)
        (kskResidues ksk) (ctResidues ct) =
      ctResidues (keySwitchWith ksk u ct) := by
  simp only [keySwitchWithResidues, ctResidues, kskResidues_map_fst, kskResidues_map_snd,
    padResidues_polyResidues, negacyclicInnerResidues_castPoly, negResidues_polyResidues,
    subResidues_polyResidues, keySwitchWith, Negacyclic.coeffs_neg, Negacyclic.coeffs_sub]

/-- `keySwitchResidues` agrees with `keySwitch` on canonical residue lists. -/
theorem keySwitchResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) :
    keySwitchResidues d q b ℓ (kskResidues ksk) (ctResidues ct) =
      ctResidues (keySwitch b ℓ ksk ct) := by
  have hlen : (kskResidues ksk).length = ℓ := by simp [kskResidues]
  rw [keySwitchResidues, hlen, Nat.min_self, ctResidues, polyDecompResidues_eq, keySwitch]
  exact keySwitchWithResidues_eq (polyDecomp b ℓ ct.mask) ksk ct

/-- `ctTensorResidues` agrees with `tensorMul` on canonical residue lists. -/
theorem ctTensorResidues_eq {d q : ℕ} [NeZero q] (ct₁ ct₂ : Ciphertext d q) :
    ctTensorResidues d q (ctResidues ct₁) (ctResidues ct₂) =
      quadCtResidues (tensorMul ct₁ ct₂) := by
  have hm (p₁ p₂ : Negacyclic (ZMod q) d) :
      negacyclicMulResidues d q (polyResidues p₁.coeffs) (polyResidues p₂.coeffs) =
        polyResidues (p₁ * p₂).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) p₁.coeffs p₂.coeffs
  simp only [ctTensorResidues, ctResidues, quadCtResidues, tensorMul, hm,
    addResidues_polyResidues, negResidues_polyResidues, Negacyclic.coeffs_add,
    Negacyclic.coeffs_neg]

/-- `relinResidues` agrees with `relin` on canonical residue lists. -/
theorem relinResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext (ZMod q) d) :
    relinResidues d q b ℓ (kskResidues rlk) (quadCtResidues qct) =
      ctResidues (relin b ℓ rlk qct) := by
  have hneg : subResidues q (List.replicate d 0) (padResidues d q (polyResidues qct.c1.coeffs)) =
      polyResidues (-qct.c1).coeffs := by
    rw [padResidues_polyResidues, negResidues_polyResidues, Negacyclic.coeffs_neg]
  have hks := keySwitchResidues_eq b rlk ⟨qct.c2, 0⟩
  simp only [ctResidues, Negacyclic.coeffs_zero, polyResidues_zero] at hks
  rw [relinResidues, quadCtResidues, hneg, padResidues_polyResidues, hks, relin]
  exact ctSubResidues_eq ⟨-qct.c1, qct.c0⟩ (keySwitch b ℓ rlk ⟨qct.c2, 0⟩)

/-- `mulRelinResidues` agrees with `mulRelin` on canonical residue lists. -/
theorem mulRelinResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) :
    mulRelinResidues d q b ℓ (kskResidues rlk) (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (mulRelin b ℓ rlk ct₁ ct₂) := by
  rw [mulRelinResidues, ctTensorResidues_eq, relinResidues_eq, mulRelin]

/-- `galoisAutomorphResidues` with exponent reduced modulo `2 * d` agrees with `galoisAutomorph`
on canonical residue lists for every `d : ℕ` (including `d ≤ 1, q = 0`), guarding `q ≠ 0` on
`1 < d`. -/
theorem galoisAutomorphResidues_mod_polyResidues {d q : ℕ} (hq : 1 < d → q ≠ 0) (g : ℕ)
    (hg : Odd g) (p : Negacyclic (ZMod q) d) :
    galoisAutomorphResidues d q (g % (2 * d)) (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph g hg p).coeffs := by
  match d with
  | 0 => simp [galoisAutomorphResidues, polyResidues]
  | 1 =>
    simp only [galoisAutomorphResidues, polyResidues, coeffs_galoisAutomorph_eq_sum,
      List.range_one, List.map_singleton, Nat.zero_mul, Nat.zero_mod, Nat.zero_div,
      List.sum_singleton, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.val_zero, Nat.mod_one, ↓reduceIte, pow_zero, one_mul,
      List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.cons.injEq, and_true]
    cases q with
    | zero => rw [Nat.mod_zero, Nat.mod_zero]
    | succ q => rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)]
  | d + 2 =>
    have : NeZero q := ⟨hq (by omega)⟩
    have hg' : Odd (g % (2 * (d + 2))) := by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (d + 2))]
      exact Nat.odd_iff.mp hg
    rw [galoisAutomorphResidues_polyResidues (g % (2 * (d + 2))) hg',
      galoisAutomorph_congr hg' hg (Nat.mod_mod g (2 * (d + 2)))]

/-- `automorphKeySwitchResidues` agrees with `automorphKeySwitch` on canonical residue lists. -/
theorem automorphKeySwitchResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ) (k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    automorphKeySwitchResidues d q b ℓ k (kskResidues ksk) (ctResidues ct) =
      ctResidues (automorphKeySwitch b ℓ k hk ksk ct) := by
  cases d with
  | zero =>
    simp [automorphKeySwitchResidues, keySwitchResidues, keySwitchWithResidues, ctResidues,
      polyResidues, padResidues, negacyclicInnerResidues, subResidues]
  | succ d =>
    simp only [automorphKeySwitchResidues, Nat.succ_ne_zero, ↓reduceIte, ctResidues,
      galoisAutomorphResidues_mod_polyResidues (fun _ => NeZero.ne q) k hk]
    exact keySwitchResidues_eq b ksk (ct.mapAut k hk)

/-- `automorphKeySwitchResidues` produces residue lists of length `≤ d` with entries `< q`
whenever `d ≠ 0 → q ≠ 0`. -/
theorem automorphKeySwitchResidues_bounds (d q b_ak ℓ_ak k : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (ksk : List (List ℕ × List ℕ)) (c : List ℕ × List ℕ) :
    (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).1.length ≤ d ∧
      (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).2.length ≤ d ∧
      (∀ r ∈ (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).1, r < q) ∧
      (∀ r ∈ (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).2, r < q) := by
  by_cases hd : d = 0
  · subst hd
    simp [automorphKeySwitchResidues, keySwitchResidues, keySwitchWithResidues,
      subResidues, padResidues]
  have hp : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (hq hd))
  have h (l₁ : List ℕ) (u v : List (List ℕ)) :
      (subResidues q l₁ (negacyclicInnerResidues d q u v)).length ≤ d ∧
      ∀ r ∈ subResidues q l₁ (negacyclicInnerResidues d q u v), r < q :=
    ⟨by simp [subResidues, negacyclicInnerResidues], fun _ hr =>
      let ⟨_, _, e⟩ := List.mem_map.mp hr
      Int.ofNat_lt.mp (e ▸ (Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')).symm ▸
        Int.emod_lt_of_pos _ hp)⟩
  dsimp only [automorphKeySwitchResidues]
  exact ⟨(h _ _ _).1, (h _ _ _).1, (h _ _ _).2, (h _ _ _).2⟩

/-- `rgswExternalProductResidues` agrees with `rgswExternalProduct` on canonical residue lists. -/
theorem rgswExternalProductResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    rgswExternalProductResidues d q b ℓ (rgswResidues C) (ctResidues ct) =
      ctResidues (rgswExternalProduct b ℓ C ct) := by
  have h1 : (rgswResidues C).1 = kskResidues ⟨C.maskPart⟩ := rfl
  have h2 : (rgswResidues C).2 = kskResidues ⟨C.bodyPart⟩ := rfl
  have hlen1 : (kskResidues ⟨C.maskPart⟩).length = ℓ := by simp [kskResidues]
  have hlen2 : (kskResidues ⟨C.bodyPart⟩).length = ℓ := by simp [kskResidues]
  simp only [rgswExternalProductResidues, h1, h2, hlen1, hlen2, Nat.min_self, ctResidues,
    polyDecompResidues_eq, kskResidues_map_fst, kskResidues_map_snd,
    negacyclicInnerResidues_castPoly, addResidues_polyResidues, rgswExternalProduct_eq,
    Negacyclic.coeffs_add]

/-- `rgswCMuxResidues` agrees with `rgswCMux` on canonical residue lists. -/
theorem rgswCMuxResidues_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q) :
    rgswCMuxResidues d q b ℓ (rgswResidues C) (ctResidues ct₀) (ctResidues ct₁) =
      ctResidues (rgswCMux b ℓ C ct₀ ct₁) := by
  rw [rgswCMuxResidues, ctSubResidues_eq, rgswExternalProductResidues_eq, ctAddResidues_eq,
    rgswCMux_eq]

/-! ### Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `polyDecompResidues` is computable in polynomial time with unary `d`, `ℓ` and binary `q`,
`b`. -/
@[fun_prop]
theorem computableInPolyTime_polyDecompResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => polyDecompResidues (d x) (q x) (b x) (ℓ x) (p x))
      enc encPolyVecResidues := by
  unfold polyDecompResidues
  realize_ppt

/-- `ctAddResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ctAddResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => ctAddResidues (q x) (ct₁ x) (ct₂ x)) enc encCtResidues := by
  realize_ppt [ctAddResidues]

/-- `ctSubResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ctSubResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => ctSubResidues (q x) (ct₁ x) (ct₂ x)) enc encCtResidues := by
  realize_ppt [ctSubResidues]

/-- `ctNegResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ctNegResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctNegResidues (d x) (q x) (ct x)) enc encCtResidues := by
  realize_ppt [ctNegResidues]

/-- `ctMulConstResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ctMulConstResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {c : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctMulConstResidues (d x) (q x) (c x) (ct x))
      enc encCtResidues := by
  realize_ppt [ctMulConstResidues]

/-- `padResidues d q p` has length `≤ d` and all entries `< q` whenever `d ≠ 0 → q ≠ 0`. -/
theorem padResidues_bounds (d q : ℕ) (hq : d ≠ 0 → q ≠ 0) (p : List ℕ) :
    (padResidues d q p).length ≤ d ∧ ∀ r ∈ padResidues d q p, r < q := by
  by_cases hd : d = 0
  · subst hd
    simp [padResidues]
  have hpos : 0 < q := Nat.pos_of_ne_zero (hq hd)
  refine ⟨by simp [padResidues], fun r hr => ?_⟩
  simp only [padResidues, List.mem_map, List.mem_range] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact Nat.mod_lt _ hpos

/-- `subResidues q p₁ p₂` has length `≤ d` (when `p₁.length ≤ d`) and all entries `< q` whenever
`d ≠ 0 → q ≠ 0`. -/
private theorem subResidues_bounds (d q : ℕ) (hq : d ≠ 0 → q ≠ 0) (p₁ p₂ : List ℕ)
    (h₁ : p₁.length ≤ d) :
    (subResidues q p₁ p₂).length ≤ d ∧ ∀ r ∈ subResidues q p₁ p₂, r < q := by
  by_cases hd : d = 0
  · subst hd
    have hp1 : p₁ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁)
    subst hp1
    simp [subResidues]
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (hq hd))
  refine ⟨by
    simp only [subResidues, List.length_map, List.length_zip]
    omega, fun r hr => ?_⟩
  simp only [subResidues, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact (Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr (Int.emod_lt_of_pos _ hqZ)

/-- `ctAddResidues q c₁ c₂` has lengths `≤ d` and all entries `< q` whenever `d ≠ 0 → q ≠ 0` and
`c₁` has lengths `≤ d`. -/
theorem ctAddResidues_bounds (d q : ℕ) (hq : d ≠ 0 → q ≠ 0) (c₁ c₂ : List ℕ × List ℕ)
    (h₁ : c₁.1.length ≤ d ∧ c₁.2.length ≤ d) :
    (ctAddResidues q c₁ c₂).1.length ≤ d ∧
      (ctAddResidues q c₁ c₂).2.length ≤ d ∧
      (∀ r ∈ (ctAddResidues q c₁ c₂).1, r < q) ∧
      (∀ r ∈ (ctAddResidues q c₁ c₂).2, r < q) := by
  have hb1 := addResidues_bounds d q hq c₁.1 c₂.1 h₁.1
  have hb2 := addResidues_bounds d q hq c₁.2 c₂.2 h₁.2
  exact ⟨hb1.1, hb2.1, hb1.2, hb2.2⟩

/-- `relinResidues d q b ℓ rlk qct` produces residue lists of length `≤ d` with entries `< q`
whenever `d ≠ 0 → q ≠ 0`. -/
theorem relinResidues_bounds (d q b ℓ : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (rlk : List (List ℕ × List ℕ)) (qct : List ℕ × List ℕ × List ℕ) :
    (relinResidues d q b ℓ rlk qct).1.length ≤ d ∧
      (relinResidues d q b ℓ rlk qct).2.length ≤ d ∧
      (∀ r ∈ (relinResidues d q b ℓ rlk qct).1, r < q) ∧
      (∀ r ∈ (relinResidues d q b ℓ rlk qct).2, r < q) := by
  dsimp only [relinResidues, keySwitchResidues, keySwitchWithResidues, ctSubResidues]
  obtain ⟨c0, c1, c2⟩ := qct
  have hneg := subResidues_bounds d q hq (List.replicate d 0) (padResidues d q c1) (by simp)
  have hm := subResidues_bounds d q hq
    (subResidues q (List.replicate d 0) (padResidues d q c1))
    (subResidues q (List.replicate d 0)
      (negacyclicInnerResidues d q
        (polyDecompResidues d q b (min rlk.length ℓ) c2) (rlk.map Prod.fst))) hneg.1
  have hb := subResidues_bounds d q hq
    (padResidues d q c0)
    (subResidues q (padResidues d q (List.replicate d 0))
      (negacyclicInnerResidues d q
        (polyDecompResidues d q b (min rlk.length ℓ) c2) (rlk.map Prod.snd)))
    (padResidues_bounds d q hq c0).1
  exact ⟨hm.1, hb.1, hm.2, hb.2⟩

/-- Every output of `monomialMulResidues` has length at most `d` and every residue strictly below
`q` whenever `d ≠ 0 → q ≠ 0`. -/
theorem monomialMulResidues_bounds (d q e : ℕ) (hq : d ≠ 0 → q ≠ 0) (p : List ℕ) :
    (monomialMulResidues d q e p).length ≤ d ∧
      ∀ r ∈ monomialMulResidues d q e p, r < q := by
  by_cases hd : d = 0
  · subst hd
    simp [monomialMulResidues]
  have hpos : 0 < q := Nat.pos_of_ne_zero (hq hd)
  refine ⟨by simp [monomialMulResidues], ?_⟩
  intro r hr
  simp only [monomialMulResidues, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  split_ifs <;> exact Nat.mod_lt _ hpos

/-- Encoded-length bound for an RLWE ciphertext accumulator with both coordinate lists of length at
most `d` and every residue strictly below `q` (which forces `acc = ([], [])` when `q = 0`). -/
theorem encCtResidues_length_le_of_bounds (d q : ℕ) (acc : List ℕ × List ℕ)
    (hinv : acc.1.length ≤ d ∧ acc.2.length ≤ d ∧
      (∀ r ∈ acc.1, r < q) ∧ (∀ r ∈ acc.2, r < q)) :
    (encCtResidues acc).length ≤ 3 * (d * (2 * (encNat q).length + 1)) + 1 := by
  have h1 := length_encList_le_mul encNat hinv.1 fun _ hr =>
    length_encNat_mono (hinv.2.2.1 _ hr).le
  have h2 := length_encList_le_mul encNat hinv.2.1 fun _ hr =>
    length_encNat_mono (hinv.2.2.2 _ hr).le
  have hprod : (encCtResidues acc).length ≤
      2 * (encList encNat acc.1).length + 1 + (encList encNat acc.2).length := by
    simp [encCtResidues, encProd_apply, List.length_append, length_delimit]
  linarith

/-- `monomialMulResidues` is computable in polynomial time with unary `d` and binary `q`, `e`. -/
@[fun_prop]
theorem computableInPolyTime_monomialMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q e : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => monomialMulResidues (d x) (q x) (e x) (p x))
      enc (encList encNat) := by
  have he' : ComputableInPolyTime
      (fun x => if d x = 0 then 0 else e x % (2 * d x)) enc encUnary := by
    have hEq : (fun x => if d x = 0 then 0 else e x % (2 * d x)) =
        fun x => min (2 * d x) (e x % (2 * d x)) := funext fun x => by
      by_cases h : d x = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Nat.min_eq_right
          (Nat.mod_lt _ (Nat.mul_pos two_pos (Nat.pos_of_ne_zero h))).le).symm
    rw [hEq]
    realize_ppt
  unfold monomialMulResidues
  dsimp only
  realize_ppt

/-- `ctScalarMulResidues` is computable in uniform polynomial time with binary `q`, signed binary
scalar `c`, and ciphertext residues (no degree parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_ctScalarMulResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {c : α → ℤ} {ct : α → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctScalarMulResidues (q x) (c x) (ct x))
      enc encCtResidues := by
  realize_ppt [ctScalarMulResidues]

/-- `ctMonomialMulResidues` is computable in polynomial time with unary `d` and binary `q`, `e`. -/
@[fun_prop]
theorem computableInPolyTime_ctMonomialMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q e : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctMonomialMulResidues (d x) (q x) (e x) (ct x))
      enc encCtResidues := by
  realize_ppt [ctMonomialMulResidues]

/-- `keySwitchWithResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_keySwitchWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {u : α → List (List ℕ)} {ksk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hu : ComputableInPolyTime u enc encPolyVecResidues)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => keySwitchWithResidues (d x) (q x) (u x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [keySwitchWithResidues]

/-- `keySwitchResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_keySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => keySwitchResidues (d x) (q x) (b x) (ℓ x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [keySwitchResidues]

/-- `ctTensorResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ctTensorResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => ctTensorResidues (d x) (q x) (ct₁ x) (ct₂ x))
      enc encQuadCtResidues := by
  realize_ppt [ctTensorResidues]

/-- `relinResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_relinResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {qct : α → List ℕ × List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hqct : ComputableInPolyTime qct enc encQuadCtResidues) :
    ComputableInPolyTime (fun x => relinResidues (d x) (q x) (b x) (ℓ x) (rlk x) (qct x))
      enc encCtResidues := by
  realize_ppt [relinResidues]

/-- `mulRelinResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_mulRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => mulRelinResidues (d x) (q x) (b x) (ℓ x) (rlk x) (ct₁ x) (ct₂ x))
      enc encCtResidues := by
  realize_ppt [mulRelinResidues]

/-- `automorphKeySwitchResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `k`. -/
@[fun_prop]
theorem computableInPolyTime_automorphKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ k : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => automorphKeySwitchResidues (d x) (q x) (b x) (ℓ x) (k x) (ksk x) (ct x))
      enc encCtResidues := by
  have hk' : ComputableInPolyTime
      (fun x => if d x = 0 then 0 else k x % (2 * d x)) enc encUnary := by
    have hmin : (fun x => if d x = 0 then 0 else k x % (2 * d x)) =
        fun x => min (2 * d x) (k x % (2 * d x)) := by
      funext x
      by_cases hdx : d x = 0
      · simp [hdx]
      · rw [ite_eq_right hdx]
        exact (Nat.min_eq_right
          (Nat.mod_lt (k x) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hdx))).le).symm
    rw [hmin]
    realize_ppt
  unfold automorphKeySwitchResidues
  dsimp only
  realize_ppt

/-- `rgswExternalProductResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, `ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_rgswExternalProductResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rgswExternalProductResidues (d x) (q x) (b x) (ℓ x) (C x) (ct x))
      enc encCtResidues := by
  realize_ppt [rgswExternalProductResidues]

/-- `rgswCMuxResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_rgswCMuxResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct₀ ct₁ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (h₀ : ComputableInPolyTime ct₀ enc encCtResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rgswCMuxResidues (d x) (q x) (b x) (ℓ x) (C x) (ct₀ x) (ct₁ x))
      enc encCtResidues := by
  realize_ppt [rgswCMuxResidues]

/-- `fun x => min (r x) ((d x).size - 1)` is computable in polynomial time with unary `d` and
binary `r`, keeping the result in unary (`encUnary`). -/
theorem computableInPolyTime_minSizeSubOne {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => min (r x) ((d x).size - 1)) enc encUnary := by
  have hs : ComputableInPolyTime (fun x => (d x).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hd)
  have hsub : ComputableInPolyTime (fun x => (d x).size - 1) enc encUnary := by realize_ppt
  simpa only [Nat.min_comm] using ComputableInPolyTime.binary_min_unary' hsub hr

/-- `fun x => 2 ^ min (r x) ((d x).size - 1)` is computable in polynomial time with unary `d` and
binary `r`, keeping the exponent bounded by `d.size - 1`. -/
theorem computableInPolyTime_powMinSize {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => 2 ^ min (r x) ((d x).size - 1)) enc encNat :=
  ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_minSizeSubOne hd hr)

/-! ### Concrete Nonzero and Boundary Witnesses -/

private def witPoly (a b : ℕ) : Negacyclic (ZMod 13) 2 :=
  Negacyclic.ofCoeffs ![a, b]

private def witCt₁ : Ciphertext 2 13 := ⟨witPoly 11 7, witPoly 3 5⟩
private def witCt₂ : Ciphertext 2 13 := ⟨witPoly 2 9, witPoly 4 1⟩

private def witKSK : KeySwitchKey 2 13 2 :=
  ⟨![⟨witPoly 1 4, witPoly 2 3⟩, ⟨witPoly 5 2, witPoly 6 8⟩]⟩

private def witRGSW : RGSWCiphertext 2 13 2 :=
  ⟨witKSK.entries, ![⟨witPoly 3 1, witPoly 7 2⟩, ⟨witPoly 4 6, witPoly 9 5⟩]⟩

private example :
    polyDecompResidues 2 13 2 2 [11, 7] = [[3, 3], [2, 1]] := by
  decide

private example :
    polyVecResidues (fun j => (castPoly (q := 13) (polyDecomp 2 2 (witPoly 11 7) j)).coeffs) =
      [[3, 3], [2, 1]] := by
  rw [← polyDecompResidues_eq]
  have h : polyResidues (witPoly 11 7).coeffs = [11, 7] := by decide
  rw [h]
  decide

private example :
    keySwitchResidues 2 13 2 2 (kskResidues witKSK) (ctResidues witCt₁) =
      ([1, 2], [2, 7]) := by
  decide

private example :
    mulRelinResidues 2 13 2 2 (kskResidues witKSK) (ctResidues witCt₁) (ctResidues witCt₂) =
      ([3, 12], [6, 10]) := by
  decide

private example :
    automorphKeySwitchResidues 2 13 2 2 3 (kskResidues witKSK) (ctResidues witCt₁) =
      ([10, 3], [12, 12]) := by
  have hgal (p : Negacyclic (ZMod 13) 2) :
      galoisAutomorphResidues 2 13 3 (polyResidues p.coeffs) =
        [(p.coeffs 0).val, (-(p.coeffs 1)).val] := by
    rw [galoisAutomorphResidues_polyResidues 3 (by decide)]
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have hid : i < 2 := by simpa [polyResidues] using hi
    interval_cases i
    · simp only [polyResidues, coeffs_galoisAutomorph_eq_sum, List.getElem_ofFn,
        List.getElem_cons_zero, Fin.sum_univ_two]
      norm_num
    · simp only [polyResidues, coeffs_galoisAutomorph_eq_sum, List.getElem_ofFn,
        List.getElem_cons_succ, List.getElem_cons_zero, Fin.sum_univ_two]
      norm_num
  rw [automorphKeySwitchResidues, ctResidues]
  dsimp only
  rw [show (if 2 = 0 then 0 else 3 % (2 * 2)) = 3 by decide, hgal, hgal]
  decide

private example :
    rgswExternalProductResidues 2 13 2 2 (rgswResidues witRGSW) (ctResidues witCt₁) =
      ([1, 8], [2, 7]) := by
  decide

private example :
    rgswCMuxResidues 2 13 2 2 (rgswResidues witRGSW) (ctResidues witCt₁) (ctResidues witCt₂) =
      ([11, 10], [11, 5]) := by
  decide

private example :
    polyDecompResidues 2 13 2 0 [11, 7] = [] ∧
      polyDecompResidues 0 13 2 2 [] = [[], []] ∧
      polyDecompResidues 2 13 0 2 [11, 7] = [[0, 0], [0, 0]] := by
  decide

private example :
    keySwitchResidues 2 13 2 0 (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 2 13 0))
        (ctResidues witCt₁) = ([0, 0], [3, 5]) := by
  decide

private example :
    rgswExternalProductResidues 2 13 2 0
        (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 2 13 0)) (ctResidues witCt₁) =
        ([0, 0], [0, 0]) ∧
      rgswCMuxResidues 2 13 2 0
        (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 2 13 0))
        (ctResidues witCt₁) (ctResidues witCt₂) = ([11, 7], [3, 5]) := by
  decide

private def witZeroDimCt : Ciphertext 0 13 :=
  ⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩

private def witZeroDimKSK : KeySwitchKey 0 13 2 := ⟨fun _ => witZeroDimCt⟩

private example :
    mulRelinResidues 0 13 2 2 (kskResidues witZeroDimKSK)
        (ctResidues witZeroDimCt) (ctResidues witZeroDimCt) = ([], []) ∧
      automorphKeySwitchResidues 0 13 2 2 3 (kskResidues witZeroDimKSK)
        (ctResidues witZeroDimCt) = ([], []) := by
  rw [mulRelinResidues_eq, automorphKeySwitchResidues_eq (hk := by decide)]
  simp [ctResidues, polyResidues]

private example :
    keySwitchResidues 2 13 0 2 (kskResidues witKSK) (ctResidues witCt₁) = ([0, 0], [3, 5]) := by
  decide

private example :
    monomialMulResidues 2 13 3 [11, 7] = [7, 2] ∧
      ctMonomialMulResidues 2 13 5 (ctResidues witCt₁) = ([6, 11], [8, 3]) ∧
      monomialMulResidues 0 13 3 [] = [] := by
  decide

end Cslib.Crypto.RLWE
