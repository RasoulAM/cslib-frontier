/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Single-Modulus BGV

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for single-modulus
Brakerski–Gentry–Vaikuntanathan (BGV) encryption, decryption, pure-integer congruent rounding,
congruence-preserving modulus switching, and relinearized multiply-and-switch over
`Negacyclic (ZMod q) d`, reusing `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`
and `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean`:

1. **Encryption and decryption** (`bgvEncryptResidues`, `bgvDecryptResidues`): residue-list
   realizations of `BGV.encrypt` and `BGV.decrypt` (using `Int.natAbs` at `t = 0` to match
   `ZMod.val` on `ZMod 0`). Integer scalar multiplication `RLWE.ctScalarMulResidues` lives in
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`.
2. **Congruent rounding, modulus switching, and multiply-and-switch** (`roundCongruentResidues`,
   `bgvModSwitchResidues`, `bgvMulModSwitchResidues`): coefficientwise `BGV.roundCongruent` on
   signed integer lists (valid for all `d, t, q, q' : ℕ`), ciphertext modulus switching directly
   reusing `RLWE.bgvModSwitchPolyResidues` (no degree parameter `d`), and composition of
   `RLWE.mulRelinResidues` with `bgvModSwitchResidues`.
3. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli `t, q, q'`, gadget parameters `b, ℓ`, and residues in binary
   `encNat` / `encIntBin` (only polynomial degree `d` uses unary `encUnary`), plus closed nonzero
   and boundary `private example` witnesses.

## Scope

This module supplies native word-level arithmetic and uniform efficiency certificates for the
deterministic single-modulus BGV operations in
`CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BGV.lean`. It reuses `RLWE.bgvModSwitchPolyResidues` and
`RLWE.computableInPolyTime_roundCongruent` from
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean` and `RLWE.mulRelinResidues`
from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. It makes no security claim,
sampling claim, hardness assumption, or NTT optimization claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvEncryptResidues`, `Cslib.Crypto.RLWE.BGV.bgvDecryptResidues`:
  native BGV encryption and decryption on residue lists.
* `Cslib.Crypto.RLWE.BGV.roundCongruentResidues`, `Cslib.Crypto.RLWE.BGV.bgvModSwitchResidues`,
  `Cslib.Crypto.RLWE.BGV.bgvMulModSwitchResidues`: native congruent rounding, ciphertext modulus
  switching, and relinearized multiply-and-switch.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvEncryptResidues_eq`, `Cslib.Crypto.RLWE.BGV.bgvDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvDecryptResidues_t_one`,
  `Cslib.Crypto.RLWE.BGV.bgvDecryptResidues_zero_ct`,
  `Cslib.Crypto.RLWE.BGV.roundCongruentResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvModSwitchResidues_eq`,
  `Cslib.Crypto.RLWE.BGV.bgvMulModSwitchResidues_eq`: exact algebraic agreement with `BGV.encrypt`,
  `BGV.decrypt`, `BGV.roundCongruentPoly`, `BGV.modSwitch`, and
  `BGV.modSwitch t q q' (mulRelin b ℓ rlk ct₁ ct₂)`.
* `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvEncryptResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvDecryptResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_roundCongruentResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvModSwitchResidues`,
  `Cslib.Crypto.RLWE.BGV.computableInPolyTime_bgvMulModSwitchResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science, vol. 7237, pp. 465–482, Springer, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, Lecture Notes in
  Computer Science, vol. 6110, pp. 1–23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Encryption and Decryption -/

/-- Native residue-list BGV encryption realizing `BGV.encrypt` on secret `s`, mask `a`, signed
integer error `e`, and plaintext residues `m` modulo `t`. -/
@[expose] def bgvEncryptResidues (d t q : ℕ) (s a : List ℕ) (e : List ℤ) (m : List ℕ) :
    List ℕ × List ℕ :=
  let asProd := negacyclicMulResidues d q (padResidues d q a) (padResidues d q s)
  let body := (List.range d).map fun i =>
    (((asProd.getD i 0 : ℤ) + (t : ℤ) * e.getD i 0 + valMinAbsResidue t (m.getD i 0)) %
      (q : ℤ)).toNat
  (padResidues d q a, body)

/-- Native residue-list BGV decryption realizing `BGV.decrypt`: computes `b - a * s mod q`,
center-lifts modulo `q` via `valMinAbsResidue`, and reduces modulo `t` (using `Int.natAbs` at
`t = 0` to match `ZMod.val` on `ZMod 0`). -/
@[expose] def bgvDecryptResidues (d t q : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ph := subResidues q (padResidues d q ct.2)
    (negacyclicMulResidues d q (padResidues d q ct.1) (padResidues d q s))
  ph.map fun (r : ℕ) =>
    let z := valMinAbsResidue q r
    if t = 0 then z.natAbs else (z % (t : ℤ)).toNat

/-- `bgvEncryptResidues` computes `ctResidues (BGV.encrypt t s a e m)` for all `d : ℕ` (including
`d = 0` and `t = 1`). Both `[NeZero t]` and `[NeZero q]` are required because `ZMod.val` drops
signs at modulus zero. -/
theorem bgvEncryptResidues_eq {d t q : ℕ} [NeZero t] [NeZero q]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    bgvEncryptResidues d t q (polyResidues s.coeffs) (polyResidues a.coeffs)
        (List.ofFn e.coeffs) (polyResidues m.coeffs) =
      ctResidues (encrypt t s a e m) := by
  have has : negacyclicMulResidues d q (polyResidues a.coeffs) (polyResidues s.coeffs) =
      polyResidues (a * s).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs s.coeffs
  dsimp only [bgvEncryptResidues, ctResidues, encrypt, encryptMod]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    Negacyclic.ofCoeffs_coeffs]
  rw [has]
  refine Prod.ext rfl (List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_)
  have hid : i < d := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some,
    valMinAbsResidue_val, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
    coeffs_centerLiftPoly]
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp

/-- `bgvDecryptResidues` computes `polyResidues (BGV.decrypt t s ct).coeffs` for all `d, t : ℕ`
(including `d = 0`, `t = 0`, and `t = 1`). -/
theorem bgvDecryptResidues_eq {d t q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    bgvDecryptResidues d t q (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (decrypt t s ct).coeffs := by
  have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s.coeffs) =
      polyResidues (ct.mask * s).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) ct.mask.coeffs s.coeffs
  dsimp only [bgvDecryptResidues, ctResidues]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    Negacyclic.ofCoeffs_coeffs]
  rw [hmul, subResidues_polyResidues, polyResidues, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  dsimp only [Function.comp_apply, decrypt]
  rw [Ciphertext.phase, ← Negacyclic.coeffs_sub, valMinAbsResidue_val]
  cases t with
  | zero =>
    simp only [↓reduceIte, castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
    rfl
  | succ t =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
      coeffs_centerLiftPoly, ← ZMod.val_intCast, Int.toNat_natCast]

/-- `bgvDecryptResidues` collapses to `List.replicate d 0` at plaintext modulus `t = 1`. -/
theorem bgvDecryptResidues_t_one {d q : ℕ} (s : List ℕ) (ct : List ℕ × List ℕ) :
    bgvDecryptResidues d 1 q s ct = List.replicate d 0 :=
  List.ext_getElem (by simp [bgvDecryptResidues, subResidues, padResidues])
    fun _ _ _ => by simp [bgvDecryptResidues]

/-- `bgvDecryptResidues` agrees with `BGV.decrypt` on the zero ciphertext for all `d, t, q : ℕ`
(including `q = 0`). -/
theorem bgvDecryptResidues_zero_ct {d t q : ℕ} (s : Negacyclic (ZMod q) d) :
    bgvDecryptResidues d t q (polyResidues s.coeffs) (ctResidues (0 : Ciphertext d q)) =
      polyResidues (decrypt t s (0 : Ciphertext d q)).coeffs := by
  by_cases hqz : q = 0
  · subst hqz
    have hpad1 : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
      padResidues_eq_replicate_zero d 0 _ fun _ hx => List.eq_of_mem_replicate hx
    have hm0 : negacyclicMulResidues d 0 (List.replicate d 0) (polyResidues s.coeffs) =
        List.replicate d 0 :=
      negacyclicMulResidues_zero_of_or d 0 _ _ (Or.inl fun _ hx => List.eq_of_mem_replicate hx)
    dsimp only [bgvDecryptResidues]
    rw [ctResidues_zero, hpad1, padResidues_polyResidues, hm0, subResidues_replicate_zero]
    refine List.ext_getElem (by simp [polyResidues]) fun _ _ _ => ?_
    cases t with
    | zero => simp [decrypt, Ciphertext.phase, valMinAbsResidue, polyResidues]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, decrypt, Ciphertext.phase, valMinAbsResidue,
        polyResidues, List.getElem_map, List.getElem_replicate, List.getElem_ofFn,
        Nat.cast_zero, Int.zero_emod, Int.toNat_zero, castPoly, coeffs_mapPoly,
        Int.coe_castRingHom, coeffs_centerLiftPoly, Ciphertext.body_zero, Ciphertext.mask_zero,
        zero_mul, sub_zero, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.valMinAbs_zero,
        Int.cast_zero, ZMod.val_zero]
  · let : NeZero q := ⟨hqz⟩
    exact bgvDecryptResidues_eq s 0

/-! ### 2. Native Congruent Rounding, Modulus Switching, and Multiply-and-Switch -/

/-- Native coefficientwise congruent rounding realizing `BGV.roundCongruentPoly t q q'` on signed
integer lists (independent of degree `d`). -/
@[expose] def roundCongruentResidues (t q q' : ℕ) (p : List ℤ) : List ℤ :=
  p.map (roundCongruent t q q')

/-- Native single-modulus BGV ciphertext modulus switch realizing `BGV.modSwitch`, directly
reusing `RLWE.bgvModSwitchPolyResidues` from
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean` (independent of degree
`d`). -/
@[expose] def bgvModSwitchResidues (t q q' : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (bgvModSwitchPolyResidues t q q' ct.1, bgvModSwitchPolyResidues t q q' ct.2)

/-- Native single-modulus BGV multiplication, relinearization, and congruence-preserving modulus
switch, composing `RLWE.mulRelinResidues` with `bgvModSwitchResidues`. -/
@[expose] def bgvMulModSwitchResidues (d t q q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  bgvModSwitchResidues t q q' (mulRelinResidues d q b ℓ rlk ct₁ ct₂)

/-- `roundCongruentResidues` computes `List.ofFn (BGV.roundCongruentPoly t q q' p).coeffs` for all
`d, t, q, q' : ℕ` (including `d = 0`, `t = 0`, `q = 0`, and `q' = 0`). -/
theorem roundCongruentResidues_eq {d t q q' : ℕ} (p : Negacyclic ℤ d) :
    roundCongruentResidues t q q' (List.ofFn p.coeffs) =
      List.ofFn (roundCongruentPoly t q q' p).coeffs := by
  rw [roundCongruentResidues, List.map_ofFn]
  rfl

/-- `bgvModSwitchResidues` computes `ctResidues (BGV.modSwitch t q q' ct)` for all `d, t : ℕ`
(including `d = 0`, `t = 0`, and `t = 1`). Assumes `[NeZero q]` and `[NeZero q']` (at degenerate
zero moduli, `bgvModSwitchPolyResidues_eq` requires only `d ≠ 0 → 2 < q' → 0 < q` and
`d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q'`). -/
theorem bgvModSwitchResidues_eq {d t q q' : ℕ} [NeZero q] [NeZero q'] (ct : Ciphertext d q) :
    bgvModSwitchResidues t q q' (ctResidues ct) = ctResidues (modSwitch t q q' ct) :=
  Prod.ext
    (bgvModSwitchPolyResidues_eq (fun _ _ => NeZero.pos q) (fun _ _ _ _ => NeZero.pos q') ct.mask)
    (bgvModSwitchPolyResidues_eq (fun _ _ => NeZero.pos q) (fun _ _ _ _ => NeZero.pos q') ct.body)

/-- `bgvMulModSwitchResidues` computes
`ctResidues (BGV.modSwitch t q q' (mulRelin b ℓ rlk ct₁ ct₂))` for all `d, t, b, ℓ : ℕ` (including
`d = 0`, `t = 0`, `t = 1`, `b = 0`, and `ℓ = 0`). -/
theorem bgvMulModSwitchResidues_eq {d t q q' b ℓ : ℕ} [NeZero q] [NeZero q']
    (rlk : KeySwitchKey d q ℓ) (ct₁ ct₂ : Ciphertext d q) :
    bgvMulModSwitchResidues d t q q' b ℓ (kskResidues rlk) (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (modSwitch t q q' (mulRelin b ℓ rlk ct₁ ct₂)) := by
  rw [bgvMulModSwitchResidues, mulRelinResidues_eq, bgvModSwitchResidues_eq]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bgvEncryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, keys, mask, noise, and plaintext residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {s a : α → List ℕ} {e : α → List ℤ} {m : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (he : ComputableInPolyTime e enc (encList encIntBin))
    (hm : ComputableInPolyTime m enc (encList encNat)) :
    ComputableInPolyTime (fun x => bgvEncryptResidues (d x) (t x) (q x) (s x) (a x) (e x) (m x))
      enc encCtResidues := by
  realize_ppt [bgvEncryptResidues]

/-- `bgvDecryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, secret key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => bgvDecryptResidues (d x) (t x) (q x) (s x) (ct x))
      enc (encList encNat) := by
  have hph : ComputableInPolyTime
      (fun x => subResidues (q x) (padResidues (d x) (q x) (ct x).2)
        (negacyclicMulResidues (d x) (q x) (padResidues (d x) (q x) (ct x).1)
          (padResidues (d x) (q x) (s x))))
      enc (encList encNat) := by realize_ppt
  have hz : ComputableInPolyTime (fun x : α × ℕ => valMinAbsResidue (q x.1) x.2)
      (encProd enc encNat) encIntBin :=
    ComputableInPolyTime.valMinAbsResidue
      (hq.comp (ComputableInPolyTime.fst enc encNat))
      (ComputableInPolyTime.snd enc encNat)
  have hcoeff : ComputableInPolyTime
      (fun x : α × ℕ =>
        let z := valMinAbsResidue (q x.1) x.2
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

/-- `roundCongruentResidues` is computable in uniform polynomial time with binary `t`, `q`, `q'`,
and signed binary integer lists (no degree parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_roundCongruentResidues {α : Type} {enc : α ↪ List Bool}
    {t q q' : α → ℕ} {p : α → List ℤ}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hp : ComputableInPolyTime p enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => roundCongruentResidues (t x) (q x) (q' x) (p x))
      enc (encList encIntBin) := by
  realize_ppt [roundCongruentResidues]

/-- `bgvModSwitchResidues` is computable in uniform polynomial time with binary `t`, `q`, `q'`,
and ciphertext residues (no degree parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_bgvModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {t q q' : α → ℕ} {ct : α → List ℕ × List ℕ}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => bgvModSwitchResidues (t x) (q x) (q' x) (ct x))
      enc encCtResidues := by
  realize_ppt [bgvModSwitchResidues]

/-- `bgvMulModSwitchResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `q'`, `b`, `ℓ`, relinearization key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bgvMulModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t q q' b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => bgvMulModSwitchResidues (d x) (t x) (q x) (q' x) (b x) (ℓ x)
      (rlk x) (ct₁ x) (ct₂ x)) enc encCtResidues := by
  realize_ppt [bgvMulModSwitchResidues]

/-! ### 4. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: `d = 2, t = 5, q = 251, q' = 61` (`q' ≡ q [MOD 5]`), `b = 3, ℓ = 3` (`2^9 = 512 ≥ 251`),
-- nonzero secret `s = ![1, -1]`, nonzero masks, nonzero noise `e = 1`, nonzero `rlk` error `5 • 1`,
-- and nonzero plaintext product `m₁ * m₂ = ![1, 3]`, exercising all 6 native BGV operations.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let sQ : Negacyclic (ZMod 251) 2 := castPoly s
    let sQ' : Negacyclic (ZMod 61) 2 := castPoly s
    let a₁ : Negacyclic (ZMod 251) 2 := Negacyclic.ofCoeffs ![3, 4]
    let a₂ : Negacyclic (ZMod 251) 2 := Negacyclic.ofCoeffs ![5, 2]
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
    let e : Negacyclic ℤ 2 := 1
    let ct₁ := encrypt 5 sQ a₁ e m₁
    let ct₂ := encrypt 5 sQ a₂ e m₂
    let rlk : KeySwitchKey 2 251 3 :=
      ⟨fun j =>
        let a : Negacyclic (ZMod 251) 2 := Negacyclic.ofCoeffs ![j.val + 2, j.val + 1]
        ⟨a, a * sQ + ((2 ^ (j.val * 3) : ℕ) : ZMod 251) • (sQ ^ 2) +
          castPoly ((5 : ℤ) • (1 : Negacyclic ℤ 2))⟩⟩
    let sr := polyResidues sQ.coeffs
    let sr' := polyResidues sQ'.coeffs
    let c1 := ctResidues ct₁
    let c2 := ctResidues ct₂
    let rlkr := kskResidues rlk
    m₁ * m₂ ≠ 0 ∧
      bgvEncryptResidues 2 5 251 sr (polyResidues a₁.coeffs) (List.ofFn e.coeffs)
        (polyResidues m₁.coeffs) = c1 ∧
      ctScalarMulResidues 251 3 c1 = ctResidues (bgvScalarMul 3 ct₁) ∧
      roundCongruentResidues 5 251 61 (List.ofFn e.coeffs) =
        List.ofFn (roundCongruentPoly 5 251 61 e).coeffs ∧
      bgvModSwitchResidues 5 251 61 c1 = ctResidues (modSwitch 5 251 61 ct₁) ∧
      bgvMulModSwitchResidues 2 5 251 61 3 3 rlkr c1 c2 =
        ctResidues (modSwitch 5 251 61 (mulRelin 3 3 rlk ct₁ ct₂)) ∧
      bgvDecryptResidues 2 5 251 sr c1 = [1, 1] ∧
      bgvDecryptResidues 2 5 251 sr (ctScalarMulResidues 251 3 c1) = [3, 3] ∧
      bgvDecryptResidues 2 5 61 sr' (bgvModSwitchResidues 5 251 61 c1) = [1, 1] ∧
      bgvDecryptResidues 2 5 61 sr' (bgvMulModSwitchResidues 2 5 251 61 3 3 rlkr c1 c2) =
        [1, 3] := by
  intro s sQ sQ' a₁ a₂ m₁ m₂ e ct₁ ct₂ rlk sr sr' c1 c2 rlkr
  have hmul_nz : m₁ * m₂ ≠ 0 := by
    intro h0
    have h := congrArg (fun p : Negacyclic (ZMod 5) 2 => p.coeffs 0) h0
    have hc : (m₁ * m₂).coeffs 0 = (1 : ZMod 5) := by decide
    rw [hc, Negacyclic.coeffs_zero, Pi.zero_apply] at h
    exact (by decide : (1 : ZMod 5) ≠ 0) h
  have hdec1 : bgvDecryptResidues 2 5 251 sr c1 = [1, 1] := by
    rw [bgvDecryptResidues_eq, decrypt_encrypt sQ a₁ e m₁ (B_e := 1) (fun r => by
      rw [Negacyclic.coeffs_one]
      split_ifs <;> simp) (by decide)]
    decide
  exact ⟨hmul_nz, bgvEncryptResidues_eq sQ a₁ e m₁,
    by simpa [bgvScalarMul, materializeCiphertext_eq] using ctScalarMulResidues_eq 3 ct₁,
    roundCongruentResidues_eq e, bgvModSwitchResidues_eq ct₁,
    bgvMulModSwitchResidues_eq rlk ct₁ ct₂, hdec1, by decide, by decide, by decide⟩

-- W2: closed concrete `decide` evaluations and boundary cases (`d = 0`, `t = 0`, `t = 1`, `q = 0`,
-- `q = 1`, `q' = 0`, `q' = 1`, `b = 0`, `ℓ = 0`).
private example :
    bgvEncryptResidues 0 5 251 [] [] [] [] = ([], []) ∧
      bgvDecryptResidues 0 5 251 [] ([], []) = [] ∧
      bgvDecryptResidues 2 0 17 [0, 0] ([0, 0], [16, 0]) = [1, 0] ∧
      bgvDecryptResidues 2 1 251 [1, 2] ([3, 4], [5, 6]) = [0, 0] ∧
      bgvDecryptResidues 2 5 1 [0, 0] ([0, 0], [0, 0]) = [0, 0] ∧
      ctScalarMulResidues 251 (-3) ([1, 2], [3, 4]) = ([248, 245], [242, 239]) ∧
      roundCongruentResidues 0 251 61 [3, -4] = [3, -4] ∧
      roundCongruentResidues 5 0 61 [3, -4] = [3, -4] ∧
      bgvModSwitchResidues 5 251 0 ([3, 4], [5, 6]) = ([0, 0], [0, 1]) ∧
      bgvModSwitchResidues 5 251 1 ([3, 4], [5, 6]) = ([0, 0], [0, 0]) ∧
      bgvMulModSwitchResidues 2 5 251 61 0 0 [] ([0, 0], [1, 2]) ([0, 0], [2, 1]) =
        ([0, 0], [0, 0]) := by
  decide

end Cslib.Crypto.RLWE.BGV
