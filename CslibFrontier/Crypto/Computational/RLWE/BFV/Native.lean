/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for BFV Homomorphic Encryption

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for symmetric scale-invariant BFV homomorphic
encryption, decryption, rounded tensor multiplication, relinearized multiplication, and
modulus switching over `Negacyclic (ZMod q) d`, reusing
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`,
`CslibFrontier/Computability/PolyTime/Int/Negacyclic.lean`, and
`CslibFrontier/Computability/PolyTime/ZMod/ModulusSwitch.lean`:

1. **Integer negacyclic multiplication and rounded scaling** (`negacyclicMulIntResidues`,
   `roundScaleResidues`): exact integer multiplication modulo `X ^ d + 1` reusing `mulZJet` and
   integer-only nearest-integer scaling `round ((t / q) * x) mod q` agreeing with
   `RLWE.roundScalePoly` for all `t, q : ℕ` (including `t = 0` and `q = 0`).
2. **Encryption, trivial ciphertexts, and decryption** (`bfvEncryptResidues`,
   `bfvTrivialCtResidues`, `bfvDecryptResidues`): canonical residue-list realizations of
   `BFV.encrypt`, `BFV.trivialCt`, and `BFV.decrypt` (reusing `ZMod.modulusSwitchResidue` and
   `KeySwitch.Native`'s `ctResidues`, `encCtResidues`), valid for all `d, t : ℕ` (including
   `d = 0`, `t = 0`, and `t = 1`), and also `q = 0` for `bfvTrivialCtResidues` and
   `bfvDecryptResidues`.
3. **Homomorphic multiplication and modulus switching** (`bfvTensorMulResidues`, `bfvMulResidues`,
   `bfvModSwitchResidues`): centered integer tensor product with rounded rescaling matching
   `BFV.tensorMul`, relinearized multiplication composing `RLWE.relinResidues` to match
   `BFV.mul`, and coefficientwise modulus switching matching `RLWE.ciphertextModSwitch`, all valid
   for every `d, q, q' : ℕ` (including `q = 0` and `q' = 0`).
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   witnesses keeping all moduli `t, q, q'`, gadget parameters `b, ℓ`, and residues in binary
   `encNat` / `encIntBin` (only polynomial degree `d` uses unary `encUnary`), plus closed
   nonzero and boundary `private example` witnesses.

## Scope

This module supplies native word-level arithmetic and uniform efficiency certificates for the
deterministic BFV operations in `CslibFrontier/Crypto/Computational/RLWE/BFV/Basic.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BFV.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch.lean`. It makes no security claim,
sampling claim, hardness assumption, or NTT optimization claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.negacyclicMulIntResidues`,
  `Cslib.Crypto.RLWE.BFV.roundScaleResidues`: integer negacyclic multiplication reusing `mulZJet`
  and integer-only rounded scaling modulo `q`.
* `Cslib.Crypto.RLWE.BFV.bfvEncryptResidues`, `Cslib.Crypto.RLWE.BFV.bfvTrivialCtResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvDecryptResidues`: native BFV encryption, trivial encryption, and
  decryption on residue lists.
* `Cslib.Crypto.RLWE.BFV.bfvTensorMulResidues`, `Cslib.Crypto.RLWE.BFV.bfvMulResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvModSwitchResidues`: native BFV rounded tensor multiplication,
  relinearized multiplication, and modulus switching.

## Main results

* `Cslib.Crypto.RLWE.BFV.negacyclicMulIntResidues_ofFn`,
  `Cslib.Crypto.RLWE.BFV.roundScaleResidues_eq`: exact semantic agreement with `negacyclicMul` and
  `RLWE.roundScalePoly`.
* `Cslib.Crypto.RLWE.BFV.bfvEncryptResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvTrivialCtResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvDecryptResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvTensorMulResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvMulResidues_eq`, `Cslib.Crypto.RLWE.BFV.bfvModSwitchResidues_eq`:
  exact algebraic agreement with `BFV.encrypt`, `BFV.trivialCt`, `BFV.decrypt`, `BFV.tensorMul`,
  `BFV.mul`, and `RLWE.ciphertextModSwitch`.
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_negacyclicMulIntResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_roundScaleResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvEncryptResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvTrivialCtResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvDecryptResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvTensorMulResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvMulResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvModSwitchResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science,
  vol. 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, Lecture Notes in
  Computer Science, vol. 6110, pp. 1–23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Integer Negacyclic Multiplication and Rounded Scaling -/

/-- Exact integer negacyclic polynomial multiplication modulo `X ^ d + 1`, reusing `mulZJet`.
Short lists are zero-padded and entries beyond index `d - 1` are ignored. -/
@[expose] def negacyclicMulIntResidues (d : ℕ) (a b : List ℤ) : List ℤ :=
  let c := mulZJet (2 * d) (a.take d) (b.take d)
  (List.range d).map fun i => c.getD i 0 - c.getD (d + i) 0

/-- Integer-only coefficientwise nearest-integer scaling `round ((t / q) * x) mod q`, returning
canonical residues in `0, ..., q - 1` (and `0` at `q = 0`), matching `RLWE.roundScalePoly`
reduced modulo `q` for all `t, q : ℕ`. -/
@[expose] def roundScaleResidues (d t q : ℕ) (p : List ℤ) : List ℕ :=
  (List.range d).map fun i =>
    (((2 * (t : ℤ) * p.getD i 0 + q) / (2 * (q : ℤ))) % (q : ℤ)).toNat

/-- `negacyclicMulIntResidues` agrees with `negacyclicMul` on `Fin d → ℤ` for all `d : ℕ`. -/
theorem negacyclicMulIntResidues_ofFn {d : ℕ} (a b : Fin d → ℤ) :
    negacyclicMulIntResidues d (List.ofFn a) (List.ofFn b) =
      List.ofFn (negacyclicMul a b) := by
  refine List.ext_getElem (by simp [negacyclicMulIntResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [negacyclicMulIntResidues] using hi
  simp only [negacyclicMulIntResidues, List.take_of_length_le List.length_ofFn.le,
    List.getElem_map, List.getElem_range, List.getElem_ofFn, ← Polynomial.coeff_ofCoeffList,
    coeff_ofCoeffList_mulZJet (by omega : i < 2 * d),
    coeff_ofCoeffList_mulZJet (by omega : d + i < 2 * d),
    ← negacyclicMul_eq_coeff_mul a b ⟨i, hid⟩]

/-- `roundScaleResidues` agrees with `polyResidues (castPoly (roundScalePoly t q p)).coeffs` for
all `d, t, q : ℕ` (including `d = 0`, `t = 0`, and `q = 0`). -/
theorem roundScaleResidues_eq {d t q : ℕ} (p : Negacyclic ℤ d) :
    roundScaleResidues d t q (List.ofFn p.coeffs) =
      polyResidues (castPoly (q := q) (roundScalePoly t q p)).coeffs := by
  refine List.ext_getElem (by simp [roundScaleResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [roundScaleResidues] using hi
  simp only [roundScaleResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte,
    Option.getD_some, castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_roundScalePoly]
  cases q with
  | zero =>
    simp
  | succ q =>
    rw [← ZMod.round_scale_eq_div (Nat.succ_pos q) t (p.coeffs ⟨i, hid⟩),
      ← ZMod.val_intCast, Int.toNat_natCast]

/-! ### 2. Native Encryption, Trivial Ciphertexts, and Decryption -/

/-- Native residue-list BFV encryption realizing `BFV.encrypt` on mask `a`, secret `s`, signed
integer noise `v`, and plaintext residues `m` modulo `t`. -/
@[expose] def bfvEncryptResidues (d t q : ℕ) (s a : List ℕ) (v : List ℤ) (m : List ℕ) :
    List ℕ × List ℕ :=
  let asProd := negacyclicMulResidues d q (padResidues d q a) (padResidues d q s)
  let delta := q / t
  let body := (List.range d).map fun i =>
    (((asProd.getD i 0 : ℤ) + (delta : ℤ) * (m.getD i 0 % t : ℕ) + v.getD i 0) % (q : ℤ)).toNat
  (padResidues d q a, body)

/-- Native noiseless trivial BFV encryption realizing `BFV.trivialCt t W` on integer plaintext
representative `W`. -/
@[expose] def bfvTrivialCtResidues (d t q : ℕ) (W : List ℤ) : List ℕ × List ℕ :=
  let delta := q / t
  (List.replicate d 0,
    (List.range d).map fun i => (((delta : ℤ) * W.getD i 0) % (q : ℤ)).toNat)

/-- Native residue-list BFV decryption realizing `BFV.decrypt`: computes `b - a * s mod q` and
applies `ZMod.modulusSwitchResidue q t` coefficientwise. -/
@[expose] def bfvDecryptResidues (d t q : ℕ) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ :=
  let ph := subResidues q (padResidues d q ct.2)
    (negacyclicMulResidues d q (padResidues d q ct.1) (padResidues d q s))
  ph.map fun (r : ℕ) => ZMod.modulusSwitchResidue q t (r : ℤ)

private theorem modulusSwitchResidue_eq_val_all (q p : ℕ) (x : ZMod q) :
    ZMod.modulusSwitchResidue q p (x.val : ℤ) = (ZMod.modulusSwitch p x).val := by
  cases q with
  | zero =>
    simp [ZMod.modulusSwitchResidue, ZMod.modulusSwitch]
  | succ q =>
    cases p with
    | zero =>
      have hdiv : ((q + 1 : ℕ) : ℤ) / (2 * ((q + 1 : ℕ) : ℤ)) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp only [ZMod.modulusSwitchResidue, ZMod.modulusSwitch, Nat.cast_zero, mul_zero, zero_mul,
        zero_add, Int.emod_zero, hdiv, Int.toNat_zero, zero_div, round_zero, Int.cast_zero,
        ZMod.val_zero]
    | succ p =>
      rw [ZMod.modulusSwitchResidue_eq_val (Nat.succ_pos q) (Nat.succ_pos p), Int.cast_natCast,
        ZMod.natCast_zmod_val]

/-- `bfvEncryptResidues` computes `ctResidues (BFV.encrypt t s a v m)` for all `d, t : ℕ`
(including `d = 0`, `t = 0`, and `t = 1`). -/
theorem bfvEncryptResidues_eq {d t q : ℕ} [NeZero q]
    (s a : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    bfvEncryptResidues d t q (polyResidues s.coeffs) (polyResidues a.coeffs)
        (List.ofFn v.coeffs) (polyResidues m.coeffs) =
      ctResidues (encrypt t s a v m) := by
  have has : negacyclicMulResidues d q (polyResidues a.coeffs) (polyResidues s.coeffs) =
      polyResidues (a * s).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs s.coeffs
  dsimp only [bfvEncryptResidues, ctResidues, encrypt]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    Negacyclic.ofCoeffs_coeffs]
  rw [has]
  refine Prod.ext rfl (List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_)
  have hid : i < d := by simpa using hi
  have hmmod : (m.coeffs ⟨i, hid⟩).val % t = (m.coeffs ⟨i, hid⟩).val := by
    cases t with
    | zero => exact Nat.mod_zero _
    | succ t => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some, hmmod,
    Negacyclic.coeffs_add, Pi.add_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_plainLift, delta]
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp [add_assoc]

/-- `bfvTrivialCtResidues` computes `ctResidues (BFV.trivialCt t W)` for all `d, t, q : ℕ`
(including `d = 0`, `t = 0`, `t = 1`, and `q = 0`). -/
theorem bfvTrivialCtResidues_eq {d t q : ℕ} (W : Negacyclic ℤ d) :
    bfvTrivialCtResidues d t q (List.ofFn W.coeffs) =
      ctResidues (trivialCt t (q := q) W) := by
  dsimp only [bfvTrivialCtResidues, ctResidues, trivialCt]
  cases q with
  | zero =>
    refine Prod.ext ?_ ?_
    · exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
    · exact List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues, delta]
  | succ q =>
    refine Prod.ext
      (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues])
      (List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_)
    have hid : i < d := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some,
      castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, delta]
    rw [← ZMod.val_intCast, Int.toNat_natCast]

/-- `bfvDecryptResidues` computes `polyResidues (BFV.decrypt t s ct).coeffs` for all `d, t, q : ℕ`
(including `d = 0`, `t = 0`, `t = 1`, and `q = 0`). -/
theorem bfvDecryptResidues_eq {d t q : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    bfvDecryptResidues d t q (polyResidues s.coeffs) (ctResidues ct) =
      polyResidues (decrypt t s ct).coeffs := by
  cases q with
  | zero =>
    refine List.ext_getElem ?_ fun _ _ _ => ?_
    · simp [bfvDecryptResidues, subResidues, padResidues, polyResidues]
    · simp [bfvDecryptResidues, subResidues, padResidues, polyResidues,
        ZMod.modulusSwitchResidue, decrypt, ZMod.modulusSwitch]
  | succ q =>
    have hmul : negacyclicMulResidues d (q + 1) (polyResidues ct.mask.coeffs)
        (polyResidues s.coeffs) = polyResidues (ct.mask * s).coeffs := by
      simpa only [polyResidues, Negacyclic.coeffs_mul] using
        negacyclicMulResidues_ofFn (Nat.succ_pos q) ct.mask.coeffs s.coeffs
    dsimp only [bfvDecryptResidues, ctResidues]
    simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      Negacyclic.ofCoeffs_coeffs]
    rw [hmul, subResidues_polyResidues, polyResidues, polyResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    simpa only [Function.comp_apply, decrypt, Negacyclic.coeffs_ofCoeffs, Ciphertext.phase,
      Negacyclic.coeffs_sub, Pi.sub_apply] using
      modulusSwitchResidue_eq_val_all (q + 1) t ((ct.phase s).coeffs i)

/-! ### 3. Native Rounded Tensor Multiplication, Relinearization, and Modulus Switching -/

/-- Native residue-list BFV rounded tensor multiplication realizing `BFV.tensorMul` via centered
lifts, `negacyclicMulIntResidues`, and `roundScaleResidues`. -/
@[expose] def bfvTensorMulResidues (d t q : ℕ) (ct₁ ct₂ : List ℕ × List ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let a₁ := (padResidues d q ct₁.1).map (valMinAbsResidue q)
  let b₁ := (padResidues d q ct₁.2).map (valMinAbsResidue q)
  let a₂ := (padResidues d q ct₂.1).map (valMinAbsResidue q)
  let b₂ := (padResidues d q ct₂.2).map (valMinAbsResidue q)
  let c0 := roundScaleResidues d t q (negacyclicMulIntResidues d b₁ b₂)
  let s1 := negacyclicMulIntResidues d a₁ b₂
  let s2 := negacyclicMulIntResidues d a₂ b₁
  let c1 := roundScaleResidues d t q ((s1.zip s2).map fun pair => -(pair.1 + pair.2))
  let c2 := roundScaleResidues d t q (negacyclicMulIntResidues d a₁ a₂)
  (c0, c1, c2)

/-- Native residue-list BFV homomorphic multiplication composing `bfvTensorMulResidues` with
`RLWE.relinResidues` from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. -/
@[expose] def bfvMulResidues (d t q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  relinResidues d q b ℓ rlk (bfvTensorMulResidues d t q ct₁ ct₂)

/-- Native coefficientwise BFV ciphertext modulus switch realizing `RLWE.ciphertextModSwitch`
via `ZMod.modulusSwitchResidue` (independent of degree `d`). -/
@[expose] def bfvModSwitchResidues (q q' : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (ct.1.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ),
    ct.2.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ))

/-- `bfvTensorMulResidues` computes `quadCtResidues (BFV.tensorMul t ct₁ ct₂)` for all
`d, t, q : ℕ` (including `d = 0`, `t = 0`, `t = 1`, and `q = 0`). -/
theorem bfvTensorMulResidues_eq {d t q : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    bfvTensorMulResidues d t q (ctResidues ct₁) (ctResidues ct₂) =
      quadCtResidues (tensorMul t ct₁ ct₂) := by
  cases q with
  | zero =>
    have hround (p : List ℤ) : roundScaleResidues d t 0 p = List.replicate d 0 :=
      List.ext_getElem (by simp [roundScaleResidues]) fun _ _ _ => by simp [roundScaleResidues]
    have hzero : ∀ p : Negacyclic ℤ d,
        polyResidues (castPoly (q := 0) (roundScalePoly t 0 p)).coeffs = List.replicate d 0 :=
      fun p => List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
    dsimp only [bfvTensorMulResidues, quadCtResidues, tensorMul, tensorMulInt, QuadCiphertext.map]
    simp only [hround, hzero]
  | succ q =>
    have hcl (p : Negacyclic (ZMod (q + 1)) d) :
        (padResidues d (q + 1) (polyResidues p.coeffs)).map (valMinAbsResidue (q + 1)) =
          List.ofFn (centerLiftPoly p).coeffs := by
      rw [padResidues_eq_polyResidues, decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs,
        polyResidues, List.map_ofFn]
      exact congrArg List.ofFn <| funext fun i => by
        simp only [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]
    have hmul (p₁ p₂ : Negacyclic ℤ d) :
        negacyclicMulIntResidues d (List.ofFn p₁.coeffs) (List.ofFn p₂.coeffs) =
          List.ofFn (p₁ * p₂).coeffs :=
      negacyclicMulIntResidues_ofFn p₁.coeffs p₂.coeffs
    have hneg (p₁ p₂ : Negacyclic ℤ d) :
        ((List.ofFn p₁.coeffs).zip (List.ofFn p₂.coeffs)).map (fun pair => -(pair.1 + pair.2)) =
          List.ofFn (-(p₁ + p₂)).coeffs :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    dsimp only [bfvTensorMulResidues, ctResidues, quadCtResidues, tensorMul, tensorMulInt,
      QuadCiphertext.map]
    rw [hcl ct₁.mask, hcl ct₁.body, hcl ct₂.mask, hcl ct₂.body,
      hmul, hmul, hmul, hmul, hneg,
      roundScaleResidues_eq, roundScaleResidues_eq, roundScaleResidues_eq]

/-- `bfvMulResidues` computes `ctResidues (BFV.mul t b ℓ rlk ct₁ ct₂)` for all `d, t, q, b, ℓ : ℕ`
(including `d = 0`, `t = 0`, `t = 1`, `q = 0`, `b = 0`, and `ℓ = 0`). -/
theorem bfvMulResidues_eq {d t q b ℓ : ℕ} (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) :
    bfvMulResidues d t q b ℓ (kskResidues rlk) (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (mul t b ℓ rlk ct₁ ct₂) := by
  cases q with
  | zero =>
    have h0 (p : Negacyclic ℤ d) : castPoly (q := 0) (roundScalePoly t 0 p) = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [castPoly, coeffs_mapPoly, coeffs_roundScalePoly]
    have hrep0 : polyResidues (0 : Fin d → ZMod 0) = List.replicate d 0 :=
      List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
    have hget0 (i : ℕ) : (List.replicate d 0)[i]?.getD 0 = 0 := by
      simp only [List.getElem?_replicate]
      split_ifs <;> rfl
    have hpad0 : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
      List.ext_getElem (by simp [padResidues]) fun _ _ _ => by simp [padResidues, hget0]
    have hsub0 : subResidues 0 (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
      List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues]
    have hmul0 (a : List ℕ) : negacyclicMulResidues d 0 (List.replicate d 0) a =
        List.replicate d 0 := by
      have hz :
          Polynomial.ofCoeffList ((List.replicate d 0).map Int.ofNat) = (0 : Polynomial ℤ) := by
        ext k
        rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_zero, List.map_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> rfl
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hid : i < d := by simpa using hi
      simp only [negacyclicMulResidues, List.getElem_map, List.getElem_range, List.take_replicate,
        Nat.min_self, List.getElem_replicate, ← Polynomial.coeff_ofCoeffList,
        coeff_ofCoeffList_mulZJet (by omega : i < 2 * d),
        coeff_ofCoeffList_mulZJet (by omega : d + i < 2 * d), hz, zero_mul,
        Polynomial.coeff_zero, sub_self, Nat.cast_zero, Int.emod_zero, Int.toNat_zero]
    have hks : keySwitchResidues d 0 b ℓ (kskResidues rlk)
        (List.replicate d 0, List.replicate d 0) = (List.replicate d 0, List.replicate d 0) := by
      have hdec : polyDecompResidues d 0 b (min (kskResidues rlk).length ℓ) (List.replicate d 0) =
          List.replicate (min (kskResidues rlk).length ℓ) (List.replicate d 0) :=
        List.ext_getElem (by simp [polyDecompResidues]) fun _ _ _ =>
          List.ext_getElem (by simp [polyDecompResidues]) fun _ _ _ => by
            simp [polyDecompResidues, hget0]
      have hin (v : List (List ℕ)) :
          negacyclicInnerResidues d 0 (List.replicate (min (kskResidues rlk).length ℓ)
            (List.replicate d 0)) v = List.replicate d 0 :=
        List.ext_getElem (by simp [negacyclicInnerResidues]) fun i hi _ => by
          have hid : i < d := by simpa [negacyclicInnerResidues] using hi
          simp only [negacyclicInnerResidues, List.getElem_map, List.getElem_range,
            List.getElem_replicate, Nat.mod_zero]
          refine List.sum_eq_zero fun x hx => ?_
          simp only [List.mem_map, Prod.exists] at hx
          obtain ⟨_, ⟨p1, p2, hp, rfl⟩, rfl⟩ := hx
          rw [List.eq_of_mem_replicate (List.of_mem_zip hp).1, hmul0]
          simp [List.getD_eq_getElem?_getD, hid]
      simp only [keySwitchResidues, hdec, hin, hpad0, hsub0]
    have hpd0 (j : Fin ℓ) : polyDecomp b ℓ (0 : Negacyclic (ZMod 0) d) j = 0 :=
      Negacyclic.ext <| funext fun _ => by simp [polyDecomp]
    rw [bfvMulResidues, bfvTensorMulResidues_eq]
    simp only [quadCtResidues, tensorMul, tensorMulInt, QuadCiphertext.map, h0, hrep0,
      relinResidues, hks, ctSubResidues, hpad0, hsub0, mul, relin, keySwitch, keySwitchWith,
      hpd0, map_zero, zero_mul, Finset.sum_const_zero, Ciphertext.mask_sub, Ciphertext.body_sub,
      neg_zero, sub_zero, ctResidues, Negacyclic.coeffs_zero]
  | succ q =>
    rw [bfvMulResidues, bfvTensorMulResidues_eq, relinResidues_eq, mul]

/-- `bfvModSwitchResidues` computes `ctResidues (ciphertextModSwitch q' ct)` for all
`d, q, q' : ℕ` (including `d = 0`, `q = 0`, and `q' = 0`). -/
theorem bfvModSwitchResidues_eq {d q q' : ℕ} (ct : Ciphertext d q) :
    bfvModSwitchResidues q q' (ctResidues ct) = ctResidues (ciphertextModSwitch q' ct) := by
  have hmap (p : Negacyclic (ZMod q) d) :
      (polyResidues p.coeffs).map (fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)) =
        polyResidues (polyModSwitch q' p).coeffs := by
    rw [polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      simpa only [Function.comp_apply, polyModSwitch_coeffs] using
        modulusSwitchResidue_eq_val_all q q' (p.coeffs i)
  exact Prod.ext (hmap ct.mask) (hmap ct.body)

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `negacyclicMulIntResidues` is computable in uniform polynomial time with unary `d` and signed
binary integer coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicMulIntResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {a b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encIntBin))
    (hb : ComputableInPolyTime b enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => negacyclicMulIntResidues (d x) (a x) (b x))
      enc (encList encIntBin) := by
  have _ : ComputableInPolyTime
      (fun x => mulZJet (2 * d x) ((a x).take (d x)) ((b x).take (d x)))
      enc (encList encIntBin) :=
    computableInPolyTime_mulZJet (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [negacyclicMulIntResidues]

/-- `roundScaleResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, and signed integer coefficients. -/
@[fun_prop]
theorem computableInPolyTime_roundScaleResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {p : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => roundScaleResidues (d x) (t x) (q x) (p x))
      enc (encList encNat) := by
  realize_ppt [roundScaleResidues]

/-- `bfvEncryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, keys, mask, noise, and plaintext residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {s a : α → List ℕ} {v : α → List ℤ} {m : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encIntBin))
    (hm : ComputableInPolyTime m enc (encList encNat)) :
    ComputableInPolyTime (fun x => bfvEncryptResidues (d x) (t x) (q x) (s x) (a x) (v x) (m x))
      enc encCtResidues := by
  realize_ppt [bfvEncryptResidues]

/-- `bfvTrivialCtResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, and signed integer message representatives. -/
@[fun_prop]
theorem computableInPolyTime_bfvTrivialCtResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {W : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hW : ComputableInPolyTime W enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => bfvTrivialCtResidues (d x) (t x) (q x) (W x))
      enc encCtResidues := by
  realize_ppt [bfvTrivialCtResidues]

/-- `bfvDecryptResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, secret key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => bfvDecryptResidues (d x) (t x) (q x) (s x) (ct x))
      enc (encList encNat) := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [bfvDecryptResidues]

/-- `bfvTensorMulResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`q`, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvTensorMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t q : α → ℕ} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => bfvTensorMulResidues (d x) (t x) (q x) (ct₁ x) (ct₂ x))
      enc encQuadCtResidues := by
  realize_ppt [bfvTensorMulResidues]

/-- `bfvMulResidues` is computable in uniform polynomial time with unary `d` and binary `t`, `q`,
`b`, `ℓ`, relinearization key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_bfvMulResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)} {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime (fun x => bfvMulResidues (d x) (t x) (q x) (b x) (ℓ x) (rlk x)
      (ct₁ x) (ct₂ x)) enc encCtResidues := by
  realize_ppt [bfvMulResidues]

/-- `bfvModSwitchResidues` is computable in uniform polynomial time with binary `q`, `q'`, and
ciphertext residues (no degree parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_bfvModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {q q' : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => bfvModSwitchResidues (q x) (q' x) (ct x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [bfvModSwitchResidues]

/-! ### 5. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: `d = 2, t = 5, q = 257, q' = 65, b = 3, ℓ = 3` (`2^9 = 512 ≥ 257`) with nonzero secret
-- `s = ![1, -1]`, nonzero masks, nonzero noise `v = 1`, nonzero `rlk` error `e = 1`, and nonzero
-- plaintext product `m₁ * m₂ = ![1, 3]`, exercising `bfvEncryptResidues`, `bfvTrivialCtResidues`,
-- `bfvTensorMulResidues`, `bfvMulResidues`, `bfvModSwitchResidues`, and `bfvDecryptResidues`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let sQ : Negacyclic (ZMod 257) 2 := castPoly s
    let a₁ : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![3, 4]
    let a₂ : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![5, 2]
    let m₁ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![2, 1]
    let v : Negacyclic ℤ 2 := 1
    let ct₁ := encrypt 5 sQ a₁ v m₁
    let ct₂ := encrypt 5 sQ a₂ v m₂
    let rlk : KeySwitchKey 2 257 3 :=
      ⟨fun j =>
        let a : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![j.val + 2, j.val + 1]
        ⟨a, a * sQ + ((2 ^ (j.val * 3) : ℕ) : ZMod 257) • (sQ ^ 2) + castPoly (1 : Negacyclic ℤ 2)⟩⟩
    let sr := polyResidues sQ.coeffs
    let c1 := ctResidues ct₁
    let c2 := ctResidues ct₂
    let rlkr := kskResidues rlk
    m₁ * m₂ ≠ 0 ∧
      bfvEncryptResidues 2 5 257 sr (polyResidues a₁.coeffs) (List.ofFn v.coeffs)
        (polyResidues m₁.coeffs) = c1 ∧
      bfvTrivialCtResidues 2 5 257 (List.ofFn (plainLift m₁).coeffs) =
        ctResidues (trivialCt 5 (q := 257) (plainLift m₁)) ∧
      bfvTensorMulResidues 2 5 257 c1 c2 = quadCtResidues (tensorMul 5 ct₁ ct₂) ∧
      bfvMulResidues 2 5 257 3 3 rlkr c1 c2 = ctResidues (mul 5 3 3 rlk ct₁ ct₂) ∧
      bfvModSwitchResidues 257 65 c1 = ctResidues (ciphertextModSwitch 65 ct₁) ∧
      bfvDecryptResidues 2 5 257 sr c1 = [1, 1] ∧
      bfvDecryptResidues 2 5 257 sr (bfvMulResidues 2 5 257 3 3 rlkr c1 c2) = [1, 3] := by
  intro s sQ a₁ a₂ m₁ m₂ v ct₁ ct₂ rlk sr c1 c2 rlkr
  have hmul_nz : m₁ * m₂ ≠ 0 := by
    intro h0
    have h := congrArg (fun p : Negacyclic (ZMod 5) 2 => p.coeffs 0) h0
    have hc : (m₁ * m₂).coeffs 0 = (1 : ZMod 5) := by decide
    rw [hc, Negacyclic.coeffs_zero, Pi.zero_apply] at h
    exact (by decide : (1 : ZMod 5) ≠ 0) h
  have hdec1 : bfvDecryptResidues 2 5 257 sr c1 = [1, 1] := by
    rw [bfvDecryptResidues_eq, decrypt_encrypt sQ a₁ v m₁ (B_v := 1) (fun r => by
      rw [Negacyclic.coeffs_one]
      split_ifs <;> simp) (by decide)]
    decide
  have hdec_mul : bfvDecryptResidues 2 5 257 sr (bfvMulResidues 2 5 257 3 3 rlkr c1 c2) =
      [1, 3] := by
    decide
  exact ⟨hmul_nz, bfvEncryptResidues_eq sQ a₁ v m₁, bfvTrivialCtResidues_eq (plainLift m₁),
    bfvTensorMulResidues_eq ct₁ ct₂, bfvMulResidues_eq rlk ct₁ ct₂,
    bfvModSwitchResidues_eq ct₁, hdec1, hdec_mul⟩

-- W2: closed concrete evaluations and boundary cases (`d = 0`, `q = 1`, `t = 1`, `t = 0`, `q = 0`,
-- `ℓ = 0`, `b = 0`).
private example :
    bfvEncryptResidues 0 5 257 [] [] [] [] = ([], []) ∧
      bfvTrivialCtResidues 0 5 257 [] = ([], []) ∧
      bfvDecryptResidues 0 5 257 [] ([], []) = [] ∧
      bfvDecryptResidues 2 0 257 [1, 2] ([3, 4], [5, 6]) = [0, 0] ∧
      bfvDecryptResidues 2 1 257 [1, 2] ([3, 4], [5, 6]) = [0, 0] ∧
      bfvDecryptResidues 2 5 1 [0, 0] ([0, 0], [0, 0]) = [0, 0] ∧
      bfvModSwitchResidues 0 65 ([3, 4], [5, 6]) = ([0, 0], [0, 0]) ∧
      bfvModSwitchResidues 257 0 ([3, 4], [5, 6]) = ([0, 0], [0, 0]) ∧
      bfvMulResidues 2 5 257 0 0 [] ([0, 0], [51, 102]) ([0, 0], [51, 102]) =
        ([0, 0], [105, 202]) := by
  decide

end Cslib.Crypto.RLWE.BFV
