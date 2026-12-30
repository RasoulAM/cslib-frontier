/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ConjugateInvariant
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Conjugate-Invariant CKKS

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the deterministic conjugate-invariant CKKS
operations in `CslibFrontier/Crypto/Computational/RLWE/CKKS/ConjugateInvariant.lean` (background:
[KimSong2019], built on [CheonKimKimSong2017]), reusing `encCtResidues`, `ctAddResidues`,
`ctSubResidues`, `ctModSwitchResidues`, `polyDecompResidues`, `ctTensorResidues`,
`keySwitchWithResidues`, `galoisAutomorphResidues`, `scaleResidues`, `Turing.MultiTapeTM.powMod`,
and `Turing.MultiTapeTM.BinaryGcd.modInv`:

1. **Compact projection and direct reuses** (`ciCtResidues`, `ctAddResidues_ciCtResidues`,
   `ctSubResidues_ciCtResidues`, `ctModSwitchResidues_ciCtResidues`): projects `CICiphertext m q`
   directly to `List ℕ × List ℕ` (reusing `encCtResidues`) and proves exact agreement for
   `ciAdd`, `ciSub` (`q ≠ 0`), and `ciRescale` (unconditional for all `m, q, q' : ℕ`) without
   adding wrapper aliases.
2. **Compact packing, lifting, encryption, and gadget decomposition** (`ciPackResidues`,
   `ciToRLWEResidues`, `ciEncryptResidues`, `ciDecompResidues`): realizes `ciPack`, `ciToRLWE`,
   `ciEncrypt`, and `ciDecomp` (reusing `polyDecompResidues`), with exact zero-collapse guards
   (`1 < n → q ≠ 0`, `m ≠ 0 → q ≠ 0`, `q ≠ 0`, and `m ≠ 0 → ℓ ≠ 0 → b ≠ 0 → q ≠ 0`).
3. **Homomorphic operations and standard-to-CI conversion** (`ciMulRescaleResidues`,
   `ciRotateResidues`, `stdToCIResidues`, `stdToCIHalfResidues`): realizes `ciMulRescale`
   (unconditional for all `m, q, q', b, ℓ : ℕ`), `ciRotate` (capping at `min rk.length ℓ` and
   using `powMod (2 * (n * 2)) 5 r`, guarded by `(m ≠ 0 ∨ (ℓ ≠ 0 ∧ b ≠ 0)) → q ≠ 0`), `stdToCI`
   (`m ≠ 0 → q ≠ 0`), and `stdToCIHalf` (using `BinaryGcd.modInv 2 q`, under `Odd q`, the
   invertibility condition for `(2 : ZMod q)⁻¹`).
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   witnesses keeping all moduli `q, q'`, bit-width `b`, rotation shift `r`, keys, ciphertexts, and
   `ℓ` on `ciMulRescaleResidues`/`ciRotateResidues` in binary (`encNat` / `encIntBin`); only the
   compact slot count `n = 2 ^ m` (and `ℓ` on `ciDecompResidues`) uses unary `encUnary`. Includes
   closed non-degenerate `m = 1` evaluations, boundaries, and concrete `≠` guard separations.

## Scope

This module supplies native word-level arithmetic and uniform efficiency certificates for the
deterministic operations of `CKKS.ConjugateInvariant`. Complex-valued canonical embedding,
`ciEncode`, `ciDecode`, and `ciDecrypt` remain outside the computable word layer. No security,
hardness, sampling, noise-bound, or NTT optimization claim is made.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ciCtResidues`: canonical compact residue-list pair `(mask, body)`.
* `Cslib.Crypto.RLWE.CKKS.ciPackResidues`, `Cslib.Crypto.RLWE.CKKS.ciToRLWEResidues`,
  `Cslib.Crypto.RLWE.CKKS.ciEncryptResidues`, `Cslib.Crypto.RLWE.CKKS.ciDecompResidues`:
  native compact packing, lift to standard RLWE, encryption, and base-`2^b` gadget decomposition.
* `Cslib.Crypto.RLWE.CKKS.ciMulRescaleResidues`, `Cslib.Crypto.RLWE.CKKS.ciRotateResidues`,
  `Cslib.Crypto.RLWE.CKKS.stdToCIResidues`, `Cslib.Crypto.RLWE.CKKS.stdToCIHalfResidues`:
  native compact multiplication-relinearization-rescaling, rotation, and standard-to-CI conversion.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ctAddResidues_ciCtResidues`,
  `Cslib.Crypto.RLWE.CKKS.ctSubResidues_ciCtResidues`,
  `Cslib.Crypto.RLWE.CKKS.ctModSwitchResidues_ciCtResidues`: direct reuse agreements for `ciAdd`,
  `ciSub`, and `ciRescale`.
* `Cslib.Crypto.RLWE.CKKS.ciPackResidues_eq`, `Cslib.Crypto.RLWE.CKKS.ciToRLWEResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ciEncryptResidues_eq`, `Cslib.Crypto.RLWE.CKKS.ciDecompResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescaleResidues_zero_q`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescaleResidues_eq`, `Cslib.Crypto.RLWE.CKKS.ciRotateResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.stdToCIResidues_eq`, `Cslib.Crypto.RLWE.CKKS.stdToCIHalfResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ciToRLWE_zero`, `Cslib.Crypto.RLWE.CKKS.ciPackResidues_zero_q0`,
  `Cslib.Crypto.RLWE.CKKS.ciRotateResidues_zero_q0`, `Cslib.Crypto.RLWE.CKKS.ciRotate_zero_spec`,
  `Cslib.Crypto.RLWE.CKKS.ciMulRescale_eq_zero_of_le_one`: exact algebraic agreement theorems,
  zero-input collapse lemmas, and `Odd q` guards.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciPackResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciToRLWEResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciEncryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciDecompResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciMulRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ciRotateResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_stdToCIResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_stdToCIHalfResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine certificates.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [D. Kim and Y. Song, *Approximate Homomorphic Encryption over the Conjugate-Invariant
  Ring*][KimSong2019], ICISC 2018, LNCS 11396, pp. 85–102, Springer, 2019.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Compact Projection and Native Operations -/

/-- Canonical compact residue-list pair `(mask, body)` of a `CICiphertext m q`, encoded via
`RLWE.encCtResidues`. -/
@[expose] def ciCtResidues {m q : ℕ} (ct : CICiphertext m q) : List ℕ × List ℕ :=
  (polyResidues ct.mask, polyResidues ct.body)

/-- Native compact packing of `n` residues into a length-`n * 2` conjugate-invariant residue list
modulo `q` (`i < n ↦ c_i`, `i = n ↦ 0`, `n < i < n * 2 ↦ -c_{n * 2 - i}` mod `q`). -/
@[expose] def ciPackResidues (n q : ℕ) (c : List ℕ) : List ℕ :=
  (List.range (n * 2)).map fun i =>
    if i < n then c.getD i 0 % q
    else if i = n then 0
    else (q - c.getD (n * 2 - i) 0 % q) % q

/-- Native zero-noise lift of a compact residue pair `(mask, body)` to a length-`n * 2`
conjugate-invariant RLWE ciphertext residue pair via `ciPackResidues`. -/
@[expose] def ciToRLWEResidues (n q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (ciPackResidues n q ct.1, ciPackResidues n q ct.2)

/-- Native compact conjugate-invariant CKKS encryption realizing `CKKS.ciEncrypt`: packs `s` and
`a` to length `n * 2`, computes `aP * sP + msg + e` modulo `q` via `negacyclicMulResidues`, and
returns `(padResidues n q a, body)` truncated to `n` entries. -/
@[expose] def ciEncryptResidues (n q : ℕ) (s : List ℤ) (a : List ℕ) (msg e : List ℤ) :
    List ℕ × List ℕ :=
  let sQ := (List.range n).map fun i => (s.getD i 0 % (q : ℤ)).toNat
  let asProd := negacyclicMulResidues (n * 2) q
    (ciPackResidues n q a) (ciPackResidues n q sQ)
  let body := (List.range n).map fun i =>
    (((asProd.getD i 0 : ℤ) + msg.getD i 0 + e.getD i 0) % (q : ℤ)).toNat
  (padResidues n q a, body)

/-- Native compact base-`2^b` gadget decomposition realizing
`fun j => castPoly (ciDecomp b ℓ c j)` by mapping `ciPackResidues n q` over
`polyDecompResidues n q b ℓ c`. -/
@[expose] def ciDecompResidues (n q b ℓ : ℕ) (c : List ℕ) : List (List ℕ) :=
  (polyDecompResidues n q b ℓ c).map (ciPackResidues n q)

/-- Native compact multiplication, relinearization via `ciDecompResidues` and
`keySwitchWithResidues`, and rescaling from `q` to `q'`, realizing `CKKS.ciMulRescale`. Caps the
gadget decomposition length at `min rlk.length ℓ` so `ℓ` stays binary (`encNat`). -/
@[expose] def ciMulRescaleResidues (n q q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let (c0, c1, c2) :=
    ctTensorResidues (n * 2) q (ciToRLWEResidues n q ct₁) (ciToRLWEResidues n q ct₂)
  let u := ciDecompResidues n q b (min rlk.length ℓ) (c2.take n)
  let negC1 := subResidues q (List.replicate (n * 2) 0) (padResidues (n * 2) q c1)
  let ks := keySwitchWithResidues (n * 2) q u rlk (c2, List.replicate (n * 2) 0)
  let rel := ctSubResidues q (negC1, padResidues (n * 2) q c0) ks
  ctModSwitchResidues q q' (rel.1.take n, rel.2.take n)

/-- Native compact real-slot rotation realizing `CKKS.ciRotate`: applies
`τ_{5 ^ r mod 2 * (n * 2)}` via `galoisAutomorphResidues`, decomposes the rotated mask via
`ciDecompResidues` (capping at `min rk.length ℓ`), and key-switches via `keySwitchWithResidues`. -/
@[expose] def ciRotateResidues (n q b ℓ r : ℕ) (rk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let d := n * 2
  let k := powMod (2 * d) 5 r
  let ctR := ciToRLWEResidues n q ct
  let aut := (galoisAutomorphResidues d q k ctR.1, galoisAutomorphResidues d q k ctR.2)
  let u := ciDecompResidues n q b (min rk.length ℓ) (aut.1.take n)
  let sw := keySwitchWithResidues d q u rk aut
  (sw.1.take n, sw.2.take n)

/-- Native zero-noise conversion from a standard length-`n * 2` RLWE ciphertext to a compact
length-`n` conjugate-invariant residue pair, realizing `CKKS.stdToCI`. -/
@[expose] def stdToCIResidues (n q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let d := n * 2
  let k := 2 * d - 1
  let sym := ctAddResidues q ct
    (galoisAutomorphResidues d q k ct.1, galoisAutomorphResidues d q k ct.2)
  (sym.1.take n, sym.2.take n)

/-- Native halved conversion multiplying `stdToCIResidues` by `BinaryGcd.modInv 2 q` modulo `q`,
realizing `CKKS.stdToCIHalf` under `Odd q` (including `q = 1`, the invertibility condition for
`(2 : ZMod q)⁻¹`). -/
@[expose] def stdToCIHalfResidues (n q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ci := stdToCIResidues n q ct
  let inv2 := BinaryGcd.modInv 2 q
  (scaleResidues q inv2 ci.1, scaleResidues q inv2 ci.2)

/-! ### 2. Exact Semantic Equivalences -/

private theorem polyResidues_ciUnpack {m q : ℕ} (p : Negacyclic (ZMod q) (2 ^ (m + 1))) :
    polyResidues (ciUnpack (2 ^ m) p) = (polyResidues p.coeffs).take (2 ^ m) :=
  List.ext_getElem (by simp [polyResidues, pow_succ]) fun i hi _ => by
    have hid : i < 2 ^ m := by simpa [polyResidues] using hi
    have hg : ciUnpack (2 ^ m) p ⟨i, hid⟩ =
        p.coeffs ⟨i, by
          rw [pow_succ]
          omega⟩ :=
      Vector.getElem_ofFn hid
    simp only [polyResidues, List.getElem_ofFn, List.getElem_take, hg]

/-- Direct reuse agreement: `RLWE.ctAddResidues` realizes `CKKS.ciAdd` for every `q ≠ 0`. -/
theorem ctAddResidues_ciCtResidues {m q : ℕ} (hq : q ≠ 0) (ct₁ ct₂ : CICiphertext m q) :
    ctAddResidues q (ciCtResidues ct₁) (ciCtResidues ct₂) = ciCtResidues (ciAdd ct₁ ct₂) := by
  have : NeZero q := ⟨hq⟩
  have hm : (ciAdd ct₁ ct₂).mask = ct₁.mask + ct₂.mask := funext fun i => Vector.getElem_ofFn i.isLt
  have hb : (ciAdd ct₁ ct₂).body = ct₁.body + ct₂.body := funext fun i => Vector.getElem_ofFn i.isLt
  simp only [ctAddResidues, ciCtResidues, hm, hb, addResidues_polyResidues]

/-- Direct reuse agreement: `RLWE.ctSubResidues` realizes `CKKS.ciSub` for every `q ≠ 0`. -/
theorem ctSubResidues_ciCtResidues {m q : ℕ} (hq : q ≠ 0) (ct₁ ct₂ : CICiphertext m q) :
    ctSubResidues q (ciCtResidues ct₁) (ciCtResidues ct₂) = ciCtResidues (ciSub ct₁ ct₂) := by
  have : NeZero q := ⟨hq⟩
  have hm : (ciSub ct₁ ct₂).mask = ct₁.mask - ct₂.mask := funext fun i => Vector.getElem_ofFn i.isLt
  have hb : (ciSub ct₁ ct₂).body = ct₁.body - ct₂.body := funext fun i => Vector.getElem_ofFn i.isLt
  simp only [ctSubResidues, ciCtResidues, hm, hb, subResidues_polyResidues]

/-- Direct reuse agreement: `RLWE.ctModSwitchResidues` realizes `CKKS.ciRescale` unconditionally
for all `m, q, q' : ℕ` (including `q = 0` and `q' = 0`). -/
theorem ctModSwitchResidues_ciCtResidues {m q q' : ℕ} (ct : CICiphertext m q) :
    ctModSwitchResidues q q' (ciCtResidues ct) = ciCtResidues (ciRescale q q' ct) := by
  have hmap (f : Fin (2 ^ m) → ZMod q) :
      (polyResidues f).map (fun r : ℕ => ZMod.modulusSwitchResidue q q' (r : ℤ)) =
        polyResidues (Vector.ofFn fun i => ZMod.modulusSwitch q' (f i)).get := by
    rw [polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      have hg : (Vector.ofFn fun j => ZMod.modulusSwitch q' (f j)).get i =
          ZMod.modulusSwitch q' (f i) := Vector.getElem_ofFn i.isLt
      simpa only [Function.comp_apply, hg] using
        Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q q' (f i)
  exact Prod.ext (hmap ct.mask) (hmap ct.body)

/-- `ciPackResidues` computes `polyResidues (ciPack n c).coeffs` for all `n, q : ℕ` with
`1 < n → q ≠ 0` (holding unconditionally for `n ≤ 1`, including `q = 0`). -/
theorem ciPackResidues_eq {n q : ℕ} (hq : 1 < n → q ≠ 0) (c : Fin n → ZMod q) :
    ciPackResidues n q (polyResidues c) = polyResidues (ciPack n c).coeffs := by
  refine List.ext_getElem (by simp [ciPackResidues, polyResidues]) fun i hi _ => ?_
  have hil : i < n * 2 := by simpa [ciPackResidues] using hi
  simp only [ciPackResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, ciPack_coeffs]
  split_ifs with h1 h2
  · rw [List.getD_ofFn_of_lt (fun j => (c j).val) h1 0]
    cases q with
    | zero => exact Nat.mod_zero _
    | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  · simp
  · have hq0 : q ≠ 0 := hq (by omega)
    have : NeZero q := ⟨hq0⟩
    have hlt : n * 2 - i < n := by omega
    rw [List.getD_ofFn_of_lt (fun j => (c j).val) hlt 0, Nat.mod_eq_of_lt (ZMod.val_lt _),
      ZMod.neg_val']

/-- `ciToRLWEResidues` computes `ctResidues (ciToRLWE ct)` for all `m, q : ℕ` with `m ≠ 0 → q ≠ 0`
(holding unconditionally at `m = 0`, including `q = 0`). -/
theorem ciToRLWEResidues_eq {m q : ℕ} (hq : m ≠ 0 → q ≠ 0) (ct : CICiphertext m q) :
    ciToRLWEResidues (2 ^ m) q (ciCtResidues ct) = ctResidues (ciToRLWE ct) := by
  have hq' : 1 < 2 ^ m → q ≠ 0 := fun h => hq fun hm => by simp [hm] at h
  exact Prod.ext (ciPackResidues_eq hq' ct.mask) (ciPackResidues_eq hq' ct.body)

private theorem castPoly_ciPack {n q : ℕ} (s : Fin n → ℤ) :
    castPoly (d := n * 2) (q := q) (ciPack n s) = ciPack n (fun i => (s i : ZMod q)) := by
  apply Negacyclic.ext
  funext i
  simp only [castPoly, coeffs_mapPoly, ciPack_coeffs, Int.coe_castRingHom]
  split_ifs <;> simp

/-- `ciEncryptResidues` computes `ciCtResidues (ciEncrypt s a msg e)` for all `m, q : ℕ` with
`q ≠ 0`. -/
theorem ciEncryptResidues_eq {m q : ℕ} (hq : q ≠ 0)
    (s : Fin (2 ^ m) → ℤ) (a : Fin (2 ^ m) → ZMod q)
    (msg e : Negacyclic ℤ (2 ^ (m + 1))) :
    ciEncryptResidues (2 ^ m) q (List.ofFn s) (polyResidues a)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      ciCtResidues (ciEncrypt s a msg e) := by
  have : NeZero q := ⟨hq⟩
  let aP : Negacyclic (ZMod q) (2 ^ m * 2) := ciPack (2 ^ m) a
  let sP : Negacyclic (ZMod q) (2 ^ m * 2) := castPoly (d := 2 ^ m * 2) (ciPack (2 ^ m) s)
  have hsQ : (List.range (2 ^ m)).map
      (fun i => ((List.ofFn s).getD i 0 % (q : ℤ)).toNat) =
      polyResidues (fun i : Fin (2 ^ m) => (s i : ZMod q)) :=
    List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
      have hid : i < 2 ^ m := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
        List.getD_ofFn_of_lt s hid 0, ← ZMod.val_intCast, Int.toNat_natCast]
  have hsPack : ciPack (2 ^ m) (fun i => (s i : ZMod q)) = sP := (castPoly_ciPack s).symm
  have hmul : negacyclicMulResidues (2 ^ m * 2) q
      (ciPackResidues (2 ^ m) q (polyResidues a))
      (ciPackResidues (2 ^ m) q (polyResidues (fun i : Fin (2 ^ m) => (s i : ZMod q)))) =
      polyResidues (aP * sP).coeffs := by
    rw [ciPackResidues_eq (fun _ => hq), ciPackResidues_eq (fun _ => hq), hsPack]
    refine (negacyclicMulResidues_ofFn (NeZero.pos q) aP.coeffs sP.coeffs).trans ?_
    exact congrArg polyResidues (Negacyclic.coeffs_mul aP sP).symm
  dsimp only [ciEncryptResidues, ciCtResidues, ciEncrypt]
  refine Prod.ext ?_ ?_
  · exact List.ext_getElem (by simp [padResidues, polyResidues]) fun i hi _ => by
      have hid : i < 2 ^ m := by simpa [padResidues] using hi
      simp only [padResidues, polyResidues, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, List.getD_ofFn_of_lt _ hid 0, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · rw [hsQ, hmul]
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have hid : i < 2 ^ m := by simpa using hi
    have hi2 : i < 2 ^ m * 2 := by omega
    have hi2' : i < 2 ^ (m + 1) := by
      rw [pow_succ]
      omega
    simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn]
    rw [List.getD_ofFn_of_lt _ hi2 0, List.getD_ofFn_of_lt msg.coeffs hi2' 0,
      List.getD_ofFn_of_lt e.coeffs hi2' 0, ← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    let me : Negacyclic (ZMod q) (2 ^ m * 2) := castPoly (q := q) (msg + e)
    have hu : ciUnpack (2 ^ m) (aP * sP + me) ⟨i, hid⟩ =
        (aP * sP + me).coeffs ⟨i, hi2⟩ :=
      Vector.getElem_ofFn hid
    change (((((aP * sP).coeffs ⟨i, hi2⟩).val : ℤ) + msg.coeffs ⟨i, hi2'⟩ +
      e.coeffs ⟨i, hi2'⟩ : ℤ) : ZMod q) = ciUnpack (2 ^ m) (aP * sP + me) ⟨i, hid⟩
    rw [hu, Negacyclic.coeffs_add, Pi.add_apply]
    change (((((aP * sP).coeffs ⟨i, hi2⟩).val : ℤ) + msg.coeffs ⟨i, hi2'⟩ +
      e.coeffs ⟨i, hi2'⟩ : ℤ) : ZMod q) = (aP * sP).coeffs ⟨i, hi2⟩ +
        (castPoly (q := q) (msg + e)).coeffs ⟨i, hi2'⟩
    simp only [castPoly, coeffs_mapPoly, Negacyclic.coeffs_add, Pi.add_apply,
      Int.coe_castRingHom, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_assoc]

/-- `ciDecompResidues` computes
`polyVecResidues fun j => (castPoly (q := q) (ciDecomp b ℓ c j)).coeffs` for all `m, q, b, ℓ : ℕ`
with `m ≠ 0 → ℓ ≠ 0 → b ≠ 0 → q ≠ 0`. -/
theorem ciDecompResidues_eq {m q : ℕ} (b ℓ : ℕ) (hq : m ≠ 0 → ℓ ≠ 0 → b ≠ 0 → q ≠ 0)
    (c : Fin (2 ^ m) → ZMod q) :
    ciDecompResidues (2 ^ m) q b ℓ (polyResidues c) =
      polyVecResidues fun j => (castPoly (q := q) (ciDecomp b ℓ c j)).coeffs := by
  have hd := polyDecompResidues_eq (d := 2 ^ m) (q := q) b ℓ (Negacyclic.ofCoeffs c)
  rw [ciDecompResidues, hd, polyVecResidues, polyVecResidues, List.map_ofFn]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa using hj
  simp only [List.getElem_ofFn, Function.comp_apply, ciDecomp_apply]
  have hcast : (castPoly (d := 2 ^ m * 2) (q := q) (ciPack (2 ^ m) fun i : Fin (2 ^ m) =>
      ((((c i).val / 2 ^ (j * b)) % 2 ^ b : ℕ) : ℤ))).coeffs =
      (ciPack (2 ^ m) fun i : Fin (2 ^ m) =>
        ((((c i).val / 2 ^ (j * b)) % 2 ^ b : ℕ) : ZMod q)).coeffs := by
    funext i
    simp only [castPoly, coeffs_mapPoly, ciPack_coeffs, Int.coe_castRingHom]
    split_ifs <;> simp <;> norm_cast
  have hdecomp : (castPoly (q := q) (polyDecomp b ℓ (Negacyclic.ofCoeffs c) ⟨j, hjℓ⟩)).coeffs =
      fun i : Fin (2 ^ m) => ((((c i).val / 2 ^ (j * b)) % 2 ^ b : ℕ) : ZMod q) := by
    funext i
    simp only [castPoly, coeffs_mapPoly, coeffs_polyDecomp, Int.coe_castRingHom]
    norm_cast
  rw [hdecomp]
  change ciPackResidues (2 ^ m) q _ = polyResidues (castPoly (d := 2 ^ m * 2) _).coeffs
  rw [hcast]
  by_cases hzero : m = 0 ∨ b = 0
  · refine List.ext_getElem (by simp [ciPackResidues, polyResidues]) fun i hi _ => ?_
    have hil : i < 2 ^ m * 2 := by simpa [ciPackResidues] using hi
    simp only [ciPackResidues, polyResidues, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, ciPack_coeffs]
    rcases hzero with rfl | rfl
    · split_ifs with h1 h2
      · rw [List.getD_ofFn_of_lt _ h1 0]
        cases q with
        | zero => exact Nat.mod_zero _
        | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
      · simp
      · omega
    · split_ifs with h1 h2
      · rw [List.getD_ofFn_of_lt _ h1 0]
        simp
      · simp
      · have hlt : 2 ^ m * 2 - i < 2 ^ m := by omega
        rw [List.getD_ofFn_of_lt _ hlt 0]
        simp [Nat.mod_one]
  · push Not at hzero
    exact ciPackResidues_eq (fun _ => hq hzero.1 (by omega) hzero.2) _

private theorem ciDecompResidues_eq_of_length {m q ℓ : ℕ} (b : ℕ)
    (hq : q ≠ 0) (c : Fin (2 ^ m) → ZMod q) :
    ciDecompResidues (2 ^ m) q b ℓ (polyResidues c) =
      polyVecResidues fun j => (castPoly (q := q) (ciDecomp b ℓ c j)).coeffs :=
  ciDecompResidues_eq b ℓ (fun _ _ _ => hq) c

/-- `ciMulRescaleResidues` collapses to `(List.replicate n 0, List.replicate n 0)` at `q = 0`
for all `n, q', b, ℓ : ℕ` and arbitrary residue-list inputs. -/
theorem ciMulRescaleResidues_zero_q (n q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) :
    ciMulRescaleResidues n 0 q' b ℓ rlk ct₁ ct₂ =
      (List.replicate n 0, List.replicate n 0) := by
  have hzero (l : List ℕ) :
      l.map (fun r : ℕ => ZMod.modulusSwitchResidue 0 q' (r : ℤ)) =
        List.replicate l.length 0 :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [ZMod.modulusSwitchResidue]
  have hsub_len (l₁ l₂ : List ℕ) (hl₁ : l₁.length = n * 2) (hl₂ : l₂.length = n * 2) :
      (subResidues 0 l₁ l₂).length = n * 2 := by
    simp [subResidues, hl₁, hl₂]
  have hlen (l₁ l₂ : List ℕ) (hl₁ : l₁.length = n * 2) (hl₂ : l₂.length = n * 2) :
      ((subResidues 0 l₁ l₂).take n).length = n := by
    simp [subResidues, hl₁, hl₂]
    omega
  dsimp only [ciMulRescaleResidues, ctModSwitchResidues, ctSubResidues, keySwitchWithResidues]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [hzero, hlen _ _ (hsub_len _ _ (by simp) (by simp [padResidues]))
        (hsub_len _ _ (by simp) (by simp [negacyclicInnerResidues]))]
  · dsimp only
    rw [hzero, hlen _ _ (by simp [padResidues])
        (hsub_len _ _ (by simp [padResidues]) (by simp [negacyclicInnerResidues]))]

private theorem ciMulRescaleResidues_eq_zero {m q' ℓ : ℕ} (b : ℕ)
    (rlk : KeySwitchKey (2 ^ (m + 1)) 0 ℓ) (ct₁ ct₂ : CICiphertext m 0) :
    ciMulRescaleResidues (2 ^ m) 0 q' b ℓ (kskResidues rlk)
        (ciCtResidues ct₁) (ciCtResidues ct₂) =
      ciCtResidues (ciMulRescale 0 q' b ℓ rlk ct₁ ct₂) := by
  have hres_zero (f : Fin (2 ^ m) → ZMod 0) :
      polyResidues (Vector.ofFn fun i => ZMod.modulusSwitch q' (f i)).get =
        List.replicate (2 ^ m) 0 :=
    List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
      have hid : i < 2 ^ m := by simpa [polyResidues] using hi
      simp only [polyResidues, List.getElem_ofFn, List.getElem_replicate,
        ZMod.modulusSwitch, CharP.cast_eq_zero, div_zero, zero_mul, round_zero, Int.cast_zero]
      have hg0 : (Vector.ofFn fun _ : Fin (2 ^ m) => (0 : ZMod q')).get ⟨i, hid⟩ = 0 :=
        Vector.getElem_ofFn hid
      exact (congrArg ZMod.val hg0).trans ZMod.val_zero
  rw [ciMulRescaleResidues_zero_q]
  exact Prod.ext (hres_zero _).symm (hres_zero _).symm

/-- `ciMulRescaleResidues` computes `ciCtResidues (ciMulRescale q q' b ℓ rlk ct₁ ct₂)`
unconditionally for all `m, q, q', b, ℓ : ℕ` (including `q = 0` and `q' = 0`). -/
theorem ciMulRescaleResidues_eq {m q q' ℓ : ℕ} (b : ℕ)
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (ct₁ ct₂ : CICiphertext m q) :
    ciMulRescaleResidues (2 ^ m) q q' b ℓ (kskResidues rlk)
        (ciCtResidues ct₁) (ciCtResidues ct₂) =
      ciCtResidues (ciMulRescale q q' b ℓ rlk ct₁ ct₂) := by
  by_cases hq : q = 0
  · subst hq
    exact ciMulRescaleResidues_eq_zero b rlk ct₁ ct₂
  · have : NeZero q := ⟨hq⟩
    let t := tensorMul (ciToRLWE ct₁) (ciToRLWE ct₂)
    let u := ciDecomp b ℓ (ciUnpack (2 ^ m) t.c2)
    have hks := keySwitchWithResidues_eq u rlk ⟨t.c2, 0⟩
    simp only [ctResidues, Negacyclic.coeffs_zero, polyResidues_zero] at hks
    dsimp only [ciMulRescaleResidues]
    rw [ciToRLWEResidues_eq (fun _ => hq), ciToRLWEResidues_eq (fun _ => hq),
      show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm,
      ctTensorResidues_eq, quadCtResidues, show (kskResidues rlk).length = ℓ by simp [kskResidues],
      Nat.min_self]
    dsimp only
    rw [show (polyResidues (tensorMul (ciToRLWE ct₁) (ciToRLWE ct₂)).c2.coeffs).take (2 ^ m) =
        polyResidues (ciUnpack (2 ^ m) t.c2) from (polyResidues_ciUnpack t.c2).symm,
      ciDecompResidues_eq_of_length b hq,
      padResidues_polyResidues, negResidues_polyResidues, ← Negacyclic.coeffs_neg,
      padResidues_polyResidues, hks,
      show (polyResidues (-t.c1).coeffs, polyResidues t.c0.coeffs) =
        ctResidues ⟨-t.c1, t.c0⟩ from rfl,
      show (polyResidues (keySwitchWith rlk u { mask := t.c2, body := 0 }).mask.coeffs,
        polyResidues (keySwitchWith rlk u { mask := t.c2, body := 0 }).body.coeffs) =
        ctResidues (keySwitchWith rlk u { mask := t.c2, body := 0 }) from rfl,
      ctSubResidues_eq, ctResidues]
    dsimp only
    rw [← polyResidues_ciUnpack, ← polyResidues_ciUnpack]
    let r : Ciphertext (2 ^ (m + 1)) q :=
      { mask := -t.c1, body := t.c0 } - keySwitchWith rlk u { mask := t.c2, body := 0 }
    exact (ctModSwitchResidues_ciCtResidues
      ⟨ciUnpack (2 ^ m) r.mask, ciUnpack (2 ^ m) r.body⟩).trans
      (by
        dsimp only [ciMulRescale]
        rw [materializeCiphertext_eq,
          show (Vector.ofFn (ciDecomp b ℓ (ciUnpack (2 ^ m) t.c2))).get =
            u from funext fun j => Vector.getElem_ofFn j.isLt]
        rfl)

private theorem ciRotate_zero_eq {ℓ : ℕ} (b r : ℕ) (hlb : ℓ = 0 ∨ b = 0)
    (hpow : powMod (2 * (2 ^ 0 * 2)) 5 r = 1)
    (rk : KeySwitchKey (2 ^ (0 + 1)) 0 ℓ) (ct : CICiphertext 0 0) :
    ciRotate b ℓ r rk ct = ⟨0, ct.body⟩ := by
  let u := (Vector.ofFn (ciDecomp (m := 0) (q := 0) b ℓ (ciUnpack (2 ^ 0) (ciToRLWE ct).mask))).get
  have hk1 : Nat.powMod 5 r (2 * 2 ^ 1) = 1 :=
    (Nat.powMod_def 5 r (2 * 2 ^ 1)).trans ((powMod_of_ne_zero (by decide) 5 r).symm.trans hpow)
  have haut : (ciToRLWE ct).mapAut (Nat.powMod 5 r (2 * 2 ^ 1)) (odd_powMod_five 1 r) =
      ciToRLWE ct := by
    apply Ciphertext.ext <;>
      exact (galoisAutomorph_congr _ odd_one (by rw [hk1]) _).trans (galoisAutomorph_one _)
  have hsum0 (f : Fin ℓ → Negacyclic (ZMod 0) 2) :
      (∑ j : Fin ℓ, castPoly (q := 0) (u j) * f j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rcases hlb with rfl | rfl
      · exact Fin.elim0 j
      · have hu : u j = 0 := (Vector.getElem_ofFn j.isLt).trans <| by
          ext i
          simp [ciDecomp_apply, ciPack_coeffs]
        simp [hu, castPoly]
  dsimp only [ciRotate]
  rw [haut, materializeCiphertext_eq]
  dsimp only [keySwitchWith]
  rw [hsum0, hsum0, neg_zero, sub_zero]
  apply CICiphertext.ext <;> funext i <;>
    simp [ciUnpack_apply, ciToRLWE, ciPack_coeffs, Fin.eq_zero i]

private theorem ciRotateResidues_eq_zero {m ℓ : ℕ} (b r : ℕ)
    (hm0 : m = 0) (hlb : ℓ = 0 ∨ b = 0)
    (rk : KeySwitchKey (2 ^ (m + 1)) 0 ℓ) (ct : CICiphertext m 0) :
    ciRotateResidues (2 ^ m) 0 b ℓ r (kskResidues rk) (ciCtResidues ct) =
      ciCtResidues (ciRotate b ℓ r rk ct) := by
  subst hm0
  have hpow : powMod (2 * (2 ^ 0 * 2)) 5 r = 1 := by
    rw [powMod_of_ne_zero (by decide)]
    induction r <;> simp_all [pow_succ, Nat.mul_mod]
  have hgal1 (p : Fin 2 → ZMod 0) :
      galoisAutomorphResidues 2 0 1 (polyResidues p) = polyResidues p :=
    List.ext_getElem (by simp [galoisAutomorphResidues, polyResidues]) fun i hi _ => by
      have : i < 2 := by simpa [galoisAutomorphResidues] using hi
      interval_cases i <;> simp [galoisAutomorphResidues, polyResidues, List.range_succ]
  have hinner0 (u : List (List ℕ)) (hu : ∀ l ∈ u, l = [0, 0]) (vs : List (List ℕ)) :
      negacyclicInnerResidues 2 0 u vs = [0, 0] := by
    have hprod : (u.zip vs).map (fun x => negacyclicMulResidues 2 0 x.1 x.2) =
        List.replicate (min u.length vs.length) [0, 0] :=
      List.ext_getElem (by simp) fun i hi _ => by
        have hmem : u[i]'(lt_of_lt_of_le (by simpa using hi) (min_le_left _ _)) ∈ u :=
          List.getElem_mem _
        simp [hu _ hmem, negacyclicMulResidues, mulZJet, ForMathlib.Polynomial.CoeffList.mulJet,
          ForMathlib.Polynomial.CoeffList.cauchyCoeff, List.range_succ]
    simp [negacyclicInnerResidues, hprod, List.range_succ]
  have hu0 : ∀ l ∈ ciDecompResidues (2 ^ 0) 0 b (min (kskResidues rk).length ℓ)
      ((polyResidues (ciPack (2 ^ 0) ct.mask).coeffs).take (2 ^ 0)), l = [0, 0] := by
    intro l hl
    rcases hlb with rfl | rfl
    · simp [ciDecompResidues, polyDecompResidues] at hl
    · rcases List.mem_map.mp hl with ⟨_, h, rfl⟩
      rcases List.mem_map.mp h with ⟨_, _, rfl⟩
      simp [ciPackResidues, List.range_succ, Nat.mod_one]
  rw [ciRotateResidues]
  dsimp only
  rw [hpow, ciToRLWEResidues_eq (fun h => absurd rfl h)]
  dsimp only [ctResidues]
  rw [show 2 ^ 0 * 2 = 2 from rfl, hgal1, hgal1, keySwitchWithResidues]
  dsimp only [ciToRLWE]
  rw [hinner0 _ hu0, hinner0 _ hu0, padResidues_polyResidues, ciRotate_zero_eq b r hlb hpow rk ct]
  simp only [pow_zero, List.reduceReplicate, Nat.reduceAdd, Nat.reducePow, Nat.pow_zero,
    subResidues, ciCtResidues, polyResidues, ciPack_coeffs, List.ofFn_succ, List.ofFn_zero,
    List.zip_cons_cons, List.map_cons, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Fin.cast_zero]
  refine Prod.ext rfl ?_
  dsimp only [List.take]
  simp only [Nat.cast_zero, Int.sub_zero, Int.emod_zero, Int.toNat_natCast]
  rfl

/-- `ciRotateResidues` computes `ciCtResidues (ciRotate b ℓ r rk ct)` for all `m, q, b, ℓ, r : ℕ`
with `(m ≠ 0 ∨ (ℓ ≠ 0 ∧ b ≠ 0)) → q ≠ 0`. -/
theorem ciRotateResidues_eq {m q ℓ : ℕ} (b r : ℕ)
    (hq : (m ≠ 0 ∨ (ℓ ≠ 0 ∧ b ≠ 0)) → q ≠ 0)
    (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (ct : CICiphertext m q) :
    ciRotateResidues (2 ^ m) q b ℓ r (kskResidues rk) (ciCtResidues ct) =
      ciCtResidues (ciRotate b ℓ r rk ct) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact ciRotateResidues_eq_zero b r
      (by
        by_contra hm
        exact hq (Or.inl hm) rfl)
      (by
        by_contra h
        push Not at h
        exact hq (Or.inr h) rfl) rk ct
  · have : NeZero q := ⟨hq0⟩
    have hpow : powMod (2 * 2 ^ (m + 1)) 5 r = Nat.powMod 5 r (2 * 2 ^ (m + 1)) :=
      (powMod_of_ne_zero (Nat.mul_ne_zero two_ne_zero (pow_ne_zero (m + 1) two_ne_zero)) 5 r).trans
        (Nat.powMod_def 5 r (2 * 2 ^ (m + 1))).symm
    let aut := (ciToRLWE ct).mapAut (Nat.powMod 5 r (2 * 2 ^ (m + 1))) (odd_powMod_five (m + 1) r)
    let u := ciDecomp b ℓ (ciUnpack (2 ^ m) aut.mask)
    rw [ciRotateResidues]
    dsimp only
    rw [ciToRLWEResidues_eq (fun _ => hq0), ctResidues,
      show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm, hpow,
      galoisAutomorphResidues_polyResidues _ (odd_powMod_five (m + 1) r),
      galoisAutomorphResidues_polyResidues _ (odd_powMod_five (m + 1) r),
      show (polyResidues (galoisAutomorph _ _ _).coeffs,
        polyResidues (galoisAutomorph _ _ _).coeffs) = ctResidues aut from rfl,
      show (kskResidues rk).length = ℓ by simp [kskResidues], Nat.min_self,
      show (polyResidues (galoisAutomorph _ _ (ciToRLWE ct).mask).coeffs).take (2 ^ m) =
        polyResidues (ciUnpack (2 ^ m) aut.mask) from (polyResidues_ciUnpack aut.mask).symm,
      ciDecompResidues_eq_of_length b hq0, keySwitchWithResidues_eq u rk aut, ctResidues]
    dsimp only
    rw [← polyResidues_ciUnpack, ← polyResidues_ciUnpack]
    dsimp only [ciRotate, ciCtResidues]
    rw [materializeCiphertext_eq, show (Vector.ofFn (ciDecomp b ℓ (ciUnpack (2 ^ m) aut.mask))).get
      = u from funext fun j => Vector.getElem_ofFn j.isLt]

/-- `stdToCIResidues` computes `ciCtResidues (stdToCI ct)` for all `m, q : ℕ` with `m ≠ 0 → q ≠ 0`
(holding unconditionally at `m = 0`, including `q = 0`). -/
theorem stdToCIResidues_eq {m q : ℕ} (hq : m ≠ 0 → q ≠ 0) (ct : Ciphertext (2 ^ (m + 1)) q) :
    stdToCIResidues (2 ^ m) q (ctResidues ct) = ciCtResidues (stdToCI ct) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hm0 : m = 0 := by
      by_contra hm
      exact hq hm rfl
    subst hm0
    have hcomp (p : Negacyclic (ZMod 0) 2) :
        ((addResidues 0 (polyResidues p.coeffs)
            (galoisAutomorphResidues 2 0 3 (polyResidues p.coeffs))).take 1) =
          polyResidues
            (ciUnpack 1 (p + galoisAutomorph 3 (odd_two_mul_sub_one (d := 2) (by decide)) p)) := by
      have h0 := coeffs_galoisAutomorph_eq_sum 3 (odd_two_mul_sub_one (d := 2) (by decide)) p
        ⟨0, by decide⟩
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.zero_mod,
        Nat.zero_div, ↓reduceIte, pow_zero, one_mul] at h0
      simp only [addResidues, galoisAutomorphResidues, polyResidues,
        show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
        List.zip_cons_cons, List.take_succ_cons, List.take_zero,
        List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.mod_zero, ciUnpack_apply, Negacyclic.coeffs_add, Pi.add_apply,
        Nat.zero_mul, Nat.zero_mod, Nat.zero_div, Nat.one_mul, ↓reduceIte,
        show (3 : ℕ) % 2 = 1 by decide, show (0 : ℕ) = 1 ↔ False by decide,
        show (1 : ℕ) = 0 ↔ False by decide, Nat.zero_add, List.getD_cons_zero]
      have h0' : ((galoisAutomorph 3 (odd_two_mul_sub_one (d := 2) (by decide)) p).coeffs 0) =
          p.coeffs 0 := by
        simpa using h0
      rw [show (⟨↑(0 : Fin 1), _⟩ : Fin 2) = 0 from rfl, h0']
      change (p.coeffs 0).natAbs + (p.coeffs 0).natAbs = (p.coeffs 0 + p.coeffs 0).natAbs
      omega
    rw [stdToCIResidues, stdToCI, materializeCiphertext_eq]
    exact Prod.ext (hcomp ct.mask) (hcomp ct.body)
  · have : NeZero q := ⟨hq0⟩
    have hd : 2 ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
    rw [stdToCIResidues]
    dsimp only [ctResidues]
    rw [show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm,
      galoisAutomorphResidues_polyResidues _ (odd_two_mul_sub_one hd),
      galoisAutomorphResidues_polyResidues _ (odd_two_mul_sub_one hd),
      show (polyResidues ct.mask.coeffs, polyResidues ct.body.coeffs) = ctResidues ct from rfl,
      show (polyResidues (galoisAutomorph _ _ _).coeffs,
        polyResidues (galoisAutomorph _ _ _).coeffs) =
        ctResidues (ct.mapAut (2 * 2 ^ (m + 1) - 1) (odd_two_mul_sub_one hd)) from rfl,
      ctAddResidues_eq, ctResidues]
    dsimp only
    rw [← polyResidues_ciUnpack, ← polyResidues_ciUnpack]
    dsimp only [stdToCI, ciCtResidues]
    rw [materializeCiphertext_eq]

/-- `stdToCIHalfResidues` computes `ciCtResidues (stdToCIHalf ct)` for all `m, q : ℕ` with `Odd q`
(including `q = 1`, the invertibility condition for `(2 : ZMod q)⁻¹`). -/
theorem stdToCIHalfResidues_eq {m q : ℕ} (hodd : Odd q)
    (ct : Ciphertext (2 ^ (m + 1)) q) :
    stdToCIHalfResidues (2 ^ m) q (ctResidues ct) = ciCtResidues (stdToCIHalf ct) := by
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at hodd
  have hinv : BinaryGcd.modInv 2 q = ((2 : ZMod q)⁻¹).val := by
    simpa using BinaryGcd.modInv_eq_zmod_inv_val (Nat.pos_of_ne_zero hq0)
      (Nat.coprime_two_left.mpr hodd)
  have hsc (f : Fin (2 ^ m) → ZMod q) :
      scaleResidues q ((2 : ZMod q)⁻¹).val (polyResidues f) =
        polyResidues (Vector.ofFn fun i : Fin (2 ^ m) => (2 : ZMod q)⁻¹ * f i).get := by
    have : NeZero q := ⟨hq0⟩
    rw [scaleResidues_polyResidues, ZMod.natCast_zmod_val]
    congr 1
    funext i
    exact (Vector.getElem_ofFn i.isLt).symm
  dsimp only [stdToCIHalfResidues]
  rw [stdToCIResidues_eq (fun _ => hq0), ciCtResidues, hinv]
  exact Prod.ext (hsc _) (hsc _)

private theorem ciPack_zero {R : Type*} [Ring R] (n : ℕ) : ciPack n (0 : Fin n → R) = 0 := by
  ext k
  rw [ciPack_coeffs]
  split_ifs <;> simp

/-- `ciToRLWE` maps the zero compact ciphertext `⟨0, 0⟩` to `0`. -/
theorem ciToRLWE_zero {m q' : ℕ} : ciToRLWE (⟨0, 0⟩ : CICiphertext m q') = 0 := by
  ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ m * 2) => p.coeffs i)
    (ciPack_zero (R := ZMod q') (2 ^ m))

/-- At `q = 0`, `ciPackResidues` preserves the all-zero entry invariant. -/
theorem ciPackResidues_zero_q0 (n : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x = 0) :
    ∀ x ∈ ciPackResidues n 0 l, x = 0 := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hget (j : ℕ) : l[j]?.getD 0 = 0 := by
    rw [← List.getD_eq_getElem?_getD]
    simpa [padResidues] using congrArg (fun xs : List ℕ => xs[j]?.getD 0)
      (padResidues_eq_replicate_zero (j + 1) 0 l hl)
  simp [hget]

/-- At `q = 0`, `ciRotateResidues` preserves the all-zero entry invariant on both components. -/
theorem ciRotateResidues_zero_q0 (n b ℓ r : ℕ) (rk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (h1 : ∀ x ∈ ct.1, x = 0) (h2 : ∀ x ∈ ct.2, x = 0) :
    (∀ x ∈ (ciRotateResidues n 0 b ℓ r rk ct).1, x = 0) ∧
    (∀ x ∈ (ciRotateResidues n 0 b ℓ r rk ct).2, x = 0) := by
  set k := powMod (2 * (n * 2)) 5 r
  have hdec : ∀ p ∈ ciDecompResidues n 0 b (min rk.length ℓ)
      ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n),
      ∀ x ∈ p, x = 0 := fun p hp => by
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hp
    refine ciPackResidues_zero_q0 n _ fun x hx => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq0
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hgi := congrArg (fun xs : List ℕ => xs[i]?.getD 0)
      (padResidues_eq_replicate_zero (i + 1) 0
        ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n)
        fun y hy => galoisAutomorphResidues_zero (n * 2) 0 k (ciPackResidues n 0 ct.1)
          (ciPackResidues_zero_q0 n ct.1 h1) y (List.mem_of_mem_take hy))
    rw [show (padResidues (i + 1) 0
        ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n))[i]?.getD 0 =
        ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n)[i]?.getD 0 % 0
        from by simp [padResidues],
      List.getElem?_replicate] at hgi
    simp only [Nat.lt_succ_self, ↓reduceIte, Option.getD_some, Nat.mod_zero] at hgi
    simp [List.getD_eq_getElem?_getD, hgi]
  have hinner (l : List (List ℕ)) : negacyclicInnerResidues (n * 2) 0
      (ciDecompResidues n 0 b (min rk.length ℓ)
        ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n)) l =
      List.replicate (n * 2) 0 :=
    negacyclicInnerResidues_zero_left (n * 2) 0 _ l hdec
  dsimp only [ciRotateResidues, keySwitchWithResidues, ciToRLWEResidues]
  rw [hinner, hinner]
  constructor <;> intro _ hx <;>
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
  · simp [List.eq_of_mem_replicate (List.of_mem_zip huv).1,
      List.eq_of_mem_replicate (List.of_mem_zip huv).2]
  · obtain ⟨i, _, hu⟩ := List.mem_map.mp (List.of_mem_zip huv).1
    have hgi := congrArg (fun xs : List ℕ => xs[i]?.getD 0)
      (padResidues_eq_replicate_zero (i + 1) 0
        (galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.2))
        (galoisAutomorphResidues_zero (n * 2) 0 k (ciPackResidues n 0 ct.2)
          (ciPackResidues_zero_q0 n ct.2 h2)))
    rw [show (padResidues (i + 1) 0
        (galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.2)))[i]?.getD 0 =
        (galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.2))[i]?.getD 0 % 0
        from by simp [padResidues],
      List.getElem?_replicate] at hgi
    simp only [Nat.lt_succ_self, ↓reduceIte, Option.getD_some, Nat.mod_zero] at hgi
    rw [← hu, List.getD_eq_getElem?_getD, hgi, List.eq_of_mem_replicate (List.of_mem_zip huv).2]
    simp

/-- `ciRotate` fixes the zero compact ciphertext `⟨0, 0⟩` for all parameters. -/
theorem ciRotate_zero_spec {m q' ℓ : ℕ} (b r : ℕ)
    (rk : KeySwitchKey (2 ^ (m + 1)) q' ℓ) :
    ciRotate b ℓ r rk (⟨0, 0⟩ : CICiphertext m q') = ⟨0, 0⟩ := by
  have hcd : ∀ j, ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j = 0 := fun j => by
    rw [ciDecomp_apply]
    ext k
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.zero_div, Nat.zero_mod, Nat.cast_zero,
      Negacyclic.coeffs_zero]
    exact congrArg (fun p : Negacyclic ℤ (2 ^ m * 2) => p.coeffs ⟨k.val, by omega⟩)
      (ciPack_zero (R := ℤ) (2 ^ m))
  have haut : (ciToRLWE (⟨0, 0⟩ : CICiphertext m q')).mapAut
      (Nat.powMod 5 r (2 * 2 ^ (m + 1))) (odd_powMod_five (m + 1) r) = 0 := by
    rw [ciToRLWE_zero]
    ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ (m + 1)) => p.coeffs i)
      (map_zero _)
  have hunp0 : ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ (m + 1))) = 0 := by
    funext i
    change ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ m * 2)) i = 0
    rw [ciUnpack_apply]
    rfl
  dsimp only [ciRotate]
  rw [haut, show (Vector.ofFn (ciDecomp b ℓ
      (ciUnpack (2 ^ m) (0 : Ciphertext (2 ^ (m + 1)) q').mask))).get =
      fun j => ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j from funext fun j => by
    change (Vector.ofFn (ciDecomp b ℓ _))[j.val] = _
    rw [Vector.getElem_ofFn]
    exact congrArg (fun x => ciDecomp b ℓ x j) hunp0,
    show keySwitchWith rk (fun j => ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j) 0 = 0 from by
      have hc : ∀ j, castPoly (q := q') (ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j) = 0 :=
        fun j => by
          rw [hcd j]
          exact map_zero _
      ext i <;> simp only [keySwitchWith, hc] <;> simp,
    materializeCiphertext_eq]
  ext i <;> exact congrArg (fun f : Fin (2 ^ m) → ZMod q' => f i) hunp0

/-- `ciMulRescale` collapses identically to `⟨0, 0⟩` whenever `q ≤ 1` or `q' ≤ 1`. -/
theorem ciMulRescale_eq_zero_of_le_one {m q q' ℓ : ℕ} (h : q ≤ 1 ∨ q' ≤ 1) (b : ℕ)
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (ct₁ ct₂ : CICiphertext m q) :
    ciMulRescale q q' b ℓ rlk ct₁ ct₂ = ⟨0, 0⟩ := by
  have hms (x : ZMod q) : ZMod.modulusSwitch q' x = 0 := by
    simpa only [polyModSwitch_coeffs, Negacyclic.coeffs_zero, Pi.zero_apply,
      Negacyclic.ofCoeffs_coeffs] using
      congrArg (fun p => p.coeffs ⟨0, Nat.zero_lt_one⟩)
        (polyModSwitch_eq_zero_of_le_one h (Negacyclic.ofCoeffs fun _ : Fin 1 => x))
  dsimp only [ciMulRescale, ciRescale]
  ext i
  · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
    simp [hms]
  · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
    simp [hms]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ciPackResidues` is computable in uniform polynomial time with unary `n` and binary `q`, `c`. -/
@[fun_prop]
theorem computableInPolyTime_ciPackResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {c : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc (encList encNat)) :
    ComputableInPolyTime (fun x => ciPackResidues (n x) (q x) (c x))
      enc (encList encNat) := by
  unfold ciPackResidues
  realize_ppt

/-- `ciToRLWEResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
`ct`. -/
@[fun_prop]
theorem computableInPolyTime_ciToRLWEResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ciToRLWEResidues (n x) (q x) (ct x))
      enc encCtResidues := by
  realize_ppt [ciToRLWEResidues]

/-- `ciEncryptResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
secret key `s`, mask `a`, message `msg`, and error `e`. -/
@[fun_prop]
theorem computableInPolyTime_ciEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {s msg e : α → List ℤ} {a : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ciEncryptResidues (n x) (q x) (s x) (a x) (msg x) (e x))
      enc encCtResidues := by
  have hf := ComputableInPolyTime.fst enc encUnary
  have hs' := ComputableInPolyTime.snd enc encUnary
  have hrange : ComputableInPolyTime (fun x => List.range (n x)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have hsQ : ComputableInPolyTime
      (fun x => (List.range (n x)).map fun i => ((s x).getD i 0 % (q x : ℤ)).toNat)
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.intBin_emodNat'
        (ComputableInPolyTime.listGetDWithInput (hs.comp hf) hs' 0) (hq.comp hf))
      ComputableInPolyTime.id' hrange
  have hpa : ComputableInPolyTime (fun x => padResidues (n x) (q x) (a x))
      enc (encList encNat) := by realize_ppt
  have has : ComputableInPolyTime
      (fun x => negacyclicMulResidues (n x * 2) (q x)
        (ciPackResidues (n x) (q x) (a x))
        (ciPackResidues (n x) (q x)
          ((List.range (n x)).map fun i => ((s x).getD i 0 % (q x : ℤ)).toNat)))
      enc (encList encNat) := by realize_ppt
  have hsum : ComputableInPolyTime
      (fun p : α × ℕ =>
        (((negacyclicMulResidues (n p.1 * 2) (q p.1)
          (ciPackResidues (n p.1) (q p.1) (a p.1))
          (ciPackResidues (n p.1) (q p.1)
            ((List.range (n p.1)).map fun i => ((s p.1).getD i 0 % (q p.1 : ℤ)).toNat))).getD
              p.2 0 : ℤ) + (msg p.1).getD p.2 0 + (e p.1).getD p.2 0))
      (encProd enc encUnary) encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.listGetDWithInput (has.comp hf) hs' 0))
        (ComputableInPolyTime.listGetDWithInput (hmsg.comp hf) hs' 0))
      (ComputableInPolyTime.listGetDWithInput (he.comp hf) hs' 0)
  have hbody := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' hsum (hq.comp hf)) ComputableInPolyTime.id' hrange
  exact hpa.prod hbody

/-- `ciDecompResidues` is computable in uniform polynomial time with unary `n`, `ℓ` and binary `q`,
`b`, `c`. -/
@[fun_prop]
theorem computableInPolyTime_ciDecompResidues {α : Type} {enc : α ↪ List Bool}
    {n q b ℓ : α → ℕ} {c : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hc : ComputableInPolyTime c enc (encList encNat)) :
    ComputableInPolyTime (fun x => ciDecompResidues (n x) (q x) (b x) (ℓ x) (c x))
      enc encPolyVecResidues := by
  unfold ciDecompResidues
  realize_ppt

/-- `ciMulRescaleResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
`q'`, `b`, `ℓ`, `rlk`, `ct₁`, `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_ciMulRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {n q q' b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ciMulRescaleResidues (n x) (q x) (q' x) (b x) (ℓ x) (rlk x) (ct₁ x) (ct₂ x))
      enc encCtResidues :=
  computableInPolyTime_ctModSwitchResidues hq hq' (by realize_ppt)

/-- `ciRotateResidues` is computable in uniform polynomial time with unary `n` and binary `q`, `b`,
`ℓ`, `r`, `rk`, `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ciRotateResidues {α : Type} {enc : α ↪ List Bool}
    {n q b ℓ r : α → ℕ} {rk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hrk : ComputableInPolyTime rk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ciRotateResidues (n x) (q x) (b x) (ℓ x) (r x) (rk x) (ct x))
      enc encCtResidues := by
  have hk : ComputableInPolyTime
      (fun x => powMod (2 * (n x * 2)) 5 (r x)) enc encUnary := by
    have hEq : (fun x => powMod (2 * (n x * 2)) 5 (r x)) =
        fun x => min (2 * (n x * 2) + 1) (powMod (2 * (n x * 2)) 5 (r x)) := funext fun x => by
      by_cases hn0 : n x = 0
      · simp [hn0, powMod]
      · have hM : 0 < 2 * (n x * 2) := by omega
        rw [powMod_of_ne_zero hM.ne']
        exact (Nat.min_eq_right ((Nat.mod_lt _ hM).le.trans (Nat.le_succ _))).symm
    have hpm : ComputableInPolyTime (fun x => powMod (2 * (n x * 2)) 5 (r x)) enc encNat :=
      computableInPolyTime_powMod (by realize_ppt) (.const 5) hr
    rw [hEq]
    realize_ppt
  unfold ciRotateResidues
  dsimp only
  realize_ppt

/-- `stdToCIResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
`ct`. -/
@[fun_prop]
theorem computableInPolyTime_stdToCIResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => stdToCIResidues (n x) (q x) (ct x))
      enc encCtResidues := by
  unfold stdToCIResidues
  realize_ppt

/-- `stdToCIHalfResidues` is computable in uniform polynomial time with unary `n` and binary `q`,
`ct`. -/
@[fun_prop]
theorem computableInPolyTime_stdToCIHalfResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => stdToCIHalfResidues (n x) (q x) (ct x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.binary_modInv
  realize_ppt [stdToCIHalfResidues]

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- Active non-degenerate `m = 1` (`n = 2`, `2n = 4`, `q = 17`, `q' = 7`, `b = 3`, `ℓ = 2`) pinning
-- exact outputs for packing, lifting, encryption, decomposition, and direct add/sub/rescale reuses.
private example :
    let ct₁ : CICiphertext 1 17 := ⟨![3, 5], ![2, 7]⟩
    let ct₂ : CICiphertext 1 17 := ⟨![1, 4], ![6, 9]⟩
    let s : Fin 2 → ℤ := ![1, -1]
    let a : Fin 2 → ZMod 17 := ![3, 5]
    let msg : Negacyclic ℤ 4 := ciPack 2 ![2, -1]
    let err : Negacyclic ℤ 4 := ciPack 2 ![1, 0]
    ciPackResidues 2 17 [3, 5] = [3, 5, 0, 12] ∧
      ciToRLWEResidues 2 17 (ciCtResidues ct₁) = ([3, 5, 0, 12], [2, 7, 0, 10]) ∧
      ciEncryptResidues 2 17 (List.ofFn s) (polyResidues a)
          (List.ofFn msg.coeffs) (List.ofFn err.coeffs) = ([3, 5], [13, 1]) ∧
      ciDecompResidues 2 17 3 2 [11, 13] = [[3, 5, 0, 12], [1, 1, 0, 16]] ∧
      ctAddResidues 17 (ciCtResidues ct₁) (ciCtResidues ct₂) = ([4, 9], [8, 16]) ∧
      ctSubResidues 17 (ciCtResidues ct₁) (ciCtResidues ct₂) = ([2, 1], [13, 15]) ∧
      ctModSwitchResidues 17 7 (ciCtResidues ct₁) = ([1, 2], [1, 3]) := by
  decide +kernel

-- Active non-degenerate `m = 1` (`n = 2`, `2n = 4`, `q = 17`, `q' = 7`, `b = 3`, `ℓ = 2`, `r = 1`)
-- pinning exact outputs for `ciMulRescaleResidues`, `ciRotateResidues`, `stdToCIResidues`, and
-- `stdToCIHalfResidues`, plus exact algebraic agreements via the `_eq` theorems.
private example :
    let ct₁ : CICiphertext 1 17 := ⟨![3, 5], ![2, 7]⟩
    let ct₂ : CICiphertext 1 17 := ⟨![1, 4], ![6, 9]⟩
    let ctStd : Ciphertext 4 17 :=
      ⟨Negacyclic.ofCoeffs ![1, 2, 3, 4], Negacyclic.ofCoeffs ![5, 6, 7, 8]⟩
    let ksk : KeySwitchKey 4 17 2 :=
      ⟨![⟨ciPack 2 ![1, 2], ciPack 2 ![3, 4]⟩, ⟨ciPack 2 ![5, 6], ciPack 2 ![7, 8]⟩]⟩
    ciMulRescaleResidues 2 17 7 3 2 (kskResidues ksk) (ciCtResidues ct₁) (ciCtResidues ct₂) =
        ([1, 5], [5, 2]) ∧
      ciRotateResidues 2 17 3 2 1 (kskResidues ksk) (ciCtResidues ct₁) = ([3, 2], [13, 13]) ∧
      stdToCIResidues 2 17 (ctResidues ctStd) = ([2, 15], [10, 15]) ∧
      stdToCIHalfResidues 2 17 (ctResidues ctStd) = ([1, 16], [5, 16]) ∧
      ciMulRescaleResidues 2 17 7 3 2 (kskResidues ksk) (ciCtResidues ct₁) (ciCtResidues ct₂) =
        ciCtResidues (ciMulRescale 17 7 3 2 ksk ct₁ ct₂) ∧
      ciRotateResidues 2 17 3 2 1 (kskResidues ksk) (ciCtResidues ct₁) =
        ciCtResidues (ciRotate 3 2 1 ksk ct₁) := by
  intro ct₁ ct₂ ctStd ksk
  have hinv : BinaryGcd.modInv 2 17 = 9 := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 : ℕ) : ZMod 17) 9 (by decide)]
    decide
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by
      rw [stdToCIHalfResidues]
      dsimp only
      rw [hinv]
      decide +kernel,
    ciMulRescaleResidues_eq (m := 1) (q := 17) (q' := 7) (ℓ := 2) 3 ksk ct₁ ct₂,
    ciRotateResidues_eq (m := 1) (q := 17) (ℓ := 2) 3 1 (fun _ => by decide) ksk ct₁⟩

-- Boundary evaluations (`m = 0`, `q = 0`, `q = 1`, `q' = 0`, `ℓ = 0`).
private example :
    let ctQ1 : CICiphertext 1 1 := ⟨![0, 0], ![0, 0]⟩
    let ctS0 : Ciphertext (2 ^ 1) 0 :=
      ⟨Negacyclic.ofCoeffs ![(-1 : ZMod 0), 2], Negacyclic.ofCoeffs ![1, 3]⟩
    let ctS1 : Ciphertext (2 ^ 1) 1 :=
      ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let kskQ1 : KeySwitchKey 4 1 0 := ⟨Fin.elim0⟩
    ciPackResidues 0 0 [] = [] ∧
      ciPackResidues 1 0 [5] = [5, 0] ∧
      ciDecompResidues 2 17 3 0 [11, 13] = [] ∧
      ciMulRescaleResidues 2 17 0 3 0 [] ([3, 5], [2, 7]) ([1, 4], [6, 9]) = ([0, 0], [0, 0]) ∧
      ciMulRescaleResidues 2 0 2 3 0 [] ([1, 1], [1, 1]) ([1, 1], [1, 1]) = ([0, 0], [0, 0]) ∧
      ciRotateResidues 2 1 3 0 1 (kskResidues kskQ1) (ciCtResidues ctQ1) = ([0, 0], [0, 0]) ∧
      stdToCIResidues 1 0 (ctResidues ctS0) = ciCtResidues (stdToCI ctS0) ∧
      stdToCIHalfResidues 1 1 (ctResidues ctS1) = ciCtResidues (stdToCIHalf ctS1) := by
  intro ctQ1 ctS0 ctS1 kskQ1
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    stdToCIResidues_eq (fun h => absurd rfl h) ctS0,
    stdToCIHalfResidues_eq odd_one ctS1⟩

-- Concrete `≠` separations for every kept guard (`q = 0` and `m = 1, q = 2`).
private example :
    let ct0 : CICiphertext 0 0 := ⟨![(-1 : ZMod 0)], ![1]⟩
    let ct1 : CICiphertext 0 0 := ⟨![1], ![0]⟩
    let ctM1 : CICiphertext 1 0 := ⟨![1, 1], ![0, 0]⟩
    let ctM10 : CICiphertext 1 0 := ⟨![0, 0], ![1, 1]⟩
    let ctS0h : Ciphertext (2 ^ 1) 0 :=
      ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let ctS10 : Ciphertext (2 ^ 2) 0 :=
      ⟨Negacyclic.ofCoeffs ![0, 1, 0, 1], Negacyclic.ofCoeffs ![0, 0, 0, 0]⟩
    let ctS2m1 : Ciphertext (2 ^ 2) 2 :=
      ⟨Negacyclic.ofCoeffs ![0, 1, 0, 0], Negacyclic.ofCoeffs ![0, 0, 0, 0]⟩
    let ksk0 : KeySwitchKey 2 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩]⟩
    ctAddResidues 0 (ciCtResidues ct0) (ciCtResidues ct1) ≠ ciCtResidues (ciAdd ct0 ct1) ∧
      ctSubResidues 0 (ciCtResidues ct1) (ciCtResidues ct0) ≠ ciCtResidues (ciSub ct1 ct0) ∧
      ciPackResidues 2 0 (polyResidues (![1, 1] : Fin 2 → ZMod 0)) ≠
        polyResidues (ciPack 2 (![1, 1] : Fin 2 → ZMod 0)).coeffs ∧
      ciToRLWEResidues 2 0 (ciCtResidues ctM1) ≠ ctResidues (ciToRLWE ctM1) ∧
      ciEncryptResidues 1 0 (List.ofFn ![-1]) (polyResidues (![1] : Fin (2 ^ 0) → ZMod 0))
          (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (List.ofFn (0 : Negacyclic ℤ 2).coeffs) ≠
        ciCtResidues (ciEncrypt (m := 0) (q := 0) ![-1] ![1] 0 0) ∧
      ciDecompResidues 2 0 1 1 (polyResidues (![0, 1] : Fin (2 ^ 1) → ZMod 0)) ≠
        (polyVecResidues fun j =>
          (castPoly (q := 0) (ciDecomp (m := 1) 1 1 (![0, 1] : Fin (2 ^ 1) → ZMod 0) j)).coeffs) ∧
      ciRotateResidues 1 0 1 1 0 (kskResidues ksk0) (ciCtResidues ct1) ≠
        ciCtResidues (ciRotate 1 1 0 ksk0 ct1) ∧
      ciRotateResidues 2 0 0 0 1 [] (ciCtResidues ctM10) ≠
        ciCtResidues (ciRotate 0 0 1 (⟨Fin.elim0⟩ : KeySwitchKey 4 0 0) ctM10) ∧
      stdToCIResidues 2 0 (ctResidues ctS10) ≠ ciCtResidues (stdToCI ctS10) ∧
      stdToCIHalfResidues 1 0 (ctResidues ctS0h) ≠ ciCtResidues (stdToCIHalf ctS0h) ∧
      stdToCIHalfResidues 2 2 (ctResidues ctS2m1) ≠ ciCtResidues (stdToCIHalf ctS2m1) := by
  intro ct0 ct1 ctM1 ctM10 ctS0h ctS10 ctS2m1 ksk0
  have hmod0 : BinaryGcd.modInv 2 0 = 0 := Nat.le_zero.mp (BinaryGcd.modInv_le 2 0)
  have hmod2 : BinaryGcd.modInv 2 2 = 1 := by
    unfold BinaryGcd.modInv
    decide
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_⟩
  · intro h
    rw [stdToCIHalfResidues] at h
    dsimp only at h
    rw [hmod0] at h
    exact absurd h (by decide +kernel)
  · intro h
    rw [stdToCIHalfResidues] at h
    dsimp only at h
    rw [hmod2] at h
    exact absurd h (by decide +kernel)

end Cslib.Crypto.RLWE.CKKS
