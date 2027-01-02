/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFVSchemeSwitch
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansionNative
public import CslibFrontier.Crypto.Computational.RLWE.SchemeSwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Crypto.Computational.RLWE.TreePackNative
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Native Residue Arithmetic for Exact Packed BFV ↔ TFHE Scheme Switching

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the deterministic bidirectional packed
BFV ↔ TFHE scheme-switching and slotwise lookup-table operations in
`CslibFrontier/Crypto/Computational/RLWE/BFVSchemeSwitch.lean` (background: [ChenDaiKimSong2021],
[ChillottiGamaGeorgievaIzabachene2016], [FanVercauteren2012], [SmartVercauteren2014]), reusing
`SlotBatching.fullLinearResidues`, `TreePack.packLWEsScaledResidues`,
`SchemeSwitch.lweEvalLUTResidues`, `SchemeSwitch.sampleExtractAtResidues_eq_schemeSwitch`,
`TFHE.sampleExtractAtResidues`, `CoeffExpansion.expandKeyResidues`, `encCtResidues`,
`encKeySwitchKeyResidues`, `encLWECtResidues`, `encLWEKSKResidues`, `encBKResidues`, and
`encIntPolyList` without adding duplicate encoding aliases or wrapper defs:

1. **`BFV slots → LWE` (`bfvSlotsToLWEResidues`, `bfvSlotsToLWEResidues_eq`)**: composes
   `SlotBatching.fullLinearResidues` with `TFHE.sampleExtractAtResidues` over `List.range d`,
   guarded by `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (holding unconditionally when `n₁ = 0` or `n₂ = 0`,
   including `q = 0`).
2. **`LWE → BFV slots` (`lweToBFVSlotsResidues`, `lweToBFVSlotsResidues_eq`)**: composes
   `TreePack.packLWEsScaledResidues` with `SlotBatching.fullLinearResidues`, guarded by
   `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` and `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → Odd q` (holding unconditionally when
   `n₁ = 0` or `n₂ = 0`, and for even `q` at `m = 0` when `0 < q`).
3. **Slotwise LUT evaluation (`bfvEvalLUTResidues`, `bfvEvalLUTResidues_eq`)**: composes
   `bfvSlotsToLWEResidues`, `List.map (SchemeSwitch.lweEvalLUTResidues ...)`, and
   `lweToBFVSlotsResidues`, under the same exact guards as `lweToBFVSlotsResidues_eq`.
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli `q`, gadget bit-widths, digit counts, keys, diagonals, test
   polynomials, and ciphertexts in binary (`encNat` / `encIntBin`); only ring degree `d = 2 ^ m`
   uses unary `encUnary` (with `n := bk.length` derived inside `lweEvalLUTResidues`).

## Scope

This module provides native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `BFVSchemeSwitch.bfvSlotsToLWE`, `BFVSchemeSwitch.lweToBFVSlots`, and
`BFVSchemeSwitch.bfvEvalLUT`. CRT slot encodings, noise-bound proofs, flatness conditions,
non-negacyclic LUT extensions, sampling, and security claims remain outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotsToLWEResidues`: native `BFV slots → LWE` switching.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.lweToBFVSlotsResidues`: native `LWE → BFV slots` switching.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvEvalLUTResidues`: native end-to-end slotwise BFV
  negacyclic LUT evaluation.

## Main results

* `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvSlotsToLWEResidues_eq`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.lweToBFVSlotsResidues_eq`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.bfvEvalLUTResidues_eq`: exact algebraic agreement theorems
  with zero-collapse and odd-modulus guards.
* `Cslib.Crypto.RLWE.BFVSchemeSwitch.computableInPolyTime_bfvSlotsToLWEResidues`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.computableInPolyTime_lweToBFVSlotsResidues`,
  `Cslib.Crypto.RLWE.BFVSchemeSwitch.computableInPolyTime_bfvEvalLUTResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], Applied Cryptography and Network Security (ACNS 2021),
  Lecture Notes in Computer Science, vol. 12726, pp. 460–479, Springer, 2021.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57–81, Springer, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BFVSchemeSwitch

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.SchemeSwitch Cslib.Crypto.RLWE.SlotBatching
open Cslib.Crypto.RLWE.TFHE Cslib.Crypto.RLWE.TreePack Turing.MultiTapeTM

/-! ### 1. Native BFV ↔ TFHE Scheme-Switching and LUT Operations -/

/-- Native `BFV slots → LWE` switching: applies `SlotBatching.fullLinearResidues` and extracts
all `d` scalar LWE ciphertexts via `TFHE.sampleExtractAtResidues`. -/
@[expose] def bfvSlotsToLWEResidues (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List (List ℕ × ℕ) :=
  let ct_c := fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross ct
  (List.range d).map fun r => sampleExtractAtResidues d q r ct_c

/-- Native `LWE → BFV slots` switching: packs `cts` via `TreePack.packLWEsScaledResidues` and
applies `SlotBatching.fullLinearResidues`. -/
@[expose] def lweToBFVSlotsResidues (d q b_pk b ℓ_pk ℓ : ℕ)
    (expKeys babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSame diagCross : List (List (List ℤ)))
    (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let packed := packLWEsScaledResidues d q b_pk ℓ_pk expKeys cts
  fullLinearResidues d q b ℓ babyKeys giantKeys swapKey diagSame diagCross packed

/-- Native end-to-end slotwise BFV LUT evaluation: composes `bfvSlotsToLWEResidues`,
`List.map (SchemeSwitch.lweEvalLUTResidues ...)`, and `lweToBFVSlotsResidues`. -/
@[expose] def bfvEvalLUTResidues (d q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (diagSameS2C diagCrossS2C : List (List (List ℤ)))
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ)
    (expKeys : List (List (List ℕ × List ℕ)))
    (diagSameC2S diagCrossC2S : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let cts := bfvSlotsToLWEResidues d q b ℓ babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct
  let evaled := cts.map (lweEvalLUTResidues d q b_g b_ks ℓ_g ℓ_ks bk ksk tv)
  lweToBFVSlotsResidues d q b_pk b ℓ_pk ℓ expKeys babyKeys giantKeys swapKey
    diagSameC2S diagCrossC2S evaled

/-! ### 2. Exact Semantic Equivalences -/

/-- `bfvSlotsToLWEResidues` agrees with `bfvSlotsToLWE` on canonical residue representations
whenever `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (when `n₁ = 0` or `n₂ = 0`, both sides equal all-zero LWE
ciphertexts even at `q = 0`). -/
theorem bfvSlotsToLWEResidues_eq {m q ℓ n₁ n₂ : ℕ} (b : ℕ) (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    bfvSlotsToLWEResidues (2 ^ m) q b ℓ
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
        (ctResidues ct) =
      List.ofFn fun r : Fin (2 ^ m) =>
        lweCtResidues ((bfvSlotsToLWE b babyKeys giantKeys swapKey diagSame diagCross ct).get
          r) := by
  rw [bfvSlotsToLWEResidues]
  dsimp only
  rw [fullLinearResidues_eq b hq babyKeys giantKeys swapKey diagSame diagCross ct]
  refine List.ext_getElem (by simp) fun r hr _ => ?_
  have hrd : r < 2 ^ m := by simpa using hr
  have hbfv : bfvSlotsToLWE b babyKeys giantKeys swapKey diagSame diagCross ct =
      Vector.ofFn fun r => sampleExtractAt r
        (fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct) := by
    unfold bfvSlotsToLWE
    dsimp only
    congr 1
    funext r
    rw [materializeCiphertext_eq, materializeLWECt_eq]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hbfv, Vector.get_ofFn]
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin : fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross ct =
        (⟨0, 0⟩ : Ciphertext (2 ^ m) q) := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    simp only [hlin]
    apply Prod.ext
    · refine List.ext_getElem (by simp [sampleExtractAtResidues, lweCtResidues, polyResidues])
        fun j _ _ => ?_
      simp only [sampleExtractAtResidues, ctResidues, lweCtResidues, List.getElem_map,
        List.getElem_range, List.getD_eq_getElem?_getD, Negacyclic.coeffs_zero,
        polyResidues, List.getElem_ofFn, sampleExtractAt]
      by_cases hr0 : r = 0
      · simp [hr0, sampleExtract_mask, List.getElem?_getD_replicate_default_eq]
      · simp [hr0, Ciphertext.mulConst, sampleExtract_mask,
          List.getElem?_getD_replicate_default_eq]
    · simp only [sampleExtractAtResidues, ctResidues, lweCtResidues, List.getD_eq_getElem?_getD,
        Negacyclic.coeffs_zero, polyResidues, sampleExtractAt]
      by_cases hr0 : r = 0
      · simp [hr0, sampleExtract_body]
      · simp [hr0, Ciphertext.mulConst, sampleExtract_body,
          List.getElem?_getD_replicate_default_eq]
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    exact sampleExtractAtResidues_eq_schemeSwitch ⟨r, hrd⟩ (fun _ => hq hn₁ hn₂) _

/-- `lweToBFVSlotsResidues` agrees with `lweToBFVSlots` on canonical residue representations
whenever `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` and `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → Odd q` (when `n₁ = 0` or
`n₂ = 0`, both sides equal the zero ciphertext even at `q = 0` or even `q`, and at `m = 0` even
`q > 0` holds directly). -/
theorem lweToBFVSlotsResidues_eq {m q ℓ_pk ℓ n₁ n₂ : ℕ} (b_pk b : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q) (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → Odd q)
    (expKeys : ExpandKey m m q ℓ_pk)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSame diagCross : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (cts : Vector (LWECiphertext (2 ^ m) q) (2 ^ m)) :
    lweToBFVSlotsResidues (2 ^ m) q b_pk b ℓ_pk ℓ
        (expandKeyResidues expKeys)
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSame i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCross i j).coeffs)
        (List.ofFn fun r : Fin (2 ^ m) => lweCtResidues (cts.get r)) =
      ctResidues (lweToBFVSlots b_pk b expKeys babyKeys giantKeys swapKey diagSame
        diagCross cts) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin (c : Ciphertext (2 ^ m) q) :
        fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSame diagCross c = ⟨0, 0⟩ := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    rw [lweToBFVSlotsResidues, lweToBFVSlots, materializeCiphertext_eq, hlin]
    dsimp only
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;> simp [kskFamilyResidues]),
      ctResidues]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    have hpk := packLWEsScaledResidues_eq (hodd hn₁ hn₂) b_pk expKeys (fun r => cts.get r)
    rw [lweToBFVSlotsResidues, lweToBFVSlots, materializeCiphertext_eq]
    dsimp only
    rw [hpk]
    exact fullLinearResidues_eq b hq babyKeys giantKeys swapKey diagSame diagCross _

/-- `bfvEvalLUTResidues` agrees with `bfvEvalLUT` on canonical residue representations whenever
`n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` and `n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → Odd q` (matching
`lweToBFVSlotsResidues_eq`). -/
theorem bfvEvalLUTResidues_eq {m q ℓ n₁ n₂ ℓ_g ℓ_ks ℓ_pk n : ℕ} (b b_g b_ks b_pk : ℕ)
    (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q) (hodd : n₁ ≠ 0 → n₂ ≠ 0 → m ≠ 0 → Odd q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (diagSameS2C diagCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (expKeys : ExpandKey m m q ℓ_pk)
    (diagSameC2S diagCrossC2S : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    bfvEvalLUTResidues (2 ^ m) q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameS2C i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossS2C i j).coeffs)
        (bkResidues bk) (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs)
        (expandKeyResidues expKeys)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs)
        (ctResidues ct) =
      ctResidues (bfvEvalLUT b b_g b_ks b_pk babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
        bk ksk f expKeys diagSameC2S diagCrossC2S ct) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin (c : Ciphertext (2 ^ m) q) :
        fullLinear b ℓ n₁ n₂ babyKeys giantKeys swapKey diagSameC2S diagCrossC2S c = ⟨0, 0⟩ := by
      rcases h0 with rfl | rfl <;> apply Ciphertext.ext <;> simp [fullLinear, bsgsDiag]
    rw [bfvEvalLUTResidues, bfvEvalLUT, lweToBFVSlots, materializeCiphertext_eq, hlin]
    dsimp only [lweToBFVSlotsResidues]
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;> simp [kskFamilyResidues]),
      ctResidues]
    exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    have hqpos : 0 < q := hq hn₁ hn₂
    rw [bfvEvalLUTResidues, bfvEvalLUT]
    dsimp only
    rw [bfvSlotsToLWEResidues_eq b hq babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct,
      List.map_ofFn]
    have hmap : (List.ofFn fun r : Fin (2 ^ m) =>
        lweEvalLUTResidues (2 ^ m) q b_g b_ks ℓ_g ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
          (polyResidues (testPoly f).coeffs)
          (lweCtResidues ((bfvSlotsToLWE b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C
            ct).get r))) =
        List.ofFn fun r : Fin (2 ^ m) =>
          lweCtResidues ((Vector.ofFn fun r : Fin (2 ^ m) =>
            materializeLWECt (lweEvalLUT b_g b_ks bk ksk f
              (bfvSlotsToLWE b babyKeys giantKeys swapKey diagSameS2C diagCrossS2C ct)[r.val])).get
            r) :=
      congrArg List.ofFn <| funext fun r => by
        rw [Vector.get_ofFn, materializeLWECt_eq]
        exact lweEvalLUTResidues_eq hqpos b_g b_ks bk ksk f _
    simpa only [Function.comp_def] using
      (congrArg (lweToBFVSlotsResidues (2 ^ m) q b_pk b ℓ_pk ℓ (expandKeyResidues expKeys)
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (kskResidues swapKey)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagSameC2S i j).coeffs)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagCrossC2S i j).coeffs)) hmap).trans
        (lweToBFVSlotsResidues_eq b_pk b hq hodd expKeys babyKeys giantKeys swapKey
          diagSameC2S diagCrossC2S _)

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `bfvSlotsToLWEResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, keys, diagonals, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_bfvSlotsToLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSame diagCross : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsame : ComputableInPolyTime diagSame enc (encList encIntPolyList))
    (hcross : ComputableInPolyTime diagCross enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvSlotsToLWEResidues (d x) (q x) (b x) (ℓ x) (babyKeys x) (giantKeys x)
        (swapKey x) (diagSame x) (diagCross x) (ct x))
      enc (encList encLWECtResidues) := by
  unfold bfvSlotsToLWEResidues
  realize_ppt

/-- `lweToBFVSlotsResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_pk`, `b`, `ℓ_pk`, `ℓ`, keys, diagonals, and ciphertexts. -/
@[fun_prop]
theorem computableInPolyTime_lweToBFVSlotsResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_pk b ℓ_pk ℓ : α → ℕ} {expKeys babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSame diagCross : α → List (List (List ℤ))} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_pk : ComputableInPolyTime b_pk enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hexp : ComputableInPolyTime expKeys enc (encList encKeySwitchKeyResidues))
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsame : ComputableInPolyTime diagSame enc (encList encIntPolyList))
    (hcross : ComputableInPolyTime diagCross enc (encList encIntPolyList))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweToBFVSlotsResidues (d x) (q x) (b_pk x) (b x) (ℓ_pk x) (ℓ x) (expKeys x)
        (babyKeys x) (giantKeys x) (swapKey x) (diagSame x) (diagCross x) (cts x))
      enc encCtResidues := by
  unfold lweToBFVSlotsResidues
  realize_ppt

/-- `bfvEvalLUTResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
all gadget parameters, keys, diagonals, test polynomial, and ciphertext (`n := bk.length`). -/
@[fun_prop]
theorem computableInPolyTime_bfvEvalLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q b b_g b_ks b_pk ℓ ℓ_g ℓ_ks ℓ_pk : α → ℕ}
    {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {swapKey : α → List (List ℕ × List ℕ)}
    {diagSameS2C diagCrossS2C : α → List (List (List ℤ))}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {tv : α → List ℕ}
    {expKeys : α → List (List (List ℕ × List ℕ))}
    {diagSameC2S diagCrossC2S : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat) (hb_pk : ComputableInPolyTime b_pk enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hℓ_g : ComputableInPolyTime ℓ_g enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat) (hℓ_pk : ComputableInPolyTime ℓ_pk enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hsameS2C : ComputableInPolyTime diagSameS2C enc (encList encIntPolyList))
    (hcrossS2C : ComputableInPolyTime diagCrossS2C enc (encList encIntPolyList))
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hexp : ComputableInPolyTime expKeys enc (encList encKeySwitchKeyResidues))
    (hsameC2S : ComputableInPolyTime diagSameC2S enc (encList encIntPolyList))
    (hcrossC2S : ComputableInPolyTime diagCrossC2S enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvEvalLUTResidues (d x) (q x) (b x) (b_g x) (b_ks x) (b_pk x) (ℓ x) (ℓ_g x)
        (ℓ_ks x) (ℓ_pk x) (babyKeys x) (giantKeys x) (swapKey x) (diagSameS2C x) (diagCrossS2C x)
        (bk x) (ksk x) (tv x) (expKeys x) (diagSameC2S x) (diagCrossC2S x) (ct x))
      enc encCtResidues := by
  unfold bfvEvalLUTResidues
  realize_ppt

/-! ### 4. Closed Active, Boundary, and Guard-Separation Witnesses -/

-- Active non-degenerate `m = 1` (`d = 2, n₁ = 1, n₂ = 1, n = 1, q = 17, b = 3, ℓ = 2`, nonzero
-- keys, diagonals, LUT, and ciphertexts) pinning exact outputs for all three operations.
private example :
    let p (a b : ℕ) : Negacyclic (ZMod 17) (2 ^ 1) := Negacyclic.ofCoeffs ![a, b]
    let pz (a b : ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![a, b]
    let ksk0 : KeySwitchKey (2 ^ 1) 17 2 := ⟨![⟨p 1 2, p 3 4⟩, ⟨p 5 6, p 7 8⟩]⟩
    let ksk1 : KeySwitchKey (2 ^ 1) 17 2 := ⟨![⟨p 2 1, p 4 3⟩, ⟨p 6 5, p 8 7⟩]⟩
    let baby : Fin 1 → KeySwitchKey (2 ^ 1) 17 2 := ![ksk0]
    let giant : Fin 1 → KeySwitchKey (2 ^ 1) 17 2 := ![ksk1]
    let expK : ExpandKey 1 1 17 2 := ⟨![ksk0]⟩
    let dS : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![pz 2 (-1)]]
    let dC : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![pz 1 3]]
    let ct : Ciphertext (2 ^ 1) 17 := ⟨p 3 5, p 2 7⟩
    let cts : Vector (LWECiphertext (2 ^ 1) 17) (2 ^ 1) := #v[⟨![4, 9], 11⟩, ⟨![2, 13], 5⟩]
    let bk : Fin 1 → RGSWCiphertext (2 ^ 1) 17 2 := ![⟨ksk0.entries, ksk1.entries⟩]
    let lksk : LWEKeySwitchKey (2 ^ 1) 1 17 2 :=
      ⟨![![⟨![1], 2⟩, ⟨![3], 4⟩], ![⟨![5], 6⟩, ⟨![7], 8⟩]]⟩
    let f : ZMod (2 * 2 ^ 1) → ZMod 17 := ![3, 6, 14, 11]
    let tv := polyResidues (testPoly f).coeffs
    let bR := kskFamilyResidues baby
    let gR := kskFamilyResidues giant
    let dSR := List.ofFn fun i => List.ofFn fun j => List.ofFn (dS i j).coeffs
    let dCR := List.ofFn fun i => List.ofFn fun j => List.ofFn (dC i j).coeffs
    (bfvSlotsToLWEResidues (2 ^ 1) 17 3 2 bR gR (kskResidues ksk0) dSR dCR (ctResidues ct) =
        [([16, 9], 6), ([8, 16], 8)] ∧
      bfvSlotsToLWEResidues (2 ^ 1) 17 3 2 bR gR (kskResidues ksk0) dSR dCR (ctResidues ct) =
        List.ofFn fun r : Fin (2 ^ 1) =>
          lweCtResidues ((bfvSlotsToLWE 3 baby giant ksk0 dS dC ct).get r)) ∧
      (lweToBFVSlotsResidues (2 ^ 1) 17 3 3 2 2 (expandKeyResidues expK) bR gR (kskResidues ksk0)
        dSR dCR (List.ofFn fun r => lweCtResidues (cts.get r)) = ([6, 1], [8, 7]) ∧
      lweToBFVSlotsResidues (2 ^ 1) 17 3 3 2 2 (expandKeyResidues expK) bR gR (kskResidues ksk0)
        dSR dCR (List.ofFn fun r => lweCtResidues (cts.get r)) =
        ctResidues (lweToBFVSlots 3 3 expK baby giant ksk0 dS dC cts)) ∧
      (bfvEvalLUTResidues (2 ^ 1) 17 3 3 3 3 2 2 2 2 bR gR (kskResidues ksk0) dSR dCR
        (bkResidues bk) (lweKSKResidues lksk) tv (expandKeyResidues expK) dSR dCR
        (ctResidues ct) = ([0, 0], [16, 12]) ∧
      bfvEvalLUTResidues (2 ^ 1) 17 3 3 3 3 2 2 2 2 bR gR (kskResidues ksk0) dSR dCR
        (bkResidues bk) (lweKSKResidues lksk) tv (expandKeyResidues expK) dSR dCR
        (ctResidues ct) =
        ctResidues (bfvEvalLUT 3 3 3 3 baby giant ksk0 dS dC bk lksk f expK dS dC ct)) := by
  intro p pz ksk0 ksk1 baby giant expK dS dC ct cts bk lksk f tv bR gR dSR dCR
  exact ⟨⟨by decide +kernel,
      bfvSlotsToLWEResidues_eq (m := 1) 3 (fun _ _ => by decide) baby giant ksk0 dS dC ct⟩,
    ⟨by decide +kernel,
      lweToBFVSlotsResidues_eq (m := 1) 3 3 (fun _ _ => by decide) (fun _ _ _ => ⟨8, by decide⟩)
        expK baby giant ksk0 dS dC cts⟩,
    ⟨by decide +kernel,
      bfvEvalLUTResidues_eq (m := 1) 3 3 3 3 (fun _ _ => by decide) (fun _ _ _ => ⟨8, by decide⟩)
        baby giant ksk0 dS dC bk lksk f expK dS dC ct⟩⟩

-- Boundary agreements: `m = 0, q = 2, n₁ = 1, n₂ = 1` (even `q`), `m = 1, q = 0` with `n₁ = 0`
-- or `n₂ = 0`, and `m = 1, q = 1, n₁ = 1, n₂ = 1`.
private example :
    let k0 : KeySwitchKey (2 ^ 0) 2 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 2 0 := ⟨Fin.elim0⟩
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => 0
    let cts0 : Vector (LWECiphertext (2 ^ 0) 2) (2 ^ 0) := #v[⟨![1], 1⟩]
    let bk0 : Fin 0 → RGSWCiphertext (2 ^ 0) 2 0 := Fin.elim0
    let lk0 : LWEKeySwitchKey (2 ^ 0) 0 2 0 := ⟨fun _ => Fin.elim0⟩
    let ct0 : Ciphertext (2 ^ 0) 2 := ⟨0, 0⟩
    let kZ : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let expZ : ExpandKey 1 1 0 0 := ⟨fun _ => kZ⟩
    let dZ0 : Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 1) := fun _ => Fin.elim0
    let dZ1 : Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 1) := Fin.elim0
    let ctsZ : Vector (LWECiphertext (2 ^ 1) 0) (2 ^ 1) := #v[⟨![0, 0], 0⟩, ⟨![0, 0], 0⟩]
    let bkZ : Fin 0 → RGSWCiphertext (2 ^ 1) 0 0 := Fin.elim0
    let lkZ : LWEKeySwitchKey (2 ^ 1) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let ctZ : Ciphertext (2 ^ 1) 0 := ⟨0, 0⟩
    let k1 : KeySwitchKey (2 ^ 1) 1 0 := ⟨Fin.elim0⟩
    let exp1 : ExpandKey 1 1 1 0 := ⟨fun _ => k1⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ _ => 0
    let cts1 : Vector (LWECiphertext (2 ^ 1) 1) (2 ^ 1) := #v[⟨![0, 0], 0⟩, ⟨![0, 0], 0⟩]
    let bk1 : Fin 0 → RGSWCiphertext (2 ^ 1) 1 0 := Fin.elim0
    let lk1 : LWEKeySwitchKey (2 ^ 1) 0 1 0 := ⟨fun _ => Fin.elim0⟩
    let ct1 : Ciphertext (2 ^ 1) 1 := ⟨0, 0⟩
    lweToBFVSlotsResidues 1 2 0 0 0 0 [] [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[0]]] [[[0]]] (List.ofFn fun r => lweCtResidues (cts0.get r)) =
        ctResidues (lweToBFVSlots 0 0 exp0 ![k0] ![k0] k0 d0 d0 cts0) ∧
      bfvEvalLUTResidues 1 2 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[0]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
        (polyResidues (testPoly (d := 2 ^ 0) (fun _ => (1 : ZMod 2))).coeffs)
        [] [[[0]]] [[[0]]] (ctResidues ct0) =
        ctResidues (bfvEvalLUT 0 0 0 0 ![k0] ![k0] k0 d0 d0 bk0 lk0 (fun _ => (1 : ZMod 2))
          exp0 d0 d0 ct0) ∧
      bfvSlotsToLWEResidues (2 ^ 1) 0 0 0 [] [kskResidues kZ] (kskResidues kZ) [[]] [[]]
        (ctResidues ctZ) =
        List.ofFn (fun r : Fin (2 ^ 1) => lweCtResidues
          ((bfvSlotsToLWE 0 Fin.elim0 ![kZ] kZ dZ0 dZ0 ctZ).get r)) ∧
      lweToBFVSlotsResidues (2 ^ 1) 0 0 0 0 0 (expandKeyResidues expZ) [kskResidues kZ] []
        (kskResidues kZ) [] [] (List.ofFn fun r => lweCtResidues (ctsZ.get r)) =
        ctResidues (lweToBFVSlots 0 0 expZ ![kZ] Fin.elim0 kZ dZ1 dZ1 ctsZ) ∧
      bfvEvalLUTResidues (2 ^ 1) 0 0 0 0 0 0 0 0 0 [] [kskResidues kZ] (kskResidues kZ) [[]] [[]]
        (bkResidues bkZ) (lweKSKResidues lkZ)
        (polyResidues (testPoly (d := 2 ^ 1) (fun _ => (1 : ZMod 0))).coeffs)
        (expandKeyResidues expZ) [[]] [[]] (ctResidues ctZ) =
        ctResidues (bfvEvalLUT 0 0 0 0 Fin.elim0 ![kZ] kZ dZ0 dZ0 bkZ lkZ
          (fun _ => (1 : ZMod 0)) expZ dZ0 dZ0 ctZ) ∧
      bfvSlotsToLWEResidues (2 ^ 1) 1 0 0 [kskResidues k1] [kskResidues k1] (kskResidues k1)
        [[[0, 0]]] [[[0, 0]]] (ctResidues ct1) =
        List.ofFn (fun r => lweCtResidues ((bfvSlotsToLWE 0 ![k1] ![k1] k1 d1 d1 ct1).get r)) ∧
      lweToBFVSlotsResidues (2 ^ 1) 1 0 0 0 0 (expandKeyResidues exp1) [kskResidues k1]
        [kskResidues k1] (kskResidues k1) [[[0, 0]]] [[[0, 0]]]
        (List.ofFn fun r => lweCtResidues (cts1.get r)) =
        ctResidues (lweToBFVSlots 0 0 exp1 ![k1] ![k1] k1 d1 d1 cts1) ∧
      bfvEvalLUTResidues (2 ^ 1) 1 0 0 0 0 0 0 0 0 [kskResidues k1] [kskResidues k1]
        (kskResidues k1) [[[0, 0]]] [[[0, 0]]] (bkResidues bk1) (lweKSKResidues lk1)
        (polyResidues (testPoly (d := 2 ^ 1) (fun _ => (0 : ZMod 1))).coeffs)
        (expandKeyResidues exp1) [[[0, 0]]] [[[0, 0]]] (ctResidues ct1) =
        ctResidues (bfvEvalLUT 0 0 0 0 ![k1] ![k1] k1 d1 d1 bk1 lk1 (fun _ => (0 : ZMod 1))
          exp1 d1 d1 ct1) := by
  intro k0 exp0 d0 cts0 bk0 lk0 ct0 kZ expZ dZ0 dZ1 ctsZ bkZ lkZ ctZ k1 exp1 d1 cts1 bk1 lk1 ct1
  exact ⟨by
      simpa only [Nat.pow_zero, expandKeyResidues, kskFamilyResidues, d0, Negacyclic.coeffs_zero,
        List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Pi.zero_apply] using
        lweToBFVSlotsResidues_eq (m := 0) 0 0 (fun _ _ => by decide) (fun _ _ h => absurd rfl h)
          exp0 ![k0] ![k0] k0 d0 d0 cts0,
    by
      simpa only [Nat.pow_zero, expandKeyResidues, kskFamilyResidues, d0, Negacyclic.coeffs_zero,
        List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Pi.zero_apply] using
        bfvEvalLUTResidues_eq (m := 0) 0 0 0 0 (fun _ _ => by decide) (fun _ _ h => absurd rfl h)
          ![k0] ![k0] k0 d0 d0 bk0 lk0 (fun _ => (1 : ZMod 2)) exp0 d0 d0 ct0,
    by
      simpa only [kskFamilyResidues, dZ0, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero] using
        bfvSlotsToLWEResidues_eq (m := 1) 0 (fun h _ => absurd rfl h)
          Fin.elim0 ![kZ] kZ dZ0 dZ0 ctZ,
    by
      simpa only [kskFamilyResidues, dZ1, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero] using
        lweToBFVSlotsResidues_eq (m := 1) 0 0 (fun _ h => absurd rfl h) (fun _ h _ => absurd rfl h)
          expZ ![kZ] Fin.elim0 kZ dZ1 dZ1 ctsZ,
    by
      simpa only [kskFamilyResidues, dZ0, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero] using
        bfvEvalLUTResidues_eq (m := 1) 0 0 0 0 (fun h _ => absurd rfl h) (fun h _ _ => absurd rfl h)
          Fin.elim0 ![kZ] kZ dZ0 dZ0 bkZ lkZ (fun _ => (1 : ZMod 0)) expZ dZ0 dZ0 ctZ,
    by
      simpa only [kskFamilyResidues, d1, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        bfvSlotsToLWEResidues_eq (m := 1) 0 (fun _ _ => by decide) ![k1] ![k1] k1 d1 d1 ct1,
    by
      simpa only [kskFamilyResidues, d1, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        lweToBFVSlotsResidues_eq (m := 1) 0 0 (fun _ _ => by decide) (fun _ _ _ => ⟨0, by decide⟩)
          exp1 ![k1] ![k1] k1 d1 d1 cts1,
    by
      simpa only [kskFamilyResidues, d1, Negacyclic.coeffs_zero, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Pi.zero_apply] using
        bfvEvalLUTResidues_eq (m := 1) 0 0 0 0 (fun _ _ => by decide) (fun _ _ _ => ⟨0, by decide⟩)
          ![k1] ![k1] k1 d1 d1 bk1 lk1 (fun _ => (0 : ZMod 1)) exp1 d1 d1 ct1⟩

-- Separation counterexample backing `0 < q` in `bfvSlotsToLWEResidues_eq` (`m = 1, q = 0`).
private example :
    let k0 : KeySwitchKey (2 ^ 1) 0 0 := ⟨Fin.elim0⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![0]]
    let ct : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![0, 1], 0⟩
    bfvSlotsToLWEResidues 2 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[1, 0]]] [[[0, 0]]] (ctResidues ct) ≠
      List.ofFn fun r => lweCtResidues ((bfvSlotsToLWE 0 ![k0] ![k0] k0 d1 d0 ct).get r) := by
  intro k0 d1 d0 ct h
  have hm := congrArg (fun l : List (List ℕ × ℕ) => (l.getD 0 ([], 0)).1.getD 1 0) h
  have hL : ((bfvSlotsToLWEResidues 2 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
      [[[1, 0]]] [[[0, 0]]] (ctResidues ct)).getD 0 ([], 0)).1.getD 1 0 = 0 := by decide +kernel
  have hR : ((List.ofFn fun r =>
      lweCtResidues ((bfvSlotsToLWE 0 ![k0] ![k0] k0 d1 d0 ct).get r)).getD 0 ([], 0)).1.getD 1 0 =
      1 := by
    simp [bfvSlotsToLWE, Vector.get_ofFn, materializeLWECt_eq, materializeCiphertext_eq,
      lweCtResidues, polyResidues, sampleExtractAt, sampleExtract_mask, fullLinear, bsgsDiag,
      rotStep, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      Ciphertext.mulConst, d1, d0, ct, k0]
  rw [hL, hR] at hm
  omega

-- Separation counterexample backing `0 < q` in `lweToBFVSlotsResidues_eq` (`m = 0, q = 0`).
private example :
    let k0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let dm : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![-1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![0]]
    let cts : Vector (LWECiphertext (2 ^ 0) 0) (2 ^ 0) := #v[⟨![0], 1⟩]
    lweToBFVSlotsResidues 1 0 0 0 0 0 (expandKeyResidues exp0) [kskResidues k0] [kskResidues k0]
        (kskResidues k0) [[[-1]]] [[[0]]] (List.ofFn fun r => lweCtResidues (cts.get r)) ≠
      ctResidues (lweToBFVSlots 0 0 exp0 ![k0] ![k0] k0 dm d0 cts) := by
  intro k0 exp0 dm d0 cts h
  have hb := congrArg (fun p : List ℕ × List ℕ => p.2.getD 0 0) h
  have hL : (lweToBFVSlotsResidues 1 0 0 0 0 0 (expandKeyResidues exp0) [kskResidues k0]
      [kskResidues k0] (kskResidues k0) [[[-1]]] [[[0]]]
      (List.ofFn fun r => lweCtResidues (cts.get r))).2.getD 0 0 = 0 := by decide +kernel
  have hR : (ctResidues (lweToBFVSlots 0 0 exp0 ![k0] ![k0] k0 dm d0 cts)).2.getD 0 0 = 1 := by
    simp [lweToBFVSlots, materializeCiphertext_eq, fullLinear, bsgsDiag, rotStep,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
      packLWEsScaled, packLWEs, packLWEsSparse_eq_traceDown_packTree, traceDown_zero, packTree_zero,
      lweToRLWE, materializeLWECt_eq, ctResidues, polyResidues, dm, d0, cts, k0, exp0]
  rw [hL, hR] at hb
  omega

-- Separation counterexample backing `0 < q` in `bfvEvalLUTResidues_eq` (`m = 0, q = 0`).
private example :
    let k0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let exp0 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := ![![0]]
    let bk0 : Fin 0 → RGSWCiphertext (2 ^ 0) 0 0 := Fin.elim0
    let lk0 : LWEKeySwitchKey (2 ^ 0) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let f0 : ZMod (2 * 2 ^ 0) → ZMod 0 := fun _ => 1
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, 0⟩
    bfvEvalLUTResidues 1 0 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0] (kskResidues k0)
        [[[1]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
        (polyResidues (testPoly f0).coeffs) (expandKeyResidues exp0) [[[1]]] [[[0]]]
        (ctResidues ct0) ≠
      ctResidues (bfvEvalLUT 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0 ct0) := by
  intro k0 exp0 d1 d0 bk0 lk0 f0 ct0 h
  have hb := congrArg (fun p : List ℕ × List ℕ => p.2.getD 0 0) h
  have hL : (bfvEvalLUTResidues 1 0 0 0 0 0 0 0 0 0 [kskResidues k0] [kskResidues k0]
      (kskResidues k0) [[[1]]] [[[0]]] (bkResidues bk0) (lweKSKResidues lk0)
      (polyResidues (testPoly f0).coeffs) (expandKeyResidues exp0) [[[1]]] [[[0]]]
      (ctResidues ct0)).2.getD 0 0 = 0 := by decide +kernel
  have hR : (ctResidues (bfvEvalLUT 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0
      ct0)).2.getD 0 0 = 1 := by
    have hlin0 : fullLinear 0 0 1 1 ![k0] ![k0] k0 d1 d0 ct0 = ⟨0, 0⟩ := by
      apply Ciphertext.ext <;>
        simp [fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
          Ciphertext.mapAut, Ciphertext.mulConst, d1, d0, ct0, k0]
    have hbfv0 : (bfvSlotsToLWE 0 ![k0] ![k0] k0 d1 d0 ct0)[0] = ⟨0, 0⟩ := by
      unfold bfvSlotsToLWE
      dsimp only
      rw [materializeCiphertext_eq, hlin0]
      simp only [Vector.getElem_ofFn, materializeLWECt_eq, sampleExtractAt, ↓reduceIte]
      exact LWECiphertext.ext (funext fun _ => by simp [sampleExtract_mask])
        (by simp [sampleExtract_body])
    have hks0 : lweKeySwitch 0 lk0 ⟨0, 0⟩ = ⟨0, 0⟩ :=
      LWECiphertext.ext (funext fun j => j.elim0) (by simp [lweKeySwitch_body, lk0])
    have hmono : (Negacyclic.negacyclicMonomial (R := ZMod 0) (d := 2 ^ 0) (2 * 2 ^ 0)) = 1 := by
      rw [Negacyclic.negacyclicMonomial_eq_pow]
      exact Negacyclic.negacyclicX_pow_two_mul_d
    have hlut0 :
        (lweEvalLUT 0 0 bk0 lk0 f0 (bfvSlotsToLWE 0 ![k0] ![k0] k0 d1 d0 ct0)[0]).body = 1 := by
      rw [hbfv0]
      unfold lweEvalLUT
      dsimp only
      rw [hks0, blindRotate_eq]
      simp only [Fin.foldl_zero, sampleExtract_body, lweModSwitch_body, ZMod.modulusSwitch,
        ZMod.valMinAbs_zero, Int.cast_zero, mul_zero, round_zero, ZMod.val_zero, Nat.sub_zero]
      rw [hmono, one_mul, coeffs_testPoly]
    have hfull (c : Ciphertext (2 ^ 0) 0) :
        (fullLinear 0 0 1 1 ![k0] ![k0] k0 d1 d0 c).body = c.body := by
      simp [fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
        Ciphertext.mapAut, Ciphertext.mulConst, d1, d0, k0]
    have hpack0 :
        (bfvEvalLUT 0 0 0 0 ![k0] ![k0] k0 d1 d0 bk0 lk0 f0 exp0 d1 d0 ct0).body.coeffs 0 = 1 := by
      unfold bfvEvalLUT lweToBFVSlots
      rw [materializeCiphertext_eq, hfull]
      simp only [packLWEsScaled, packLWEs, packLWEsSparse_eq_traceDown_packTree, Nat.sub_self,
        traceDown_zero, packTree_zero, materializeCiphertext_eq, materializeLWECt_eq, lweToRLWE,
        Fin.val_zero, Negacyclic.coeffs_ofCoeffs, ↓reduceIte, pow_zero, Vector.getElem_ofFn]
      rw [show (1 : ZMod 0)⁻¹ = 1 by decide, one_mul]
      exact hlut0
    rw [ctResidues]
    dsimp only
    rw [polyResidues, List.getD_ofFn_of_lt _ (by decide), show (⟨0, _⟩ : Fin (2 ^ 0)) = 0 from rfl,
      hpack0]
    rfl
  rw [hL, hR] at hb
  omega

-- Separation counterexample backing `Odd q` in `lweToBFVSlotsResidues_eq` (`m = 1, q = 2`).
private example :
    let kz : KeySwitchKey (2 ^ 1) 2 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩]⟩
    let expK : ExpandKey 1 1 2 1 := ⟨![kz]⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 1) := ![![0]]
    let cts : Vector (LWECiphertext (2 ^ 1) 2) (2 ^ 1) := #v[⟨![1, 0], 0⟩, ⟨![0, 0], 0⟩]
    lweToBFVSlotsResidues 2 2 1 1 1 1 (expandKeyResidues expK) [kskResidues kz] [kskResidues kz]
        (kskResidues kz) [[[1, 0]]] [[[0, 0]]] (List.ofFn fun r => lweCtResidues (cts.get r)) ≠
      ctResidues (lweToBFVSlots 1 1 expK ![kz] ![kz] kz d1 d0 cts) := by
  intro kz expK d1 d0 cts h
  have hm := congrArg (fun p : List ℕ × List ℕ => p.1.getD 0 0) h
  have hL : (lweToBFVSlotsResidues 2 2 1 1 1 1 (expandKeyResidues expK) [kskResidues kz]
      [kskResidues kz] (kskResidues kz) [[[1, 0]]] [[[0, 0]]]
      (List.ofFn fun r => lweCtResidues (cts.get r))).1.getD 0 0 = 1 := by decide +kernel
  have hR : (ctResidues (lweToBFVSlots 1 1 expK ![kz] ![kz] kz d1 d0 cts)).1.getD 0 0 = 0 := by
    have hinv : (2 : ZMod 2)⁻¹ = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, ZMod.inv_zero]
    simp [lweToBFVSlots, materializeCiphertext_eq, materializeLWECt_eq, fullLinear, bsgsDiag,
      rotStep, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      Ciphertext.mulConst, packLWEsScaled, packLWEs, packLWEsSparse_eq_traceDown_packTree,
      traceDown_zero, packTree_succ, packTree_zero, packStep, lweToRLWE, hinv, ctResidues,
      polyResidues, d1, d0, cts, kz, expK]
  rw [hL, hR] at hm
  omega

-- Separation counterexample backing `Odd q` in `bfvEvalLUTResidues_eq` (`m = 2, q = 4`).
private example :
    let kz : KeySwitchKey (2 ^ 2) 4 1 := ⟨![⟨0, 0⟩]⟩
    let expK : ExpandKey 2 2 4 1 := ⟨![kz, kz]⟩
    let d1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 2) := ![![1]]
    let d0 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 2) := ![![0]]
    let bk : Fin 1 → RGSWCiphertext (2 ^ 2) 4 1 :=
      ![⟨kz.entries, ![⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩]⟩]
    let lk : LWEKeySwitchKey (2 ^ 2) 1 4 1 :=
      ⟨![![⟨![1], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩], ![⟨![0], 0⟩]]⟩
    let f : ZMod (2 * 2 ^ 2) → ZMod 4 := ![1, 0, 0, 0, 3, 0, 0, 0]
    let ct : Ciphertext (2 ^ 2) 4 := ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩
    bfvEvalLUTResidues 4 4 1 1 1 1 1 1 1 1 [kskResidues kz] [kskResidues kz] (kskResidues kz)
        [[[1, 0, 0, 0]]] [[[0, 0, 0, 0]]] (bkResidues bk) (lweKSKResidues lk)
        (polyResidues (testPoly f).coeffs) (expandKeyResidues expK) [[[1, 0, 0, 0]]]
        [[[0, 0, 0, 0]]] (ctResidues ct) ≠
      ctResidues (bfvEvalLUT 1 1 1 1 ![kz] ![kz] kz d1 d0 bk lk f expK d1 d0 ct) := by
  intro kz expK d1 d0 bk lk f ct h
  have hm := congrArg (fun p : List ℕ × List ℕ => p.1.getD 0 0) h
  have hL : (bfvEvalLUTResidues 4 4 1 1 1 1 1 1 1 1 [kskResidues kz] [kskResidues kz]
      (kskResidues kz) [[[1, 0, 0, 0]]] [[[0, 0, 0, 0]]] (bkResidues bk) (lweKSKResidues lk)
      (polyResidues (testPoly f).coeffs) (expandKeyResidues expK) [[[1, 0, 0, 0]]]
      [[[0, 0, 0, 0]]] (ctResidues ct)).1.getD 0 0 = 1 := by decide +kernel
  have hR : (ctResidues (bfvEvalLUT 1 1 1 1 ![kz] ![kz] kz d1 d0 bk lk f expK d1 d0
      ct)).1.getD 0 0 = 0 := by
    have hinv : (2 ^ 2 : ZMod 4)⁻¹ = 0 := by
      rw [show (2 ^ 2 : ZMod 4) = 0 by decide, ZMod.inv_zero]
    simp [bfvEvalLUT, lweToBFVSlots, bfvSlotsToLWE, materializeCiphertext_eq, materializeLWECt_eq,
      fullLinear, bsgsDiag, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
      Ciphertext.mapAut, Ciphertext.mulConst, packLWEsScaled, packLWEs,
      packLWEsSparse_eq_traceDown_packTree, traceDown_zero, packTree_succ, packTree_zero,
      packStep, lweToRLWE, hinv, ctResidues, polyResidues, d1, d0, bk, lk, f, ct, kz, expK]
  rw [hL, hR] at hm
  omega

end Cslib.Crypto.RLWE.BFVSchemeSwitch
