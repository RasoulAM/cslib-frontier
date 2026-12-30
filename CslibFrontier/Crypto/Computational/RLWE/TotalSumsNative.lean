/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Packed BGV and CKKS Inner Products

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for
`Cslib.Crypto.RLWE.bgvInnerProduct` and `Cslib.Crypto.RLWE.ckksInnerProduct` from
`CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean`, directly composing
`SlotBatching.totalSumResidues`, `KeySwitch.Native.mulRelinResidues`,
`BSGS.Native.totalSumsCtResidues`, and `CKKS.Native.ckksMulRescaleResidues` (background:
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [SmartVercauteren2014]):

1. **BGV packed inner product (`bgvInnerProductResidues`)**: composes `mulRelinResidues` with
   `SlotBatching.totalSumResidues`, agreeing with `bgvInnerProduct` under `0 < q`.
2. **CKKS packed inner product (`ckksInnerProductResidues`)**: composes `ckksMulRescaleResidues`
   with `totalSumsCtResidues`, agreeing unconditionally with `ckksInnerProduct` for all
   `m, q, q', b, ℓ : ℕ` (when `q = 0` or `q' = 0`, `CKKS.rescale` yields `0` and `totalSumsCt`
   fixes `0`).

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses reusing `encCtResidues` and `encKeySwitchKeyResidues`. Only the ring degree `d` uses
unary `encUnary`; `q`, `q'`, `b`, `ℓ`, `rlk`, `rotKeys`, `swapKey`, `ct₁`, and `ct₂` all use binary
encodings. Noise bounds, decryption error bounds, and security reductions belong to
`CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.bgvInnerProductResidues`: native packed BGV homomorphic inner product.
* `Cslib.Crypto.RLWE.ckksInnerProductResidues`: native packed CKKS homomorphic inner product.

## Main results

* `Cslib.Crypto.RLWE.bgvInnerProductResidues_eq`: agreement with `bgvInnerProduct` under `0 < q`.
* `Cslib.Crypto.RLWE.ckksInnerProductResidues_eq`: unconditional agreement with `ckksInnerProduct`
  for all `m, q, q', b, ℓ : ℕ`.
* `Cslib.Crypto.RLWE.computableInPolyTime_bgvInnerProductResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_ckksInnerProductResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.SlotBatching
open Turing.MultiTapeTM

/-! ### 1. Native Packed Inner Product Operations -/

/-- Native residue-list realization of `bgvInnerProduct`: composes `mulRelinResidues` with
`SlotBatching.totalSumResidues`. -/
@[expose] def bgvInnerProductResidues (d q b ℓ : ℕ)
    (rlk : List (List ℕ × List ℕ))
    (rotKeys : List (List (List ℕ × List ℕ)))
    (swapKey : List (List ℕ × List ℕ))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  totalSumResidues d q b ℓ rotKeys swapKey (mulRelinResidues d q b ℓ rlk ct₁ ct₂)

/-- Native residue-list realization of `ckksInnerProduct`: composes `ckksMulRescaleResidues` with
`totalSumsCtResidues`. -/
@[expose] def ckksInnerProductResidues (d q q' b ℓ : ℕ)
    (rlk : List (List ℕ × List ℕ))
    (rotKeys : List (List (List ℕ × List ℕ)))
    (ct₁ ct₂ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  totalSumsCtResidues d q' b ℓ rotKeys (ckksMulRescaleResidues d q q' b ℓ rlk ct₁ ct₂)

/-! ### 2. Exact Semantic Equivalences -/

/-- `bgvInnerProductResidues` agrees with `bgvInnerProduct` on canonical residue representations
whenever `0 < q`. -/
theorem bgvInnerProductResidues_eq {m q ℓ : ℕ} (b : ℕ) (hq : 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : KeySwitchKey (2 ^ m) q ℓ)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) :
    bgvInnerProductResidues (2 ^ m) q b ℓ (kskResidues rlk)
        (List.ofFn fun r => kskResidues (rotKeys r)) (kskResidues swapKey)
        (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (bgvInnerProduct b ℓ rlk rotKeys swapKey ct₁ ct₂) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [bgvInnerProductResidues, mulRelinResidues_eq, bgvInnerProduct, materializeCiphertext_eq]
  exact totalSumResidues_eq b hq rotKeys swapKey _

private theorem totalSumsCt_zero_ct {m q ℓ : ℕ} (b : ℕ) :
    ∀ {k : ℕ} (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ),
      totalSumsCt b ℓ rotKeys 0 = 0
  | 0, _ => rfl
  | k + 1, rotKeys => by
    have hrot0 : rotStep b ℓ (2 ^ k) (rotKeys (Fin.last k)) 0 = 0 := by
      have hdec : ∀ j : Fin ℓ, polyDecomp b ℓ (0 : Negacyclic (ZMod q) (2 ^ m)) j = 0 := fun j => by
        ext i
        simp
      ext <;> simp [rotStep, automorphKeySwitch, keySwitch, keySwitchWith, hdec,
        Ciphertext.mapAut, mapPoly]
    rw [totalSumsCt, totalSumsCt_zero_ct b]
    dsimp only
    rw [hrot0, materializeCiphertext_eq]
    ext <;> simp

/-- `ckksInnerProductResidues` agrees unconditionally with `ckksInnerProduct` on canonical residue
representations for all `m, q, q', b, ℓ : ℕ` (including `q = 0` and `q' = 0`, where `CKKS.rescale`
yields `0` and `totalSumsCt` fixes `0`). -/
theorem ckksInnerProductResidues_eq {m q q' ℓ : ℕ} (b : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) q' ℓ)
    (ct₁ ct₂ : Ciphertext (2 ^ m) q) :
    ckksInnerProductResidues (2 ^ m) q q' b ℓ (kskResidues rlk)
        (List.ofFn fun r => kskResidues (rotKeys r))
        (ctResidues ct₁) (ctResidues ct₂) =
      ctResidues (ckksInnerProduct b ℓ rlk rotKeys ct₁ ct₂) := by
  rw [ckksInnerProductResidues, ckksMulRescaleResidues_eq, ckksInnerProduct,
    materializeCiphertext_eq]
  by_cases hq' : q' = 0
  · subst hq'
    have hres0 : rescale q 0 (mulRelin b ℓ rlk ct₁ ct₂) = 0 := by
      ext i <;> simp [rescale_mask_coeffs, rescale_body_coeffs, ZMod.modulusSwitch]
    simp [hres0, totalSumsCtResidues, totalSumsCt_zero_ct]
  · exact totalSumsCtResidues_eq b (fun _ => Nat.pos_of_ne_zero hq') rotKeys _

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `bgvInnerProductResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `rlk`, `rotKeys`, `swapKey`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_bgvInnerProductResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {rlk swapKey : α → List (List ℕ × List ℕ)}
    {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hswap : ComputableInPolyTime swapKey enc encKeySwitchKeyResidues)
    (hct₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (hct₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bgvInnerProductResidues (d x) (q x) (b x) (ℓ x)
        (rlk x) (rotKeys x) (swapKey x) (ct₁ x) (ct₂ x))
      enc encCtResidues := by
  realize_ppt [bgvInnerProductResidues]

/-- `ckksInnerProductResidues` is computable in polynomial time with unary `d` and binary `q`,
`q'`, `b`, `ℓ`, `rlk`, `rotKeys`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInnerProductResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' b ℓ : α → ℕ}
    {rlk : α → List (List ℕ × List ℕ)}
    {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct₁ ct₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct₁ : ComputableInPolyTime ct₁ enc encCtResidues)
    (hct₂ : ComputableInPolyTime ct₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInnerProductResidues (d x) (q x) (q' x) (b x) (ℓ x)
        (rlk x) (rotKeys x) (ct₁ x) (ct₂ x))
      enc encCtResidues := by
  realize_ppt [ckksInnerProductResidues]

/-! ### 4. Concrete Nonzero, Boundary, and Separation Witnesses -/

-- Active `m = 2` (`d = 4, b = 3, ℓ = 2`) witness pinning computed outputs and exact agreement for
-- `bgvInnerProductResidues` (`q = 17`) and `ckksInnerProductResidues` (`q = 37, q' = 13`).
private example :
    let p17 (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let p37 (a b c e : ℕ) : Negacyclic (ZMod 37) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let p13 (a b c e : ℕ) : Negacyclic (ZMod 13) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let kRlk17 : KeySwitchKey (2 ^ 2) 17 2 :=
      ⟨![⟨p17 1 2 0 3, p17 4 1 2 0⟩, ⟨p17 5 0 1 2, p17 3 6 0 1⟩]⟩
    let kRot17 : KeySwitchKey (2 ^ 2) 17 2 :=
      ⟨![⟨p17 2 3 1 0, p17 6 2 0 4⟩, ⟨p17 1 4 2 3, p17 0 5 3 2⟩]⟩
    let kSwap17 : KeySwitchKey (2 ^ 2) 17 2 :=
      ⟨![⟨p17 3 1 4 2, p17 2 5 1 6⟩, ⟨p17 0 2 3 1, p17 4 0 5 3⟩]⟩
    let kRlk37 : KeySwitchKey (2 ^ 2) 37 2 :=
      ⟨![⟨p37 1 2 0 3, p37 4 1 2 0⟩, ⟨p37 5 0 1 2, p37 3 6 0 1⟩]⟩
    let kRot13 : KeySwitchKey (2 ^ 2) 13 2 :=
      ⟨![⟨p13 2 3 1 0, p13 6 2 0 4⟩, ⟨p13 1 4 2 3, p13 0 5 3 2⟩]⟩
    let c1_17 : Ciphertext (2 ^ 2) 17 := ⟨p17 3 5 7 11, p17 2 13 1 6⟩
    let c2_17 : Ciphertext (2 ^ 2) 17 := ⟨p17 4 1 8 3, p17 9 2 5 7⟩
    let c1_37 : Ciphertext (2 ^ 2) 37 := ⟨p37 3 5 7 11, p37 2 13 1 6⟩
    let c2_37 : Ciphertext (2 ^ 2) 37 := ⟨p37 4 1 8 3, p37 9 2 5 7⟩
    let kRlkL := [([1, 2, 0, 3], [4, 1, 2, 0]), ([5, 0, 1, 2], [3, 6, 0, 1])]
    let kRotL := [([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])]
    let kSwapL := [([3, 1, 4, 2], [2, 5, 1, 6]), ([0, 2, 3, 1], [4, 0, 5, 3])]
    let c1L := ([3, 5, 7, 11], [2, 13, 1, 6])
    let c2L := ([4, 1, 8, 3], [9, 2, 5, 7])
    bgvInnerProductResidues 4 17 3 2 kRlkL [kRotL] kSwapL c1L c2L =
      ([1, 16, 0, 8], [8, 14, 9, 1]) ∧
    ckksInnerProductResidues 4 37 13 3 2 kRlkL [kRotL] c1L c2L =
      ([7, 3, 11, 11], [3, 9, 0, 7]) ∧
    bgvInnerProductResidues 4 17 3 2 kRlkL [kRotL] kSwapL c1L c2L =
      ctResidues (bgvInnerProduct (m := 2) 3 2 kRlk17 ![kRot17] kSwap17 c1_17 c2_17) ∧
    ckksInnerProductResidues 4 37 13 3 2 kRlkL [kRotL] c1L c2L =
      ctResidues (ckksInnerProduct (m := 2) 3 2 kRlk37 ![kRot13] c1_37 c2_37) := by
  intro p17 p37 p13 kRlk17 kRot17 kSwap17 kRlk37 kRot13 c1_17 c2_17 c1_37 c2_37
    kRlkL kRotL kSwapL c1L c2L
  have hbgv := bgvInnerProductResidues_eq (m := 2) (q := 17) 3 (by decide)
    kRlk17 ![kRot17] kSwap17 c1_17 c2_17
  have hckks := ckksInnerProductResidues_eq (m := 2) (q := 37) (q' := 13) 3
    kRlk37 ![kRot13] c1_37 c2_37
  rw [show kskResidues kRlk17 = kRlkL by decide,
    show (List.ofFn fun r => kskResidues (![kRot17] r)) = [kRotL] by decide,
    show kskResidues kSwap17 = kSwapL by decide,
    show ctResidues c1_17 = c1L by decide,
    show ctResidues c2_17 = c2L by decide] at hbgv
  rw [show kskResidues kRlk37 = kRlkL by decide,
    show (List.ofFn fun r => kskResidues (![kRot13] r)) = [kRotL] by decide,
    show ctResidues c1_37 = c1L by decide,
    show ctResidues c2_37 = c2L by decide] at hckks
  exact ⟨by decide +kernel, by decide +kernel, hbgv, hckks⟩

-- Closed boundary witnesses covering `m = 0, 1, 2`, `q = 0, 1`, and `q' = 0` (including nonzero
-- keys and ciphertexts at `m = 2, q = 37, q' = 0` and `m = 2, q = 0, q' = 13`).
private example :
    let p37 (a b c e : ℕ) : Negacyclic (ZMod 37) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let k00 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let k20 : KeySwitchKey (2 ^ 2) 0 1 := ⟨![⟨0, 1⟩]⟩
    let k21 : KeySwitchKey (2 ^ 2) 1 1 := ⟨![⟨0, 0⟩]⟩
    let k213 : KeySwitchKey (2 ^ 2) 13 1 := ⟨![⟨0, 1⟩]⟩
    let k37 : KeySwitchKey (2 ^ 2) 37 1 := ⟨![⟨p37 1 0 0 0, p37 0 2 0 0⟩]⟩
    let c37 : Ciphertext (2 ^ 2) 37 := ⟨p37 3 1 2 0, p37 5 0 1 2⟩
    let c20 : Ciphertext (2 ^ 2) 0 := ⟨1, 1⟩
    bgvInnerProductResidues 4 1 1 1 (kskResidues k21) [kskResidues k21] (kskResidues k21)
        (ctResidues (0 : Ciphertext (2 ^ 2) 1)) (ctResidues (0 : Ciphertext (2 ^ 2) 1)) =
      ctResidues (bgvInnerProduct (m := 2) 1 1 k21 ![k21] k21 0 0) ∧
    ckksInnerProductResidues 1 0 0 0 0 (kskResidues k00) []
        (ctResidues (0 : Ciphertext (2 ^ 0) 0)) (ctResidues (0 : Ciphertext (2 ^ 0) 0)) =
      ctResidues (ckksInnerProduct (m := 0) (q' := 0) 0 0 k00 Fin.elim0 0 0) ∧
    ckksInnerProductResidues 2 37 0 1 1 [([1, 0], [0, 1])] [] ([1, 2], [3, 4]) ([5, 6], [7, 8]) =
      ([0, 0], [0, 0]) ∧
    ckksInnerProductResidues 4 0 0 1 1 (kskResidues k20) [kskResidues k20]
        (ctResidues c20) (ctResidues c20) =
      ctResidues (ckksInnerProduct (m := 2) 1 1 k20 ![k20] c20 c20) ∧
    ckksInnerProductResidues 4 0 13 1 1 (kskResidues k20) [kskResidues k213]
        (ctResidues c20) (ctResidues c20) =
      ctResidues (ckksInnerProduct (m := 2) 1 1 k20 ![k213] c20 c20) ∧
    ckksInnerProductResidues 4 37 0 1 1 (kskResidues k37) [kskResidues k20]
        (ctResidues c37) (ctResidues c37) =
      ctResidues (ckksInnerProduct (m := 2) 1 1 k37 ![k20] c37 c37) ∧
    ckksInnerProductResidues 4 1 1 1 1 (kskResidues k21) [kskResidues k21]
        (ctResidues (0 : Ciphertext (2 ^ 2) 1)) (ctResidues (0 : Ciphertext (2 ^ 2) 1)) =
      ctResidues (ckksInnerProduct (m := 2) 1 1 k21 ![k21] 0 0) := by
  intro p37 k00 k20 k21 k213 k37 c37 c20
  exact ⟨bgvInnerProductResidues_eq (m := 2) 1 (by decide) k21 ![k21] k21 0 0,
    by simpa using ckksInnerProductResidues_eq (m := 0) (q := 0) (q' := 0) 0 k00 Fin.elim0 0 0,
    by decide,
    by simpa using ckksInnerProductResidues_eq (m := 2) (q := 0) (q' := 0) 1 k20 ![k20] c20 c20,
    by simpa using ckksInnerProductResidues_eq (m := 2) (q := 0) (q' := 13) 1 k20 ![k213] c20 c20,
    by simpa using ckksInnerProductResidues_eq (m := 2) (q := 37) (q' := 0) 1 k37 ![k20] c37 c37,
    by simpa using ckksInnerProductResidues_eq (m := 2) (q := 1) (q' := 1) 1 k21 ![k21] 0 0⟩

-- Concrete `≠` separation for the kept `0 < q` guard on `bgvInnerProductResidues_eq` at
-- `(m = 0, q = 0)`.
private example :
    let rlk : KeySwitchKey (2 ^ 0) 0 1 := ⟨![⟨1, 0⟩]⟩
    let swapKey : KeySwitchKey (2 ^ 0) 0 1 := ⟨![⟨0, 0⟩]⟩
    let ct : Ciphertext (2 ^ 0) 0 := ⟨1, 0⟩
    bgvInnerProductResidues 1 0 1 1 (kskResidues rlk) [] (kskResidues swapKey)
        (ctResidues ct) (ctResidues ct) ≠
      ctResidues (bgvInnerProduct (m := 0) 1 1 rlk Fin.elim0 swapKey ct ct) := by
  intro rlk swapKey ct h
  have hmask := congrArg (fun p => p.1.getD 0 0) h
  have hl : (bgvInnerProductResidues 1 0 1 1 (kskResidues rlk) [] (kskResidues swapKey)
      (ctResidues ct) (ctResidues ct)).1.getD 0 0 = 0 := by
    rw [show kskResidues rlk = [([1], [0])] by decide,
      show kskResidues swapKey = [([0], [0])] by decide,
      show ctResidues ct = ([1], [0]) by decide]
    decide
  have hr : (ctResidues (bgvInnerProduct (m := 0) 1 1 rlk Fin.elim0 swapKey ct ct)).1.getD 0 0 =
      1 := by
    have hmul : mulRelin (d := 2 ^ 0) 1 1 rlk ct ct = ⟨1, 0⟩ := by
      ext i
      · fin_cases i
        simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith, ct, rlk]
      · fin_cases i
        simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith, ct, rlk]
    have hone : (bgvInnerProduct (m := 0) 1 1 rlk Fin.elim0 swapKey ct ct).mask.coeffs 0 = 1 := by
      simp [bgvInnerProduct, materializeCiphertext_eq, hmul, SlotBatching.totalSum,
        SlotBatching.rowSum, automorphKeySwitch, keySwitch, keySwitchWith, swapKey,
        Ciphertext.mapAut, mapPoly]
    simp [ctResidues, polyResidues, hone]
  rw [hl, hr] at hmask
  exact absurd hmask (by decide)

end Cslib.Crypto.RLWE
