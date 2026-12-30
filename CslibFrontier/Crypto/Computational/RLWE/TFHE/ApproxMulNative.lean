/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMul
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Approximate-Multiplication TFHE Bootstrapping

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
higher-order `Turing.MultiTapeTM.ComputableInPolyTime` witnesses parameterized by an arbitrary
integer polynomial multiplier `mulRes : List ℤ → List ℤ → List ℤ` for
`CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMul.lean` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Approximate key-switching, RGSW external product, and CMux (`approxKeySwitchResidues`,
   `approxRgswExtProdResidues`, `approxRgswCMuxResidues`)**: reuses `polyDecompResidues` with
   length capped at `min ksk.length ℓ`, lifts digits to `ℤ`, center-lifts key entries via
   `valMinAbsResidue`, invokes `mulRes`, reduces each product modulo `q`, and folds terms with
   `ctAddResidues q` (returning `([], [])` when `d = 0` or `q = 0`).
2. **Approximate blind rotation and programmable bootstrapping (`approxBlindRotateResidues`,
   `approxPBSResidues`)**: directly reuses `blindRotateAccWithResidues`, `lweModSwitchResidues`,
   `sampleExtractResidues`, and `lweKeySwitchResidues` with output dimension `ct.1.length`.

## Scope

This module supplies native residue-list arithmetic and higher-order polynomial-time Turing machine
witnesses reusing `encCtResidues`, `encLWECtResidues`, `encLWEKSKResidues`, `encRGSWResidues`,
`encBKResidues`, and `encIntBin`. Only the ring degree `d` uses unary `encUnary`; `q`, `b`, `b_g`,
`b_ks`, `ℓ`, `ℓ_ks`, keys, `lut`, and ciphertexts all use binary encodings (with `n` derived from
`ct.1.length`). Rounding-error and bootstrapping correctness proofs belong to
`CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMul.lean`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encIntPolyPair`: framed binary encoding for pairs of integer polynomials.
* `Cslib.Crypto.RLWE.TFHE.approxKeySwitchResidues`: native approximate RLWE key-switching.
* `Cslib.Crypto.RLWE.TFHE.approxRgswExtProdResidues`: native approximate RGSW external product.
* `Cslib.Crypto.RLWE.TFHE.approxRgswCMuxResidues`: native approximate homomorphic CMux gate.
* `Cslib.Crypto.RLWE.TFHE.approxBlindRotateResidues`: native approximate blind rotation.
* `Cslib.Crypto.RLWE.TFHE.approxPBSResidues`: native approximate programmable bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.approxKeySwitchResidues_eq`: agreement under `d ≠ 0 → 0 < q` (with
  `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.approxRgswExtProdResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.approxRgswCMuxResidues_eq`: agreement under `d ≠ 0 → ℓ ≠ 0 → 0 < q`
  (with `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.approxBlindRotateResidues_eq`: agreement under `d ≠ 0 → 0 < q` (with
  `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 → n ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.approxPBSResidues_eq`: agreement with `approxPBS` under `[NeZero d]`
  and `0 < q` (with `hmul` guarded by `ℓ ≠ 0 → n ≠ 0 →`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxKeySwitchResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxRgswExtProdResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxRgswCMuxResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_approxPBSResidues`: higher-order polynomial-time
  Turing machine witnesses with unary `d`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Approximate-Multiplication TFHE Operations -/

/-- Framed binary encoding for a pair of integer coefficient lists `(p, q) : List ℤ × List ℤ`. -/
abbrev encIntPolyPair : (List ℤ × List ℤ) ↪ List Bool :=
  encProd (encList encIntBin) (encList encIntBin)

/-- Native base-`2 ^ b` approximate RLWE key-switching parameterized by an integer polynomial
multiplier `mulRes : List ℤ → List ℤ → List ℤ`. Reuses `polyDecompResidues` capped at
`min ksk.length ℓ`, center-lifts key entries via `valMinAbsResidue`, reduces each product modulo
`q`, and accumulates with `ctAddResidues q`, returning `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def approxKeySwitchResidues (d q b ℓ : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    let digits := polyDecompResidues d q b (min ksk.length ℓ) ct.1
    let sum := (digits.zip ksk).foldl
      (fun acc (row, km, kb) =>
        let uZ := row.map Nat.cast
        let kmZ := (padResidues d q km).map (valMinAbsResidue q)
        let kbZ := (padResidues d q kb).map (valMinAbsResidue q)
        let pm := padResidues d q ((mulRes uZ kmZ).map fun z => (z % (q : ℤ)).toNat)
        let pb := padResidues d q ((mulRes uZ kbZ).map fun z => (z % (q : ℤ)).toNat)
        ctAddResidues q acc (pm, pb))
      (List.replicate d 0, List.replicate d 0)
    ctSubResidues q (List.replicate d 0, padResidues d q ct.2) sum

/-- Native approximate RGSW external product built from two `approxKeySwitchResidues` calls. -/
@[expose] def approxRgswExtProdResidues (d q b ℓ : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let p₁ := approxKeySwitchResidues d q b ℓ mulRes C.1 (ct.1, List.replicate d 0)
  let p₂ := approxKeySwitchResidues d q b ℓ mulRes C.2 (ct.2, List.replicate d 0)
  ctAddResidues q (ctNegResidues d q p₁) (ctNegResidues d q p₂)

/-- Native approximate homomorphic CMux gate:
`ct₀ + approxRgswExtProdResidues d q b ℓ mulRes C (ct₁ - ct₀)`. -/
@[expose] def approxRgswCMuxResidues (d q b ℓ : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct₀ ct₁ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctAddResidues q ct₀ (approxRgswExtProdResidues d q b ℓ mulRes C (ctSubResidues q ct₁ ct₀))

/-- Native approximate blind rotation reusing `blindRotateAccWithResidues` with
`approxRgswCMuxResidues`. -/
@[expose] def approxBlindRotateResidues (d q b_g ℓ : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  blindRotateAccWithResidues d q (approxRgswCMuxResidues d q b_g ℓ mulRes) bk a b
    (List.replicate d 0, tv)

/-- Native end-to-end approximate programmable bootstrapping: `lweModSwitchResidues` to `2 * d`,
`approxBlindRotateResidues` on `lut`, `sampleExtractResidues`, and `lweKeySwitchResidues` to
output dimension `ct.1.length`. -/
@[expose] def approxPBSResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let acc := approxBlindRotateResidues d q b_g ℓ mulRes bk ct_ms.1 ct_ms.2 lut
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

private theorem foldl_ctAddResidues_eq {d q : ℕ} [NeZero q]
    (l : List (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d))
    (m b : Negacyclic (ZMod q) d) :
    (l.map fun p => (polyResidues p.1.coeffs, polyResidues p.2.coeffs)).foldl (ctAddResidues q)
        (polyResidues m.coeffs, polyResidues b.coeffs) =
      (polyResidues (m + (l.map Prod.fst).sum).coeffs,
       polyResidues (b + (l.map Prod.snd).sum).coeffs) := by
  have aux (xs : List (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d))
      (am ab : Negacyclic (ZMod q) d) :
      (xs.map fun p => (polyResidues p.1.coeffs, polyResidues p.2.coeffs)).foldl (ctAddResidues q)
          (polyResidues am.coeffs, polyResidues ab.coeffs) =
        (((xs.map Prod.fst).map fun p => polyResidues p.coeffs).foldl (addResidues q)
            (polyResidues am.coeffs),
         ((xs.map Prod.snd).map fun p => polyResidues p.coeffs).foldl (addResidues q)
            (polyResidues ab.coeffs)) := by
    induction xs generalizing am ab with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.foldl_cons, ctAddResidues, addResidues_polyResidues,
        ← Negacyclic.coeffs_add]
      exact ih (am + p.1) (ab + p.2)
  rw [aux, foldl_addResidues_eq _ (fun _ _ => NeZero.pos q),
    foldl_addResidues_eq _ (fun _ _ => NeZero.pos q)]

private theorem approxKS_foldl_eq {d q ℓ : ℕ} [NeZero q] (hq : d ≠ 0 → 0 < q) (hd : d ≠ 0)
    (hℓ : ℓ ≠ 0) (b : ℕ) (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : d ≠ 0 → ℓ ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    ((polyDecompResidues d q b (min (kskResidues ksk).length ℓ) (polyResidues ct.mask.coeffs)).zip
        (kskResidues ksk)).foldl
      (fun acc (row, km, kb) =>
        let uZ := row.map Nat.cast
        let kmZ := (padResidues d q km).map (valMinAbsResidue q)
        let kbZ := (padResidues d q kb).map (valMinAbsResidue q)
        ctAddResidues q acc
          (padResidues d q ((mulRes uZ kmZ).map fun z => (z % (q : ℤ)).toNat),
           padResidues d q ((mulRes uZ kbZ).map fun z => (z % (q : ℤ)).toNat)))
      (List.replicate d 0, List.replicate d 0) =
    (polyResidues (∑ j : Fin ℓ, (castPoly (q := q)
        (mul (polyDecomp b ℓ ct.mask j) (centerLiftPoly (ksk.entries j).mask)))).coeffs,
     polyResidues (∑ j : Fin ℓ, (castPoly (q := q)
        (mul (polyDecomp b ℓ ct.mask j) (centerLiftPoly (ksk.entries j).body)))).coeffs) := by
  have hcl (p : Negacyclic (ZMod q) d) :
      (padResidues d q (polyResidues p.coeffs)).map (valMinAbsResidue q) =
        List.ofFn (centerLiftPoly p).coeffs := by
    rw [padResidues_polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      simp [Function.comp_apply, valMinAbsResidue_val, coeffs_centerLiftPoly]
  have huZ (j : Fin ℓ) :
      (polyResidues (castPoly (q := q) (polyDecomp b ℓ ct.mask j)).coeffs).map Nat.cast =
        List.ofFn (polyDecomp b ℓ ct.mask j).coeffs := by
    rw [polyResidues, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    have hlt : (ct.mask.coeffs i).val / 2 ^ (j.val * b) % 2 ^ b < q :=
      lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _))
    simp only [Function.comp_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
      coeffs_polyDecomp, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
  let terms : List (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) := List.ofFn fun j : Fin ℓ =>
    (castPoly (q := q) (mul (polyDecomp b ℓ ct.mask j) (centerLiftPoly (ksk.entries j).mask)),
     castPoly (q := q) (mul (polyDecomp b ℓ ct.mask j) (centerLiftPoly (ksk.entries j).body)))
  rw [show (polyDecompResidues d q b (min (kskResidues ksk).length ℓ)
          (polyResidues ct.mask.coeffs)).zip (kskResidues ksk) =
        List.ofFn fun j : Fin ℓ =>
          (polyResidues (castPoly (q := q) (polyDecomp b ℓ ct.mask j)).coeffs,
           ctResidues (ksk.entries j)) by
        rw [show min (kskResidues ksk).length ℓ = ℓ by simp [kskResidues], polyDecompResidues_eq]
        exact List.ext_getElem (by simp [polyVecResidues, kskResidues]) fun _ _ _ => by
          simp [polyVecResidues, kskResidues],
      ← List.foldl_map,
      show ((List.ofFn _).map _) =
        terms.map fun p => (polyResidues p.1.coeffs, polyResidues p.2.coeffs) by
        rw [List.map_ofFn, show terms = List.ofFn _ from rfl, List.map_ofFn]
        refine congrArg List.ofFn <| funext fun j => ?_
        dsimp only [Function.comp_apply, ctResidues]
        rw [huZ j, hcl, hcl, hmul hd hℓ, hmul hd hℓ, intResidues_castPoly hq,
          intResidues_castPoly hq, padResidues_polyResidues, padResidues_polyResidues],
      ← polyResidues_zero (q := q), foldl_ctAddResidues_eq]
  simp [terms, List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- `approxKeySwitchResidues` agrees with `approxKeySwitch` on canonical residue representations
whenever `d ≠ 0 → 0 < q`, with `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 →`. -/
theorem approxKeySwitchResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → 0 < q) (b : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : d ≠ 0 → ℓ ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    approxKeySwitchResidues d q b ℓ mulRes (kskResidues ksk) (ctResidues ct) =
      ctResidues (approxKeySwitch b ℓ mul ksk ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [approxKeySwitchResidues, ctResidues, polyResidues]
  have hqpos : 0 < q := hq hd
  have : NeZero q := ⟨hqpos.ne'⟩
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp only [approxKeySwitchResidues, show (d = 0 || q = 0) = false by simp [hd, hqpos.ne'],
      kskResidues, List.length_ofFn, Nat.min_zero, polyDecompResidues, List.range_zero,
      List.map_nil, List.zip_nil_left, List.foldl_nil, ctResidues, padResidues_polyResidues,
      ← polyResidues_zero (q := q), ctSubResidues, subResidues_polyResidues, approxKeySwitch,
      Finset.univ_eq_empty, Finset.sum_empty, neg_zero, sub_zero]
    exact Prod.ext (congrArg polyResidues (Negacyclic.coeffs_zero).symm) rfl
  rw [approxKeySwitchResidues, show (d = 0 || q = 0) = false by simp [hd, hqpos.ne'],
    ite_eq_right Bool.false_ne_true]
  dsimp only [ctResidues]
  rw [approxKS_foldl_eq hq hd hℓ b mulRes mul hmul ksk ct,
    padResidues_polyResidues, ← polyResidues_zero (q := q), ctSubResidues]
  simp only [subResidues_polyResidues, approxKeySwitch, Negacyclic.coeffs_neg,
    Negacyclic.coeffs_sub]
  refine Prod.ext (congrArg polyResidues ?_) rfl
  ext i
  simp

private theorem approxRgswExtProdResidues_ell_zero (d q b : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) :
    approxRgswExtProdResidues d q b 0 mulRes C ct =
      (List.replicate d 0, List.replicate d 0) := by
  have hks (k : List (List ℕ × List ℕ)) (p : List ℕ) :
      ctNegResidues d q (approxKeySwitchResidues d q b 0 mulRes k (p, List.replicate d 0)) =
        (List.replicate d 0, List.replicate d 0) := by
    by_cases h0 : d = 0 ∨ q = 0
    · rcases h0 with rfl | rfl <;>
        simp [approxKeySwitchResidues, ctNegResidues, padResidues, subResidues]
    · push Not at h0
      have hpad : padResidues d q (List.replicate d 0) = List.replicate d 0 :=
        List.ext_getElem (by simp [padResidues]) fun i hi _ => by
          have hid : i < d := by simpa [padResidues] using hi
          simp [padResidues, hid]
      have hsub : subResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
        List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues]
      simp [approxKeySwitchResidues, h0.1, h0.2, polyDecompResidues, ctNegResidues, ctSubResidues,
        hpad, hsub]
  rw [approxRgswExtProdResidues]
  dsimp only
  rw [hks, hks]
  have hadd : addResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]
  simp [ctAddResidues, hadd]

/-- `approxRgswExtProdResidues` agrees with `approxRgswExtProd` on canonical residue
representations whenever `d ≠ 0 → ℓ ≠ 0 → 0 < q`, with `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 →`. -/
theorem approxRgswExtProdResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 0 < q) (b : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : d ≠ 0 → ℓ ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    approxRgswExtProdResidues d q b ℓ mulRes (rgswResidues C) (ctResidues ct) =
      ctResidues (approxRgswExtProd b ℓ mul C ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [approxRgswExtProdResidues, approxKeySwitchResidues, ctAddResidues, ctNegResidues,
      addResidues, subResidues, padResidues, ctResidues, polyResidues]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [approxRgswExtProdResidues_ell_zero]
    simp [approxRgswExtProd, approxKeySwitch, ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd hℓ).ne'⟩
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    polyResidues_zero.symm
  rw [approxRgswExtProdResidues, rgswResidues, ctResidues]
  dsimp only
  rw [hzero]
  change ctAddResidues q
      (ctNegResidues d q (approxKeySwitchResidues d q b ℓ mulRes
        (kskResidues ⟨C.maskPart⟩) (ctResidues ⟨ct.mask, 0⟩)))
      (ctNegResidues d q (approxKeySwitchResidues d q b ℓ mulRes
        (kskResidues ⟨C.bodyPart⟩) (ctResidues ⟨ct.body, 0⟩))) = _
  rw [approxKeySwitchResidues_eq (fun hd' => hq hd' hℓ) b mulRes mul hmul,
    approxKeySwitchResidues_eq (fun hd' => hq hd' hℓ) b mulRes mul hmul,
    ctNegResidues_eq, ctNegResidues_eq, ctAddResidues_eq, approxRgswExtProd]

/-- `approxRgswCMuxResidues` agrees with `approxRgswCMux` on canonical residue representations
whenever `d ≠ 0 → ℓ ≠ 0 → 0 < q`, with `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 →`. -/
theorem approxRgswCMuxResidues_eq {d q ℓ : ℕ} (hq : d ≠ 0 → ℓ ≠ 0 → 0 < q) (b : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : d ≠ 0 → ℓ ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (C : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q) :
    approxRgswCMuxResidues d q b ℓ mulRes (rgswResidues C) (ctResidues ct₀) (ctResidues ct₁) =
      ctResidues (approxRgswCMux b ℓ mul C ct₀ ct₁) := by
  by_cases hd : d = 0
  · subst hd
    simp [approxRgswCMuxResidues, ctAddResidues, ctSubResidues, addResidues, subResidues,
      ctResidues, polyResidues]
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hadd0 (p : Negacyclic (ZMod q) d) :
        addResidues q (polyResidues p.coeffs) (List.replicate d 0) = polyResidues p.coeffs := by
      refine List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => ?_
      simp only [addResidues, List.getElem_map, List.getElem_zip, List.getElem_replicate,
        polyResidues, List.getElem_ofFn, add_zero]
      cases q with
      | zero => simp
      | succ _ => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    have hct0 : ct₀ + (-{ mask := -0, body := 0 } + -{ mask := -0, body := 0 }) = ct₀ :=
      Ciphertext.ext (by simp) (by simp)
    rw [approxRgswCMuxResidues, approxRgswExtProdResidues_ell_zero, ctAddResidues, ctResidues,
      approxRgswCMux, approxRgswExtProd, approxKeySwitch, approxKeySwitch]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hct0]
    exact Prod.ext (hadd0 ct₀.mask) (hadd0 ct₀.body)
  have : NeZero q := ⟨(hq hd hℓ).ne'⟩
  rw [approxRgswCMuxResidues, ctSubResidues_eq,
    approxRgswExtProdResidues_eq hq b mulRes mul hmul, ctAddResidues_eq, approxRgswCMux]

/-- `approxBlindRotateResidues` agrees with `approxBlindRotate` on canonical residue
representations whenever `d ≠ 0 → 0 < q`, with `hmul` guarded by `d ≠ 0 → ℓ ≠ 0 → n ≠ 0 →`. -/
theorem approxBlindRotateResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → 0 < q) (b_g : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : d ≠ 0 → ℓ ≠ 0 → n ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    approxBlindRotateResidues d q b_g ℓ mulRes (bkResidues bk) (polyResidues a) b.val
        (polyResidues tv.coeffs) =
      ctResidues (approxBlindRotate b_g mul bk a b tv) := by
  by_cases hd : d = 0
  · subst hd
    simp [approxBlindRotateResidues, blindRotateAccWithResidues, ctResidues, polyResidues]
  have hqpos : 0 < q := hq hd
  have : NeZero q := ⟨hqpos.ne'⟩
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    polyResidues_zero.symm
  by_cases hn : n = 0
  · subst hn
    have : NeZero (2 * d) := ⟨by omega⟩
    rw [approxBlindRotateResidues, blindRotateAccWithResidues,
      show (d = 0 || q = 0) = false by simp [hd, hqpos.ne'], ite_eq_right Bool.false_ne_true,
      Nat.mod_eq_of_lt (ZMod.val_lt b),
      show (List.replicate d 0, polyResidues tv.coeffs) = ctResidues ⟨0, tv⟩ by
        rw [ctResidues, hzero],
      ctMonomialMulResidues_eq]
    simp [bkResidues, polyResidues, approxBlindRotate, blindRotateAccWith_eq]
  rw [approxBlindRotateResidues, hzero]
  exact blindRotateAccWithResidues_eq hq (approxRgswCMuxResidues d q b_g ℓ mulRes)
    (approxRgswCMux b_g ℓ mul)
    (fun hd' => approxRgswCMuxResidues_eq (fun _ _ => hq hd') b_g mulRes mul
      (fun hd'' hℓ' => hmul hd'' hℓ' hn))
    bk a b ⟨0, tv⟩

/-- `approxPBSResidues` agrees with `approxPBS` on canonical residue representations under
`[NeZero d]` and `0 < q`, with `hmul` guarded by `ℓ ≠ 0 → n ≠ 0 →`. -/
theorem approxPBSResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (hq : 0 < q) (b_g b_ks : ℕ)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : ℓ ≠ 0 → n ≠ 0 → ∀ x y : Negacyclic ℤ d,
      mulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (mul x y).coeffs)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    approxPBSResidues d q b_g b_ks ℓ ℓ_ks mulRes (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (approxPBS b_g b_ks mul bk ksk f ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlen : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [approxPBSResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues,
    approxBlindRotateResidues_eq (fun _ => hq) b_g mulRes mul (fun _ => hmul),
    sampleExtractResidues_eq, lweKeySwitchResidues_eq, approxPBS]

/-! ### 3. Higher-Order Polynomial-Time Turing Machine Witnesses -/

private theorem approxRgswCMuxResidues_bounds (d q b ℓ : ℕ) (hq : q ≠ 0)
    (mulRes : List ℤ → List ℤ → List ℤ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct₀ ct₁ : List ℕ × List ℕ)
    (h₀ : ct₀.1.length ≤ d ∧ ct₀.2.length ≤ d) :
    let out := approxRgswCMuxResidues d q b ℓ mulRes C ct₀ ct₁
    out.1.length ≤ d ∧ out.2.length ≤ d ∧
      (∀ r ∈ out.1, r < q) ∧ (∀ r ∈ out.2, r < q) := by
  have hadd (l₁ l₂ : List ℕ) (h₁ : l₁.length ≤ d) :
      (addResidues q l₁ l₂).length ≤ d ∧ ∀ r ∈ addResidues q l₁ l₂, r < q :=
    ⟨by simp only [addResidues, List.length_map, List.length_zip]
        exact (Nat.min_le_left _ _).trans h₁,
     fun r hr => by
       rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
       exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩
  let ext := approxRgswExtProdResidues d q b ℓ mulRes C (ctSubResidues q ct₁ ct₀)
  have h1 := hadd ct₀.1 ext.1 h₀.1
  have h2 := hadd ct₀.2 ext.2 h₀.2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- `approxKeySwitchResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `ksk`, and `ct`, for any polynomial-time integer polynomial multiplier `mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_approxKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {mulRes : List ℤ → List ℤ → List ℤ}
    {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hmul : ComputableInPolyTime (fun p : List ℤ × List ℤ => mulRes p.1 p.2)
      encIntPolyPair (encList encIntBin))
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => approxKeySwitchResidues (d x) (q x) (b x) (ℓ x) mulRes (ksk x) (ct x))
      enc encCtResidues := by
  have := hmul
  let encItem := encProd (encList encNat) encCtResidues
  let init (x : α) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then ([], []) else (List.replicate (d x) 0, List.replicate (d x) 0)
  let step (x : α) (acc : List ℕ × List ℕ) (e : List ℕ × (List ℕ × List ℕ)) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then ([], [])
    else
      let uZ := e.1.map Nat.cast
      let pm := padResidues (d x) (q x)
        ((mulRes uZ ((padResidues (d x) (q x) e.2.1).map (valMinAbsResidue (q x)))).map
          fun z => (z % (q x : ℤ)).toNat)
      let pb := padResidues (d x) (q x)
        ((mulRes uZ ((padResidues (d x) (q x) e.2.2).map (valMinAbsResidue (q x)))).map
          fun z => (z % (q x : ℤ)).toNat)
      ctAddResidues (q x) acc (pm, pb)
  let inv (x : α) (acc : List ℕ × List ℕ) : Prop :=
    acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)
  have hlt {q : ℕ} (hq0 : q ≠ 0) {l₁ l₂ : List ℕ} {r : ℕ} (hr : r ∈ addResidues q l₁ l₂) :
      r < q :=
    let ⟨_, _, he⟩ := List.mem_map.mp hr
    he ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hfold : ComputableInPolyTime
      (fun x => ((polyDecompResidues (d x) (q x) (b x) (min (ksk x).length (ℓ x)) (ct x).1).zip
          (ksk x)).foldl (step x) (init x)) enc encCtResidues :=
    ComputableInPolyTime.foldlWith_inv (encP := enc) (encA := encItem)
      (encL := encList encItem) (encB := encCtResidues) ComputableInPolyTime.id'
      (by realize_ppt) (by realize_ppt [init]) (by realize_ppt [step]) inv
      (fun x => by
        by_cases h0 : d x = 0 ∨ q x = 0
        · simp [inv, init, h0]
        · push Not at h0
          simp [inv, init, h0.1, h0.2, Nat.pos_of_ne_zero h0.2])
      (fun x acc _ _ hinv => by
        by_cases h0 : d x = 0 ∨ q x = 0
        · simp [inv, step, h0]
        · push Not at h0
          simp only [inv, step, show (d x = 0 || q x = 0) = false by simp [h0.1, h0.2],
            Bool.false_eq_true, ↓reduceIte, ctAddResidues, addResidues, List.length_map,
            List.length_zip]
          exact ⟨(Nat.min_le_left _ _).trans hinv.1, (Nat.min_le_left _ _).trans hinv.2.1,
            fun _ hr => hlt h0.2 hr, fun _ hr => hlt h0.2 hr⟩)
      (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
      (by growth_poly) (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q x) acc hinv)
  have hsub := computableInPolyTime_ctSubResidues hq
    ((by realize_ppt : ComputableInPolyTime (fun x => List.replicate (d x) 0) enc
        (encList encNat)).prod
      (ComputableInPolyTime.padResidues hd hq
        ((ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hct))) hfold
  exact (ComputableInPolyTime.ite' (by realize_ppt :
      ComputableInPolyTime (fun x => (d x == 0) || (q x == 0)) enc encBool)
    (ComputableInPolyTime.const ([], [])) hsub).of_enc_eq fun x => by
      by_cases hd0 : d x = 0 <;> by_cases hq0 : q x = 0 <;>
        simp [approxKeySwitchResidues, init, step, hd0, hq0]

/-- `approxRgswExtProdResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `C`, and `ct`, for any polynomial-time integer polynomial multiplier `mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_approxRgswExtProdResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {mulRes : List ℤ → List ℤ → List ℤ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hmul : ComputableInPolyTime (fun p : List ℤ × List ℤ => mulRes p.1 p.2)
      encIntPolyPair (encList encIntBin))
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => approxRgswExtProdResidues (d x) (q x) (b x) (ℓ x) mulRes (C x) (ct x))
      enc encCtResidues := by
  realize_ppt [approxRgswExtProdResidues]

/-- `approxRgswCMuxResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `C`, `ct₀`, and `ct₁`, for any polynomial-time integer polynomial multiplier `mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_approxRgswCMuxResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {mulRes : List ℤ → List ℤ → List ℤ}
    {C : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct₀ ct₁ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hmul : ComputableInPolyTime (fun p : List ℤ × List ℤ => mulRes p.1 p.2)
      encIntPolyPair (encList encIntBin))
    (hC : ComputableInPolyTime C enc encRGSWResidues)
    (h₀ : ComputableInPolyTime ct₀ enc encCtResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => approxRgswCMuxResidues (d x) (q x) (b x) (ℓ x) mulRes (C x) (ct₀ x) (ct₁ x))
      enc encCtResidues := by
  realize_ppt [approxRgswCMuxResidues]

/-- `approxBlindRotateResidues` is computable in polynomial time with unary `d` and binary `q`,
`b_g`, `ℓ`, `bk`, `a`, `b`, and `tv`, for any polynomial-time integer polynomial multiplier
`mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_approxBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ : α → ℕ} {mulRes : List ℤ → List ℤ → List ℤ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a : α → List ℕ} {b : α → ℕ} {tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hmul : ComputableInPolyTime (fun p : List ℤ × List ℤ => mulRes p.1 p.2)
      encIntPolyPair (encList encIntBin))
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => approxBlindRotateResidues (d x) (q x) (b_g x) (ℓ x) mulRes
        (bk x) (a x) (b x) (tv x))
      enc encCtResidues :=
  computableInPolyTime_blindRotateAccWithResidues hd hq hbk ha hb (by realize_ppt)
    (by realize_ppt)
    (fun x C acc rot _ hq0 hacc _ =>
      approxRgswCMuxResidues_bounds (d x) (q x) (b_g x) (ℓ x) hq0 mulRes C acc rot
        ⟨hacc.1, hacc.2.1⟩)

/-- `approxPBSResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`b_ks`, `ℓ`, `ℓ_ks`, `bk`, `ksk`, `lut`, and `ct`, for any polynomial-time integer polynomial
multiplier `mulRes`. -/
@[fun_prop]
theorem computableInPolyTime_approxPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ} {mulRes : List ℤ → List ℤ → List ℤ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {lut : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hmul : ComputableInPolyTime (fun p : List ℤ × List ℤ => mulRes p.1 p.2)
      encIntPolyPair (encList encIntBin))
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => approxPBSResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x) mulRes
        (bk x) (ksk x) (lut x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [approxPBSResidues]

/-! ### 4. Concrete Witnesses and Guard Separations -/

private def witExactMulRes (xs ys : List ℤ) : List ℤ :=
  (List.range 4).map fun i =>
    ((List.range 4).map fun j =>
      let k := if j ≤ i then i - j else 4 + i - j
      let s : ℤ := if j ≤ i then 1 else -1
      s * xs.getD j 0 * ys.getD k 0).sum

private def witTruncMulRes (xs ys : List ℤ) : List ℤ :=
  (witExactMulRes xs ys).map fun c => c / 2

private def witTruncMul (x y : Negacyclic ℤ 4) : Negacyclic ℤ 4 :=
  Negacyclic.ofCoeffs fun i => (x * y).coeffs i / 2

private theorem witExactMulRes_eq (x y : Negacyclic ℤ 4) :
    witExactMulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) = List.ofFn (x * y).coeffs := by
  refine List.ext_getElem (by simp [witExactMulRes]) fun i hi _ => ?_
  have hi4 : i < 4 := by simpa [witExactMulRes] using hi
  simp only [witExactMulRes, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun j hj _ => ?_)
  have hj4 : j < 4 := by simpa using hj
  by_cases hji : j ≤ i
  · have hsub : i - j < 4 := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hji, ↓reduceIte,
      ↓reduceDIte, List.getD_ofFn_of_lt _ hj4, List.getD_ofFn_of_lt _ hsub, rotMatrix,
      Matrix.of_apply]
    ring
  · have hsub : 4 + i - j < 4 := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hji, ↓reduceIte,
      ↓reduceDIte, List.getD_ofFn_of_lt _ hj4, List.getD_ofFn_of_lt _ hsub, rotMatrix,
      Matrix.of_apply]
    ring

private theorem witTruncMulRes_eq (x y : Negacyclic ℤ 4) :
    witTruncMulRes (List.ofFn x.coeffs) (List.ofFn y.coeffs) =
      List.ofFn (witTruncMul x y).coeffs := by
  rw [witTruncMulRes, witExactMulRes_eq, List.map_ofFn]
  rfl

private def witPoly4 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def witCt4 : Ciphertext 4 17 := ⟨witPoly4 5 12 3 14, witPoly4 1 8 15 4⟩
private def witCt4' : Ciphertext 4 17 := ⟨witPoly4 2 9 11 6, witPoly4 7 13 0 10⟩

private def witKSK4 : KeySwitchKey 4 17 2 :=
  ⟨![⟨witPoly4 1 3 5 7, witPoly4 2 4 6 8⟩, ⟨witPoly4 9 11 13 15, witPoly4 10 12 14 16⟩]⟩

private def witRGSW4 : RGSWCiphertext 4 17 2 :=
  ⟨![⟨witPoly4 1 2 3 4, witPoly4 5 6 7 8⟩, ⟨witPoly4 9 10 11 12, witPoly4 13 14 15 16⟩],
   ![⟨witPoly4 2 3 5 7, witPoly4 11 13 1 4⟩, ⟨witPoly4 6 8 10 12, witPoly4 14 15 0 9⟩]⟩

private def witBK4 : Fin 2 → RGSWCiphertext 4 17 2 :=
  ![witRGSW4,
    ⟨![⟨witPoly4 3 1 4 1, witPoly4 5 9 2 6⟩, ⟨witPoly4 5 3 5 8, witPoly4 9 7 9 3⟩],
     ![⟨witPoly4 2 7 1 8, witPoly4 2 8 1 8⟩, ⟨witPoly4 4 5 9 0, witPoly4 4 5 2 3⟩]⟩]

private def witLWEKSK4 : LWEKeySwitchKey 4 2 17 2 :=
  ⟨![![⟨![1, 2], 3⟩, ⟨![4, 5], 6⟩],
     ![⟨![7, 8], 9⟩, ⟨![10, 11], 12⟩],
     ![⟨![13, 14], 15⟩, ⟨![16, 1], 2⟩],
     ![⟨![3, 4], 5⟩, ⟨![6, 7], 8⟩]]⟩

private def witF4 (x : ZMod (2 * 4)) : ZMod 17 := 2 * (x.val : ZMod 17) + 1
private def witLWECt4 : LWECiphertext 2 17 := ⟨![5, 11], 9⟩
private def witA4 : Fin 2 → ZMod (2 * 4) := ![3, 5]
private def witB4 : ZMod (2 * 4) := 2

private example :
    approxKeySwitchResidues 4 17 2 2 witExactMulRes (kskResidues witKSK4) (ctResidues witCt4) =
        ([4, 12, 5, 3], [14, 6, 0, 11]) ∧
      approxRgswExtProdResidues 4 17 2 2 witExactMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) =
        ([9, 4, 2, 14], [6, 12, 10, 0]) ∧
      approxRgswCMuxResidues 4 17 2 2 witExactMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) (ctResidues witCt4') =
        ([15, 14, 7, 6], [4, 13, 13, 11]) ∧
      approxBlindRotateResidues 4 17 2 2 witExactMulRes (bkResidues witBK4)
          (polyResidues witA4) witB4.val (polyResidues (testPoly witF4).coeffs) =
        ([9, 16, 11, 9], [9, 1, 10, 16]) ∧
      approxPBSResidues 4 17 2 2 2 2 witExactMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) =
        ([6, 9], 13) := by
  decide

private example :
    approxKeySwitchResidues 4 17 2 2 witExactMulRes (kskResidues witKSK4) (ctResidues witCt4) =
        ctResidues (approxKeySwitch 2 2 (· * ·) witKSK4 witCt4) ∧
      approxRgswExtProdResidues 4 17 2 2 witExactMulRes
          (rgswResidues witRGSW4) (ctResidues witCt4) =
        ctResidues (approxRgswExtProd 2 2 (· * ·) witRGSW4 witCt4) ∧
      approxRgswCMuxResidues 4 17 2 2 witExactMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) (ctResidues witCt4') =
        ctResidues (approxRgswCMux 2 2 (· * ·) witRGSW4 witCt4 witCt4') ∧
      approxBlindRotateResidues 4 17 2 2 witExactMulRes (bkResidues witBK4)
          (polyResidues witA4) witB4.val (polyResidues (testPoly witF4).coeffs) =
        ctResidues (approxBlindRotate 2 (· * ·) witBK4 witA4 witB4 (testPoly witF4)) ∧
      approxPBSResidues 4 17 2 2 2 2 witExactMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) =
        lweCtResidues (approxPBS 2 2 (· * ·) witBK4 witLWEKSK4 witF4 witLWECt4) ∧
      approxPBSResidues 4 17 2 2 2 2 witExactMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) =
        pbsResidues 4 17 2 2 2 2 (bkResidues witBK4) (lweKSKResidues witLWEKSK4)
          (polyResidues (testPoly witF4).coeffs) (lweCtResidues witLWECt4) := by
  have hq : 4 ≠ 0 → 0 < 17 := fun _ => by decide
  refine ⟨approxKeySwitchResidues_eq hq 2 _ _ (fun _ _ => witExactMulRes_eq) _ _,
    approxRgswExtProdResidues_eq (fun h _ => hq h) 2 _ _ (fun _ _ => witExactMulRes_eq) _ _,
    approxRgswCMuxResidues_eq (fun h _ => hq h) 2 _ _ (fun _ _ => witExactMulRes_eq) _ _ _,
    approxBlindRotateResidues_eq hq 2 _ _ (fun _ _ _ => witExactMulRes_eq) _ _ _ _,
    approxPBSResidues_eq (by decide) 2 2 _ _ (fun _ _ => witExactMulRes_eq) _ _ _ _, ?_⟩
  decide

private example :
    approxKeySwitchResidues 4 17 2 2 witTruncMulRes (kskResidues witKSK4) (ctResidues witCt4) =
        ([2, 6, 11, 10], [8, 16, 8, 8]) ∧
      approxRgswExtProdResidues 4 17 2 2 witTruncMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) =
        ([12, 10, 0, 15], [11, 14, 4, 16]) ∧
      approxRgswCMuxResidues 4 17 2 2 witTruncMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) (ctResidues witCt4') =
        ([0, 3, 4, 0], [10, 9, 5, 14]) ∧
      approxBlindRotateResidues 4 17 2 2 witTruncMulRes (bkResidues witBK4)
          (polyResidues witA4) witB4.val (polyResidues (testPoly witF4).coeffs) =
        ([9, 13, 13, 8], [6, 15, 11, 5]) ∧
      approxPBSResidues 4 17 2 2 2 2 witTruncMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) =
        ([13, 9], 2) ∧
      approxPBSResidues 4 17 2 2 2 2 witTruncMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) ≠
        pbsResidues 4 17 2 2 2 2 (bkResidues witBK4) (lweKSKResidues witLWEKSK4)
          (polyResidues (testPoly witF4).coeffs) (lweCtResidues witLWECt4) := by
  decide

private example :
    approxKeySwitchResidues 4 17 2 2 witTruncMulRes (kskResidues witKSK4) (ctResidues witCt4) =
        ctResidues (approxKeySwitch 2 2 witTruncMul witKSK4 witCt4) ∧
      approxRgswExtProdResidues 4 17 2 2 witTruncMulRes
          (rgswResidues witRGSW4) (ctResidues witCt4) =
        ctResidues (approxRgswExtProd 2 2 witTruncMul witRGSW4 witCt4) ∧
      approxRgswCMuxResidues 4 17 2 2 witTruncMulRes (rgswResidues witRGSW4)
          (ctResidues witCt4) (ctResidues witCt4') =
        ctResidues (approxRgswCMux 2 2 witTruncMul witRGSW4 witCt4 witCt4') ∧
      approxBlindRotateResidues 4 17 2 2 witTruncMulRes (bkResidues witBK4)
          (polyResidues witA4) witB4.val (polyResidues (testPoly witF4).coeffs) =
        ctResidues (approxBlindRotate 2 witTruncMul witBK4 witA4 witB4 (testPoly witF4)) ∧
      approxPBSResidues 4 17 2 2 2 2 witTruncMulRes (bkResidues witBK4)
          (lweKSKResidues witLWEKSK4) (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues witLWECt4) =
        lweCtResidues (approxPBS 2 2 witTruncMul witBK4 witLWEKSK4 witF4 witLWECt4) := by
  have hq : 4 ≠ 0 → 0 < 17 := fun _ => by decide
  exact ⟨approxKeySwitchResidues_eq hq 2 _ _ (fun _ _ => witTruncMulRes_eq) _ _,
    approxRgswExtProdResidues_eq (fun h _ => hq h) 2 _ _ (fun _ _ => witTruncMulRes_eq) _ _,
    approxRgswCMuxResidues_eq (fun h _ => hq h) 2 _ _ (fun _ _ => witTruncMulRes_eq) _ _ _,
    approxBlindRotateResidues_eq hq 2 _ _ (fun _ _ _ => witTruncMulRes_eq) _ _ _ _,
    approxPBSResidues_eq (by decide) 2 2 _ _ (fun _ _ => witTruncMulRes_eq) _ _ _ _⟩

-- Zero-corner boundaries: `d = 0, q = 0`, `ℓ = 0` at `d = 1, q = 0`, and `ℓ = 0` / `n = 0` at
-- `d = 4, q = 17`.
private example :
    approxKeySwitchResidues 0 0 0 0 (fun _ _ => []) (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 0 0 0))
        (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) = ([], []) ∧
      approxRgswExtProdResidues 0 0 0 0 (fun _ _ => [])
          (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 0 0 0))
          (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) = ([], []) ∧
      approxRgswCMuxResidues 0 0 0 0 (fun _ _ => [])
          (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 0 0 0))
          (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) (ctResidues (⟨0, 0⟩ : Ciphertext 0 0)) =
        ([], []) ∧
      approxBlindRotateResidues 0 0 0 0 (fun _ _ => [])
          (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 0 0 0))
          (polyResidues (Fin.elim0 : Fin 0 → ZMod (2 * 0))) 0
          (polyResidues (0 : Negacyclic (ZMod 0) 0).coeffs) = ([], []) ∧
      approxRgswExtProdResidues 1 0 0 0 (fun _ _ => [])
          (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 1 0 0))
          (ctResidues (⟨0, 1⟩ : Ciphertext 1 0)) =
        ctResidues (approxRgswExtProd 0 0 (· * ·) ⟨Fin.elim0, Fin.elim0⟩
          (⟨0, 1⟩ : Ciphertext 1 0)) ∧
      approxRgswCMuxResidues 1 0 0 0 (fun _ _ => [])
          (rgswResidues (⟨Fin.elim0, Fin.elim0⟩ : RGSWCiphertext 1 0 0))
          (ctResidues (⟨0, 1⟩ : Ciphertext 1 0)) (ctResidues (⟨1, 0⟩ : Ciphertext 1 0)) =
        ctResidues (approxRgswCMux 0 0 (· * ·) ⟨Fin.elim0, Fin.elim0⟩
          (⟨0, 1⟩ : Ciphertext 1 0) (⟨1, 0⟩ : Ciphertext 1 0)) ∧
      approxKeySwitchResidues 4 17 2 0 witExactMulRes
          (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 4 17 0)) (ctResidues witCt4) =
        ctResidues (approxKeySwitch 2 0 (· * ·) ⟨Fin.elim0⟩ witCt4) ∧
      approxPBSResidues 4 17 2 2 0 0 witExactMulRes
          (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 4 17 0))
          (lweKSKResidues (⟨fun _ => Fin.elim0⟩ : LWEKeySwitchKey 4 0 17 0))
          (polyResidues (testPoly witF4).coeffs)
          (lweCtResidues (⟨Fin.elim0, 5⟩ : LWECiphertext 0 17)) =
        lweCtResidues (approxPBS 2 2 (· * ·) (Fin.elim0 : Fin 0 → RGSWCiphertext 4 17 0)
          ⟨fun _ => Fin.elim0⟩ witF4 ⟨Fin.elim0, 5⟩) := by
  have hq : 4 ≠ 0 → 0 < 17 := fun _ => by decide
  refine ⟨rfl, rfl, rfl, rfl,
    approxRgswExtProdResidues_eq (fun _ h => absurd rfl h) 0 _ _ (fun _ h => absurd rfl h) _ _,
    approxRgswCMuxResidues_eq (fun _ h => absurd rfl h) 0 _ _ (fun _ h => absurd rfl h) _ _ _,
    approxKeySwitchResidues_eq hq 2 _ _ (fun _ h => absurd rfl h) _ _,
    approxPBSResidues_eq (by decide) 2 2 _ _ (fun h _ => absurd rfl h) _ _ _ _⟩

-- Guard separations at `d = 1, q = 0` (`ℓ = 0` for KS/BR, `ℓ = 1` for RGSW/CMux, `n = 0` for PBS).
private example :
    approxKeySwitchResidues 1 0 0 0 (fun _ _ => [])
        (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 1 0 0))
        (ctResidues (⟨0, 0⟩ : Ciphertext 1 0)) ≠
      ctResidues (approxKeySwitch 0 0 (· * ·) ⟨Fin.elim0⟩ (⟨0, 0⟩ : Ciphertext 1 0)) ∧
    approxRgswExtProdResidues 1 0 1 1 (fun _ _ => [])
        (rgswResidues (⟨![⟨1, 1⟩], ![⟨0, 0⟩]⟩ : RGSWCiphertext 1 0 1))
        (ctResidues (⟨1, 0⟩ : Ciphertext 1 0)) ≠
      ctResidues (approxRgswExtProd 1 1 (· * ·)
        (⟨![⟨1, 1⟩], ![⟨0, 0⟩]⟩ : RGSWCiphertext 1 0 1) (⟨1, 0⟩ : Ciphertext 1 0)) ∧
    approxRgswCMuxResidues 1 0 1 1 (fun _ _ => [])
        (rgswResidues (⟨![⟨1, 1⟩], ![⟨0, 0⟩]⟩ : RGSWCiphertext 1 0 1))
        (ctResidues (⟨0, 0⟩ : Ciphertext 1 0)) (ctResidues (⟨1, 0⟩ : Ciphertext 1 0)) ≠
      ctResidues (approxRgswCMux 1 1 (· * ·)
        (⟨![⟨1, 1⟩], ![⟨0, 0⟩]⟩ : RGSWCiphertext 1 0 1)
        (⟨0, 0⟩ : Ciphertext 1 0) (⟨1, 0⟩ : Ciphertext 1 0)) ∧
    approxBlindRotateResidues 1 0 0 0 (fun _ _ => [])
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 1 0 0))
        (polyResidues (Fin.elim0 : Fin 0 → ZMod (2 * 1))) 0
        (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs) ≠
      ctResidues (approxBlindRotate 0 (· * ·) (Fin.elim0 : Fin 0 → RGSWCiphertext 1 0 0)
        (Fin.elim0 : Fin 0 → ZMod (2 * 1)) (0 : ZMod (2 * 1)) (0 : Negacyclic (ZMod 0) 1)) ∧
    approxPBSResidues 1 0 0 0 0 0 (fun _ _ => [])
        (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext 1 0 0))
        (lweKSKResidues (⟨fun _ => Fin.elim0⟩ : LWEKeySwitchKey 1 0 0 0))
        (polyResidues (testPoly (d := 1) (q := 0) (fun _ => (1 : ZMod 0))).coeffs)
        (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)) ≠
      lweCtResidues (approxPBS (d := 1) (q := 0) 0 0 (· * ·)
        (Fin.elim0 : Fin 0 → RGSWCiphertext 1 0 0) ⟨fun _ => Fin.elim0⟩
        (fun _ => (1 : ZMod 0)) ⟨Fin.elim0, 0⟩) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun p => p.1.length) h
    simp [approxKeySwitchResidues, ctResidues, polyResidues] at this
  · exact absurd (congrArg Prod.snd h) (by decide)
  · exact absurd (congrArg Prod.snd h) (by decide)
  · have := congrArg (fun p => p.1.length) h
    simp [approxBlindRotateResidues, blindRotateAccWithResidues, ctResidues, polyResidues] at this
  · have := congrArg Prod.snd h
    exact (by simp [ZMod.modulusSwitch] :
      0 ≠ ((-1 : ZMod 0) ^
        (2 - (ZMod.modulusSwitch 2 (0 : ZMod 0)).val +
          if (2 - (ZMod.modulusSwitch 2 (0 : ZMod 0)).val) % 1 = 0 then 0 else 1)).val) (by
      simpa [approxPBSResidues, approxBlindRotateResidues, blindRotateAccWithResidues,
        lweKeySwitchResidues, sampleExtractResidues, sampleExtractAtResidues, lweCtResidues,
        approxPBS, approxBlindRotate, blindRotateAccWith_eq, lweKeySwitch_body, sampleExtract_body,
        Ciphertext.mulConst, lweModSwitch_body, testPoly,
        Negacyclic.coeffs_negacyclicMonomial_mul] using this)

end Cslib.Crypto.RLWE.TFHE
