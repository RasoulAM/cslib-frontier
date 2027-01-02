/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinearNative
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Conv2D
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key Homomorphic 2D Convolution

Provides full-input polynomial-time native residue-list realizations, semantic equivalences under
zero-collapse guards, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses,
and active/boundary/guard-separation witnesses for the depth-0 packed multi-key 2D
cross-correlation in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Conv2D.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Core multi-key 2D convolution (`mkSlotConv2DResidues`)**: returns the zero ciphertext when
   `q = 0`, and otherwise iterates linearly via `zip` and `take` (no `.getD` indexing) over active
   offsets `(dr, dc)` with `dr < H ∧ dc < W`, calling `mkRotStepResidues` at shift `dr * W + dc`
   (skipping key switching at `(0, 0)`) and `mkMulConstResidues` with modulo-`q` integer masks,
   then sums masks and body via `addResidues` folds.
2. **End-to-end distributed decryption pipelines (`mkSlotConv2DPartialsResidues`,
   `mkSlotConv2DCombineResidues`, `mkSlotConv2DBFVDecryptResidues`,
   `mkSlotConv2DBGVDecryptResidues`)**: composes `mkSlotConv2DResidues` with `mkPartialsZip`,
   `mkCombineResidues`, `mkBFVDecryptResidues`, and `mkBGVDecryptResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`.

## Scope

All native definitions are computable, reuse `MKCtResidues`, `encMKCtResidues`,
`encMKRotKeyTable`, `encIntPolyList`, `mkSumCtResidues`, `mkRotStepResidues`, `mkMulConstResidues`,
`mkPartialsZip`, `mkCombineResidues`, `mkBFVDecryptResidues`, and `mkBGVDecryptResidues`, and
define `encMKConv2DRotKeys` for 2D kernel tables of per-party rotation keys. Only ring degree `d`
uses unary `encUnary`; party count `n` and kernel dimensions `kH` and `kW` are derived from list
lengths, while grid dimensions `H` and `W`, moduli `t` and `q`, scale `η`, gadget parameters `b`
and `ℓ`, keys, integer masks, ciphertexts, shares, and smudging noise lists use binary encodings
(`encNat` / `encIntBin`).

`mkSlotConv2DBFVDecryptResidues_eq` holds unconditionally for all `m, n, t, q, b, ℓ, H, W, kH, kW`
(including `q = 0`, `t ∈ {0, 1}`, `m = 0`, `n = 0`, and empty active sets). The other four carry
zero-collapse `0 < q` guards:
* `mkSlotConv2DResidues_eq`: `slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`.
* `mkSlotConv2DPartialsResidues_eq`:
  `n ≠ 0 → (slotConv2DActiveCount H W kH kW ≠ 0 ∨ η ≠ 0) → 0 < q`.
* `mkSlotConv2DCombineResidues_eq`:
  `(slotConv2DActiveCount H W kH kW ≠ 0 ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`.
* `mkSlotConv2DBGVDecryptResidues_eq`:
  `t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`.

Noise bounds, CRT slot batching correctness, CKKS canonical-embedding error bounds, smudging
simulation, and computational RLWE security reductions live in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Conv2D.lean`. Headline theorems are registered
in `CslibFrontierResults.Entries.MultiKeyConv2DNative`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.encMKConv2DRotKeys`: binary encoding of a 2D kernel table of
  per-party rotation keys (`encList encMKRotKeyTable`).
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DResidues`: native residue-list realization of
  `mkSlotConv2D`.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DPartialsResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBGVDecryptResidues`: end-to-end native multi-key 2D
  convolution partial-decryption, combine, BFV decrypt, and BGV decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DPartialsResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DBGVDecryptResidues_eq`: semantic equivalences on
  canonical projections.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSlotConv2DResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSlotConv2DPartialsResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSlotConv2DCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSlotConv2DBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSlotConv2DBGVDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses with unary `d` only.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Turing.MultiTapeTM

/-! ### 1. Native Multi-Key 2D Convolution and Decrypt Pipelines -/

/-- Binary encoding of a 2D kernel table of per-party rotation keys. -/
abbrev encMKConv2DRotKeys : List (List (List (List (List ℕ × List ℕ)))) ↪ List Bool :=
  encList encMKRotKeyTable

/-- Native residue-list realization of `mkSlotConv2D`. Returns the length-`d` zero ciphertext when
`q = 0`, and otherwise iterates linearly via `zip` and `take` over active offsets `(dr, dc)` with
`dr < H ∧ dc < W`, applying `mkRotStepResidues` at shift `dr * W + dc` and `mkMulConstResidues`
with modulo-`q` integer masks, then summing masks and body via `addResidues` folds. -/
@[expose] def mkSlotConv2DResidues (d q b ℓ H W : ℕ)
    (rotKeys : List (List (List (List (List ℕ × List ℕ)))))
    (masks : List (List (List ℤ))) (ct : MKCtResidues) : MKCtResidues :=
  let n := ct.masks.length
  if q = 0 then ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩
  else
    let rowPairs := (rotKeys.zip masks).take H
    let rows := ((List.range rowPairs.length).zip rowPairs).map fun (dr, rkRow, mRow) =>
      let colPairs := (rkRow.zip mRow).take W
      let terms := ((List.range colPairs.length).zip colPairs).map fun (dc, ksks, m) =>
        let c := m.map fun v => (v % (q : ℤ)).toNat
        mkMulConstResidues d q c (mkRotStepResidues d q b ℓ (dr * W + dc) ksks ct)
      mkSumCtResidues d q n terms
    mkSumCtResidues d q n rows

/-- End-to-end native `η`-scaled partial-decryption shares after `mkSlotConv2DResidues`. -/
@[expose] def mkSlotConv2DPartialsResidues (d q η b ℓ H W : ℕ)
    (rotKeys : List (List (List (List (List ℕ × List ℕ)))))
    (masks : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List (List ℕ) :=
  mkPartialsZip d q η (mkSlotConv2DResidues d q b ℓ H W rotKeys masks ct) s e_sm

/-- End-to-end native `mkSlotConv2DResidues` followed by `η`-scaled partial decryption and
`mkCombineResidues`. -/
@[expose] def mkSlotConv2DCombineResidues (d q η b ℓ H W : ℕ)
    (rotKeys : List (List (List (List (List ℕ × List ℕ)))))
    (masks : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let conv := mkSlotConv2DResidues d q b ℓ H W rotKeys masks ct
  mkCombineResidues d q conv (mkPartialsZip d q η conv s e_sm)

/-- End-to-end native `mkSlotConv2DResidues` followed by distributed BFV decryption (`η = 1`). -/
@[expose] def mkSlotConv2DBFVDecryptResidues (d t q b ℓ H W : ℕ)
    (rotKeys : List (List (List (List (List ℕ × List ℕ)))))
    (masks : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let conv := mkSlotConv2DResidues d q b ℓ H W rotKeys masks ct
  mkBFVDecryptResidues d t q conv (mkPartialsZip d q 1 conv s e_sm)

/-- End-to-end native `mkSlotConv2DResidues` followed by distributed BGV decryption (`η = t`). -/
@[expose] def mkSlotConv2DBGVDecryptResidues (d t q b ℓ H W : ℕ)
    (rotKeys : List (List (List (List (List ℕ × List ℕ)))))
    (masks : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let conv := mkSlotConv2DResidues d q b ℓ H W rotKeys masks ct
  mkBGVDecryptResidues d t q conv (mkPartialsZip d q t conv s e_sm)

/-! ### 2. Semantic Equivalences -/

private theorem zip_take_ofFn {α β : Type*} {k B : ℕ} (f : Fin k → α) (g : Fin k → β) :
    ((List.ofFn f).zip (List.ofFn g)).take B =
      List.ofFn fun i : Fin (min k B) =>
        (f ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩,
         g ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩) := by
  refine List.ext_getElem (by simp [Nat.min_comm]) fun i hi _ => ?_
  simp only [List.getElem_take, List.getElem_zip, List.getElem_ofFn]

private theorem mkSlotConv2DRow_eq {n m q ℓ W kW : ℕ} (b dr : ℕ) [NeZero q]
    (hpos : 0 < q) (rotRow : Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (maskRow : Fin kW → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    let colPairs := ((List.ofFn fun dc => kskFamilyResidues (rotRow dc)).zip
      (List.ofFn fun dc => List.ofFn (maskRow dc).coeffs)).take W
    let terms := ((List.range colPairs.length).zip colPairs).map fun (dc, ksks, ms) =>
      mkMulConstResidues (2 ^ m) q (ms.map fun v => (v % (q : ℤ)).toNat)
        (mkRotStepResidues (2 ^ m) q b ℓ (dr * W + dc) ksks (mkCtResidues ct))
    mkSumCtResidues (2 ^ m) q n terms =
      mkCtResidues
        ⟨fun p => ∑ dc : Fin (min kW W),
            ((mkRotStep b ℓ (dr * W + dc.val)
              (rotRow ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩) ct).mulConst
              (castPoly (maskRow ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩))).masks p,
         ∑ dc : Fin (min kW W),
            ((mkRotStep b ℓ (dr * W + dc.val)
              (rotRow ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩) ct).mulConst
              (castPoly (maskRow ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩))).body⟩ := by
  dsimp only
  rw [zip_take_ofFn, List.length_ofFn, ← mkSumCtResidues_ofFn]
  exact congrArg (mkSumCtResidues (2 ^ m) q n) (List.ext_getElem (by simp) fun _ _ _ => by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn,
      intResidues_castPoly (fun _ => hpos), mkRotStepResidues_eq b _ (fun _ _ => hpos),
      mkMulConstResidues_eq (fun _ => hpos)])

/-- `mkSlotConv2DResidues` agrees with `mkSlotConv2D` on canonical projections whenever
`slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q` (when the active set is empty, both sides equal the
zero ciphertext even at `q = 0`). -/
theorem mkSlotConv2DResidues_eq {n m q ℓ H W kH kW : ℕ} (b : ℕ)
    (hq : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) :
    mkSlotConv2DResidues (2 ^ m) q b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) =
      mkCtResidues (mkSlotConv2D b ℓ H W rotKeys mask ct) := by
  by_cases hq0 : q = 0
  · have h0 : slotConv2DActiveCount H W kH kW = 0 := by
      by_contra hne
      exact absurd (hq hne) (by omega)
    simp [mkSlotConv2DResidues, mkSlotConv2D, h0, hq0, mkCtResidues, polyVecResidues,
      polyResidues_zero]
  have hpos : 0 < q := Nat.pos_of_ne_zero hq0
  let : NeZero q := ⟨hq0⟩
  let term (dr : Fin (min kH H)) (dc : Fin (min kW W)) :=
    (mkRotStep b ℓ (dr.val * W + dc.val)
      (rotKeys ⟨dr.val, lt_of_lt_of_le dr.isLt (min_le_left _ _)⟩
        ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩) ct).mulConst
      (castPoly (mask ⟨dr.val, lt_of_lt_of_le dr.isLt (min_le_left _ _)⟩
        ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩))
  let rowCt (dr : Fin (min kH H)) : MKCiphertext n (2 ^ m) q :=
    ⟨fun p => ∑ dc, (term dr dc).masks p, ∑ dc, (term dr dc).body⟩
  rw [mkSlotConv2DResidues, ite_eq_right hq0]
  dsimp only
  rw [zip_take_ofFn, List.length_ofFn,
    show (mkCtResidues ct).masks.length = n by simp [mkCtResidues, polyVecResidues]]
  refine (congrArg (mkSumCtResidues (2 ^ m) q n) (List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn]
    exact mkSlotConv2DRow_eq b i hpos _ _ ct)).trans ((mkSumCtResidues_ofFn rowCt).trans ?_)
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · rcases Nat.mul_eq_zero.mp h0 with hH0 | hW0
    · simp [mkSlotConv2D, h0, hH0, mkCtResidues, polyVecResidues, polyResidues_zero]
    · simp [mkSlotConv2D, h0, rowCt, hW0, mkCtResidues, polyVecResidues, polyResidues_zero]
  · rw [mkSlotConv2D, dite_eq_right h0]
    refine congrArg mkCtResidues <| MKCiphertext.ext (funext fun p => ?_) ?_
    · simp only [rowCt, term, materializePoly_eq, Vector.getElem_ofFn]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl).symm
    · simp only [rowCt, term, materializePoly_eq, Vector.getElem_ofFn]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl).symm

/-- `mkSlotConv2DPartialsResidues` agrees with partywise `mkPartial η (mkSlotConv2D ...)` whenever
`n ≠ 0 → (slotConv2DActiveCount H W kH kW ≠ 0 ∨ η ≠ 0) → 0 < q`. -/
theorem mkSlotConv2DPartialsResidues_eq {n m q ℓ H W kH kW : ℕ} (η b : ℕ)
    (hq : n ≠ 0 → (slotConv2DActiveCount H W kH kW ≠ 0 ∨ η ≠ 0) → 0 < q)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkSlotConv2DPartialsResidues (2 ^ m) q η b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      List.ofFn fun i =>
        polyResidues (mkPartial η (mkSlotConv2D b ℓ H W rotKeys mask ct) i (s i) (e_sm i)).coeffs :=
  by
  by_cases hn : n = 0
  · subst hn
    simp [mkSlotConv2DPartialsResidues, mkPartialsZip, polyVecResidues]
  · by_cases hpos : 0 < q
    · rw [mkSlotConv2DPartialsResidues, mkSlotConv2DResidues_eq b (fun _ => hpos),
        mkPartialsZip_eq η (fun _ _ _ => hpos)]
    · have hq0 : q = 0 := by omega
      have hact0 : slotConv2DActiveCount H W kH kW = 0 := by
        by_contra hne
        exact hpos (hq hn (Or.inl hne))
      have hη0 : η = 0 := by
        by_contra hne
        exact hpos (hq hn (Or.inr hne))
      subst hq0 hη0
      have hpz := padResidues_eq_replicate_zero (2 ^ m) 0 (List.replicate (2 ^ m) 0)
        fun _ hy => List.eq_of_mem_replicate hy
      have hmz (xs : List ℕ) := negacyclicMulResidues_zero_of_or (2 ^ m) 0
        (List.replicate (2 ^ m) 0) xs (.inl fun _ hy => List.eq_of_mem_replicate hy)
      simp only [mkSlotConv2DPartialsResidues, mkSlotConv2DResidues, mkSlotConv2D, hact0,
        ↓reduceIte, ↓reduceDIte, mkPartialsZip, mkCtResidues, polyVecResidues, List.length_ofFn,
        show List.replicate n (List.replicate (2 ^ m) 0) =
          List.ofFn (fun _ : Fin n => List.replicate (2 ^ m) 0) from (List.ofFn_const _ _).symm,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        mkPartial, ThresholdFHE.partialScaled, Nat.cast_zero, zero_mul, zero_smul,
        map_zero, add_zero, Negacyclic.coeffs_zero, polyResidues_zero]
      exact congrArg List.ofFn <| funext fun _ => List.ext_getElem
        (by simp [mkPartialResidues, ThresholdFHE.partialScaledResidues, addResidues, hpz, hmz])
        fun _ _ _ => by
          simp [mkPartialResidues, ThresholdFHE.partialScaledResidues, addResidues, hpz, hmz]

/-- `mkSlotConv2DCombineResidues` agrees with `mkCombine (mkSlotConv2D ...) (mkPartial η ...)`
whenever `(slotConv2DActiveCount H W kH kW ≠ 0 ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`. -/
theorem mkSlotConv2DCombineResidues_eq {n m q ℓ H W kH kW : ℕ} (η b : ℕ)
    (hq : (slotConv2DActiveCount H W kH kW ≠ 0 ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkSlotConv2DCombineResidues (2 ^ m) q η b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (mkCombine (mkSlotConv2D b ℓ H W rotKeys mask ct)
        fun i => mkPartial η (mkSlotConv2D b ℓ H W rotKeys mask ct) i (s i) (e_sm i)).coeffs := by
  by_cases hpos : 0 < q
  · rw [mkSlotConv2DCombineResidues]
    dsimp only
    rw [mkSlotConv2DResidues_eq b (fun _ => hpos), mkPartialsZip_eq η (fun _ _ _ => hpos),
      mkCombineResidues_eq (fun _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    have hact0 : slotConv2DActiveCount H W kH kW = 0 := by
      by_contra hne
      exact hpos (hq (Or.inl hne))
    have hnη : n = 0 ∨ η = 0 := by
      by_contra hc
      push Not at hc
      exact hpos (hq (Or.inr hc))
    subst hq0
    have hpz := padResidues_eq_replicate_zero (2 ^ m) 0 (List.replicate (2 ^ m) 0)
      fun _ hy => List.eq_of_mem_replicate hy
    have hsh : mkSlotConv2DPartialsResidues (2 ^ m) 0 η b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
        List.replicate n (List.replicate (2 ^ m) 0) := by
      rw [mkSlotConv2DPartialsResidues_eq η b (fun hn hc => by
        rcases hnη with rfl | rfl
        · exact absurd rfl hn
        · exact absurd (hc.resolve_left (not_not.mpr hact0)) (not_not.mpr rfl))]
      rcases hnη with rfl | rfl
      · simp
      · simp [mkSlotConv2D, hact0, mkPartial, ThresholdFHE.partialScaled, polyResidues_zero,
          List.ofFn_const]
    rw [mkSlotConv2DCombineResidues]
    dsimp only
    change mkCombineResidues (2 ^ m) 0 _ (mkSlotConv2DPartialsResidues _ _ _ _ _ _ _ _ _ _ _ _) = _
    rw [hsh, mkCombineResidues, ThresholdFHE.combineResidues]
    simp only [mkSlotConv2DResidues, mkSlotConv2D, hact0, ↓reduceIte, ↓reduceDIte,
      mkCtResidues, polyVecResidues, List.length_ofFn]
    rw [foldl_addResidues_replicate_zero (2 ^ m) 0 _ fun _ hx => List.eq_of_mem_replicate hx,
      hpz, subResidues_replicate_zero]
    rcases hnη with rfl | rfl <;>
      simp [mkCombine, mkPartial, ThresholdFHE.partialScaled, polyResidues_zero]

/-- Unconditional agreement between `mkSlotConv2DBFVDecryptResidues` and
`bfvDecrypt t (mkSlotConv2D ...) (fun i => mkPartial 1 ...)` for all
`m, n, t, q, b, ℓ, H, W, kH, kW : ℕ`. -/
theorem mkSlotConv2DBFVDecryptResidues_eq {n m t q ℓ H W kH kW : ℕ} (b : ℕ)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkSlotConv2DBFVDecryptResidues (2 ^ m) t q b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t (mkSlotConv2D b ℓ H W rotKeys mask ct)
        fun i => mkPartial 1 (mkSlotConv2D b ℓ H W rotKeys mask ct) i (s i) (e_sm i)).coeffs := by
  cases q with
  | zero =>
    rw [mkSlotConv2DBFVDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)), bfvDecrypt,
      BFV.decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  | succ q =>
    rw [mkSlotConv2DBFVDecryptResidues]
    dsimp only
    rw [mkSlotConv2DResidues_eq b (fun _ => Nat.succ_pos q),
      mkPartialsZip_eq 1 (fun _ _ _ => Nat.succ_pos q), mkBFVDecryptResidues_eq]

/-- `mkSlotConv2DBGVDecryptResidues` agrees with
`bgvDecrypt t (mkSlotConv2D ...) (fun i => mkPartial t ...)` whenever
`t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q`. -/
theorem mkSlotConv2DBGVDecryptResidues_eq {n m t q ℓ H W kH kW : ℕ} (b : ℕ)
    (hq : t ≠ 1 → slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkSlotConv2DBGVDecryptResidues (2 ^ m) t q b ℓ H W
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rotKeys dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (mask dr dc).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t (mkSlotConv2D b ℓ H W rotKeys mask ct)
        fun i => mkPartial t (mkSlotConv2D b ℓ H W rotKeys mask ct) i (s i) (e_sm i)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [mkSlotConv2DBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues_t_one]
    exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
  by_cases hpos : 0 < q
  · rw [mkSlotConv2DBGVDecryptResidues]
    dsimp only
    rw [mkSlotConv2DResidues_eq b (fun _ => hpos), mkPartialsZip_eq t (fun _ _ _ => hpos),
      mkBGVDecryptResidues_eq (fun _ _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    have hact0 : slotConv2DActiveCount H W kH kW = 0 := by
      by_contra hne
      exact hpos (hq ht1 hne)
    subst hq0
    rw [mkSlotConv2DBGVDecryptResidues]
    dsimp only
    simp only [mkSlotConv2DResidues, mkSlotConv2D, hact0, ↓reduceIte, ↓reduceDIte,
      mkCtResidues, polyVecResidues, List.length_ofFn]
    rw [show MKCtResidues.mk (List.replicate n (List.replicate (2 ^ m) 0))
        (List.replicate (2 ^ m) 0) = mkCtResidues (⟨0, 0⟩ : MKCiphertext n (2 ^ m) 0) by
      simp [mkCtResidues, polyVecResidues, polyResidues_zero, List.ofFn_const]]
    exact mkBGVDecryptResidues_zero_ct_q0 n (2 ^ m) t s e_sm

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

@[local fun_prop]
private theorem computableInPolyTime_listTake_binary {α β : Type}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {k : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encB))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => (xs x).take (k x)) enc (encList encB) :=
  (ComputableInPolyTime.listTakeWithInput hxs
    (ComputableInPolyTime.binary_min_unary'
      ((ComputableInPolyTime.length_list encB).comp hxs) hk)).of_enc_eq fun x => by
    rcases le_total (xs x).length (k x) with h | h <;> simp [h, List.take_of_length_le]

private structure Conv2DRowEnv where
  d : ℕ
  q : ℕ
  b : ℕ
  ℓ : ℕ
  W : ℕ
  ct : MKCtResidues

private enc_structure encConv2DRowEnv : Conv2DRowEnv where
  d : encUnary, q : encNat, b : encNat, ℓ : encNat, W : encNat, ct : encMKCtResidues

private structure Conv2DRowItem where
  dr : ℕ
  rkRow : List (List (List (List ℕ × List ℕ)))
  mRow : List (List ℤ)

private enc_structure encConv2DRowItem : Conv2DRowItem where
  dr : encUnary, rkRow : encMKRotKeyTable, mRow : encIntPolyList

private structure Conv2DColItem where
  dc : ℕ
  ksks : List (List (List ℕ × List ℕ))
  mask : List ℤ

private abbrev encMKColKsks : List (List (List ℕ × List ℕ)) ↪ List Bool :=
  encList encKeySwitchKeyResidues

private abbrev encIntBinList : List ℤ ↪ List Bool :=
  encList encIntBin

private enc_structure encConv2DColItem : Conv2DColItem where
  dc : encUnary, ksks : encMKColKsks, mask : encIntBinList

private def evalConv2DRow (env : Conv2DRowEnv) (row : Conv2DRowItem) : MKCtResidues :=
  let colPairs := (row.rkRow.zip row.mRow).take env.W
  let terms := ((List.range colPairs.length).zip colPairs).map fun (dc, ksks, m) =>
    mkMulConstResidues env.d env.q (m.map fun v => (v % (env.q : ℤ)).toNat)
      (mkRotStepResidues env.d env.q env.b env.ℓ (row.dr * env.W + dc) ksks env.ct)
  mkSumCtResidues env.d env.q env.ct.masks.length terms

private theorem computableInPolyTime_evalConv2DRow :
    ComputableInPolyTime (fun p : Conv2DRowEnv × Conv2DRowItem => evalConv2DRow p.1 p.2)
      (encProd encConv2DRowEnv encConv2DRowItem) encMKCtResidues := by
  let encP := encProd encConv2DRowEnv encConv2DRowItem
  let encC := encProd encP encConv2DColItem
  let hitem : ComputableInPolyTime
      (fun p : Conv2DRowEnv × Conv2DRowItem =>
        let colPairs := (p.2.rkRow.zip p.2.mRow).take p.1.W
        ((List.range colPairs.length).zip colPairs).map fun (dc, ksks, m) =>
          Conv2DColItem.mk dc ksks m)
      encP (encList encConv2DColItem) := by realize_ppt
  let hterm : ComputableInPolyTime
      (fun t : (Conv2DRowEnv × Conv2DRowItem) × Conv2DColItem =>
        mkMulConstResidues t.1.1.d t.1.1.q
          (t.2.mask.map fun v => (v % (t.1.1.q : ℤ)).toNat)
          (mkRotStepResidues t.1.1.d t.1.1.q t.1.1.b t.1.1.ℓ
            (t.1.2.dr * t.1.1.W + t.2.dc) t.2.ksks t.1.1.ct))
      encC encMKCtResidues := by realize_ppt
  have hterms := (ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id' hitem)
  exact (computableInPolyTime_mkSumCtResidues
    (by realize_ppt : ComputableInPolyTime (fun p : Conv2DRowEnv × Conv2DRowItem => p.1.d)
      encP encUnary)
    (by realize_ppt : ComputableInPolyTime (fun p : Conv2DRowEnv × Conv2DRowItem => p.1.q)
      encP encNat)
    (by realize_ppt : ComputableInPolyTime
      (fun p : Conv2DRowEnv × Conv2DRowItem => p.1.ct.masks.length) encP encUnary)
    hterms).of_enc_eq fun _ => by simp [evalConv2DRow, List.map_map, Function.comp_def]

/-- `mkSlotConv2DResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, and `ct` (no unary `n`, `kH`, `kW`, `H`, or `W`). -/
@[fun_prop]
theorem computableInPolyTime_mkSlotConv2DResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List (List ℕ × List ℕ))))}
    {masks : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hH : ComputableInPolyTime H enc encNat) (hW : ComputableInPolyTime W enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKConv2DRotKeys)
    (hmasks : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkSlotConv2DResidues (d x) (q x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x))
      enc encMKCtResidues := by
  let henv : ComputableInPolyTime
      (fun x => Conv2DRowEnv.mk (d x) (q x) (b x) (ℓ x) (W x) (ct x)) enc encConv2DRowEnv := by
    realize_ppt
  let hitems : ComputableInPolyTime
      (fun x =>
        let rowPairs := ((rotKeys x).zip (masks x)).take (H x)
        ((List.range rowPairs.length).zip rowPairs).map fun (dr, rkRow, mRow) =>
          Conv2DRowItem.mk dr rkRow mRow)
      enc (encList encConv2DRowItem) := by realize_ppt
  have hrows := ComputableInPolyTime.mapWith computableInPolyTime_evalConv2DRow henv hitems
  have hbranch := computableInPolyTime_mkSumCtResidues hd hq
    (by realize_ppt : ComputableInPolyTime (fun x => (ct x).masks.length) enc encUnary) hrows
  have hzero : ComputableInPolyTime
      (fun x => (⟨List.replicate (ct x).masks.length (List.replicate (d x) 0),
        List.replicate (d x) 0⟩ : MKCtResidues)) enc encMKCtResidues := by realize_ppt
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
    hzero hbranch).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;>
      simp [mkSlotConv2DResidues, hqz, evalConv2DRow, List.map_map, Function.comp_def]

/-- `mkSlotConv2DPartialsResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `η`, `b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkSlotConv2DPartialsResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List (List ℕ × List ℕ))))}
    {masks : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hH : ComputableInPolyTime H enc encNat)
    (hW : ComputableInPolyTime W enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKConv2DRotKeys)
    (hmasks : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSlotConv2DPartialsResidues (d x) (q x) (η x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x) (s x) (e_sm x))
      enc encPolyVecResidues :=
  computableInPolyTime_mkPartialsZip hd hq hη
    (computableInPolyTime_mkSlotConv2DResidues hd hq hb hℓ hH hW hrot hmasks hct) hs he

/-- `mkSlotConv2DCombineResidues` is computable in uniform polynomial time with unary `d` and
binary `q`, `η`, `b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkSlotConv2DCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List (List ℕ × List ℕ))))}
    {masks : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hH : ComputableInPolyTime H enc encNat)
    (hW : ComputableInPolyTime W enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKConv2DRotKeys)
    (hmasks : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSlotConv2DCombineResidues (d x) (q x) (η x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hconv := computableInPolyTime_mkSlotConv2DResidues hd hq hb hℓ hH hW hrot hmasks hct
  exact computableInPolyTime_mkCombineResidues hd hq hconv
    (computableInPolyTime_mkPartialsZip hd hq hη hconv hs he)

/-- `mkSlotConv2DBFVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkSlotConv2DBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List (List ℕ × List ℕ))))}
    {masks : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hH : ComputableInPolyTime H enc encNat)
    (hW : ComputableInPolyTime W enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKConv2DRotKeys)
    (hmasks : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSlotConv2DBFVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hconv := computableInPolyTime_mkSlotConv2DResidues hd hq hb hℓ hH hW hrot hmasks hct
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat := ComputableInPolyTime.const 1
  exact computableInPolyTime_mkBFVDecryptResidues hd ht hq hconv
    (computableInPolyTime_mkPartialsZip hd hq h1 hconv hs he)

/-- `mkSlotConv2DBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `H`, `W`, `rotKeys`, `masks`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkSlotConv2DBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ H W : α → ℕ}
    {rotKeys : α → List (List (List (List (List ℕ × List ℕ))))}
    {masks : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hH : ComputableInPolyTime H enc encNat)
    (hW : ComputableInPolyTime W enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKConv2DRotKeys)
    (hmasks : ComputableInPolyTime masks enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkSlotConv2DBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (H x) (W x)
        (rotKeys x) (masks x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hconv := computableInPolyTime_mkSlotConv2DResidues hd hq hb hℓ hH hW hrot hmasks hct
  exact computableInPolyTime_mkBGVDecryptResidues hd ht hq hconv
    (computableInPolyTime_mkPartialsZip hd hq ht hconv hs he)

/-! ### 4. Active, Boundary, and Guard-Separation Witnesses -/

private def witC2DPoly (a₀ a₁ a₂ a₃ : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a₀, a₁, a₂, a₃]

private def witC2DInt (a₀ a₁ a₂ a₃ : ℤ) : Negacyclic ℤ (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a₀, a₁, a₂, a₃]

private def witC2DNvCt : MKCiphertext 2 (2 ^ 2) 17 :=
  ⟨![witC2DPoly 3 5 7 11, witC2DPoly 2 13 1 6], witC2DPoly 4 2 9 1⟩

private def witC2DNvS : Fin 2 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![witC2DPoly 1 4 2 3, witC2DPoly 5 0 6 2]

private def witC2DNvEsm : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
  ![witC2DInt 1 (-2) 0 3, witC2DInt (-1) 2 1 (-1)]

private def witC2DNvRks : Fin 2 → Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
  ![![![⟨![⟨witC2DPoly 1 2 0 3, witC2DPoly 5 0 1 2⟩,
           ⟨witC2DPoly 2 3 1 0, witC2DPoly 1 4 2 3⟩]⟩,
        ⟨![⟨witC2DPoly 4 1 3 2, witC2DPoly 2 6 0 1⟩,
           ⟨witC2DPoly 0 2 5 4, witC2DPoly 3 1 2 0⟩]⟩],
      ![⟨![⟨witC2DPoly 3 1 4 2, witC2DPoly 0 2 3 1⟩,
           ⟨witC2DPoly 4 2 0 1, witC2DPoly 2 1 5 0⟩]⟩,
        ⟨![⟨witC2DPoly 1 5 2 3, witC2DPoly 6 0 4 2⟩,
           ⟨witC2DPoly 3 0 1 4, witC2DPoly 2 3 0 5⟩]⟩]],
    ![![⟨![⟨witC2DPoly 1 0 2 5, witC2DPoly 2 3 0 4⟩,
           ⟨witC2DPoly 3 4 1 2, witC2DPoly 4 1 2 0⟩]⟩,
        ⟨![⟨witC2DPoly 2 4 1 3, witC2DPoly 1 5 3 0⟩,
           ⟨witC2DPoly 5 2 0 1, witC2DPoly 0 4 6 2⟩]⟩],
      ![⟨![⟨witC2DPoly 5 1 3 0, witC2DPoly 1 2 4 5⟩,
           ⟨witC2DPoly 0 3 2 4, witC2DPoly 3 5 1 2⟩]⟩,
        ⟨![⟨witC2DPoly 2 0 6 1, witC2DPoly 4 3 1 2⟩,
           ⟨witC2DPoly 1 4 0 3, witC2DPoly 5 1 2 6⟩]⟩]]]

private def witC2DNvMasks : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2) :=
  ![![witC2DInt 1 (-2) 3 0, witC2DInt 2 1 (-1) 4],
    ![witC2DInt (-3) 1 0 2, witC2DInt 4 (-1) 2 (-3)]]

private example :
    let rks := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc)
    let ms := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs
    let ct := mkCtResidues witC2DNvCt
    let s := polyVecResidues fun i => (witC2DNvS i).coeffs
    let e := List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs
    mkCtResidues (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt) =
        ⟨[[15, 6, 5, 4], [4, 8, 0, 0]], [10, 5, 4, 8]⟩ ∧
      (List.ofFn fun i =>
        polyResidues (mkPartial 2 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
          i (witC2DNvS i) (witC2DNvEsm i)).coeffs) = [[7, 5, 13, 2], [2, 10, 9, 3]] ∧
      polyResidues (mkCombine (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
        fun i => mkPartial 2 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
          i (witC2DNvS i) (witC2DNvEsm i)).coeffs = [1, 7, 16, 3] ∧
      polyResidues (bfvDecrypt 5 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
        fun i => mkPartial 1 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
          i (witC2DNvS i) (witC2DNvEsm i)).coeffs = [0, 2, 0, 1] ∧
      polyResidues (bgvDecrypt 5 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
        fun i => mkPartial 5 (mkSlotConv2D 2 2 2 2 witC2DNvRks witC2DNvMasks witC2DNvCt)
          i (witC2DNvS i) (witC2DNvEsm i)).coeffs = [1, 2, 1, 2] ∧
      mkSlotConv2DResidues 4 17 2 2 2 2 rks ms ct =
        ⟨[[15, 6, 5, 4], [4, 8, 0, 0]], [10, 5, 4, 8]⟩ ∧
      mkSlotConv2DPartialsResidues 4 17 2 2 2 2 2 rks ms ct s e =
        [[7, 5, 13, 2], [2, 10, 9, 3]] ∧
      mkSlotConv2DCombineResidues 4 17 2 2 2 2 2 rks ms ct s e = [1, 7, 16, 3] ∧
      mkSlotConv2DBFVDecryptResidues 4 5 17 2 2 2 2 rks ms ct s e = [0, 2, 0, 1] ∧
      mkSlotConv2DBGVDecryptResidues 4 5 17 2 2 2 2 rks ms ct s e = [1, 2, 1, 2] := by
  dsimp only
  have hcm : (mkSlotConv2DResidues 4 17 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt)).masks = [[15, 6, 5, 4], [4, 8, 0, 0]] := by decide +kernel
  have hcb0 : (mkSlotConv2DResidues 4 17 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt)).body = [10, 5, 4, 8] := by decide +kernel
  have hc : mkSlotConv2DResidues 4 17 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt) = ⟨[[15, 6, 5, 4], [4, 8, 0, 0]], [10, 5, 4, 8]⟩ :=
    MKCtResidues.ext hcm hcb0
  have hp : mkSlotConv2DPartialsResidues 4 17 2 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
      (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) =
      [[7, 5, 13, 2], [2, 10, 9, 3]] := by decide +kernel
  have hcb : mkSlotConv2DCombineResidues 4 17 2 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
      (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) = [1, 7, 16, 3] := by decide +kernel
  have hbfv : mkSlotConv2DBFVDecryptResidues 4 5 17 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
      (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) = [0, 2, 0, 1] := by decide +kernel
  have hbgv : mkSlotConv2DBGVDecryptResidues 4 5 17 2 2 2 2
      (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
      (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
      (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) = [1, 2, 1, 2] := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, hc, hp, hcb, hbfv, hbgv⟩
  · exact (mkSlotConv2DResidues_eq 2 (fun _ => by decide) _ _ _).symm.trans hc
  · exact (mkSlotConv2DPartialsResidues_eq 2 2 (fun _ _ => by decide) _ _ _ _ _).symm.trans hp
  · exact (mkSlotConv2DCombineResidues_eq 2 2 (fun _ => by decide) _ _ _ _ _).symm.trans hcb
  · exact (mkSlotConv2DBFVDecryptResidues_eq 2 _ _ _ _ _).symm.trans hbfv
  · exact (mkSlotConv2DBGVDecryptResidues_eq 2 (fun _ _ => by decide) _ _ _ _ _).symm.trans hbgv

private def witS0Poly (a : ℤ) : Negacyclic (ZMod 0) (2 ^ 0) :=
  Negacyclic.ofCoeffs ![a]

private def witS0Int (a : ℤ) : Negacyclic ℤ (2 ^ 0) :=
  Negacyclic.ofCoeffs ![a]

private def witS0Rks : Fin 1 → Fin 1 → Fin 1 → KeySwitchKey (2 ^ 0) 0 0 :=
  fun _ _ _ => ⟨Fin.elim0⟩

private def witS0Masks : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) :=
  fun _ _ => witS0Int 1

private def witS0Ct0 : MKCiphertext 1 (2 ^ 0) 0 := ⟨![witS0Poly 0], witS0Poly 0⟩
private def witS0Ct1 : MKCiphertext 1 (2 ^ 0) 0 := ⟨![witS0Poly 0], witS0Poly 1⟩
private def witS0Ct2 : MKCiphertext 1 (2 ^ 0) 0 := ⟨![witS0Poly 1], witS0Poly 2⟩
private def witS0S0 : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := ![witS0Poly 0]
private def witS0S1 : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := ![witS0Poly 1]
private def witS0E0 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![witS0Int 0]
private def witS0E1 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![witS0Int 1]

private example :
    let rk0 : Fin 0 → Fin 1 → Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := Fin.elim0
    let rkW0 : Fin 1 → Fin 0 → Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => Fin.elim0
    let ms0 : Fin 0 → Fin 1 → Negacyclic ℤ (2 ^ 0) := Fin.elim0
    let msW0 : Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 0) := fun _ => Fin.elim0
    let ctN0 : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, witS0Poly 1⟩
    let rkN0 : Fin 1 → Fin 1 → Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun _ _ => Fin.elim0
    mkSlotConv2DResidues 1 0 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) = mkCtResidues (mkSlotConv2D 2 0 0 1 witS0Rks witS0Masks witS0Ct2) ∧
      mkSlotConv2DResidues 1 0 2 0 1 0
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) = mkCtResidues (mkSlotConv2D 2 0 1 0 witS0Rks witS0Masks witS0Ct2) ∧
      mkSlotConv2DResidues 1 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rk0 dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (ms0 dr dc).coeffs)
        (mkCtResidues witS0Ct2) = mkCtResidues (mkSlotConv2D 2 0 1 1 rk0 ms0 witS0Ct2) ∧
      mkSlotConv2DResidues 1 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rkW0 dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (msW0 dr dc).coeffs)
        (mkCtResidues witS0Ct2) = mkCtResidues (mkSlotConv2D 2 0 1 1 rkW0 msW0 witS0Ct2) ∧
      mkSlotConv2DPartialsResidues 1 0 2 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rkN0 dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues ctN0) (polyVecResidues fun i => (Fin.elim0 i : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn fun i => List.ofFn (Fin.elim0 i : Negacyclic ℤ 1).coeffs) = [] ∧
      mkSlotConv2DPartialsResidues 1 0 0 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [[0]] ∧
      mkSlotConv2DCombineResidues 1 0 2 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rkN0 dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues ctN0) (polyVecResidues fun i => (Fin.elim0 i : Negacyclic (ZMod 0) 1).coeffs)
        (List.ofFn fun i => List.ofFn (Fin.elim0 i : Negacyclic ℤ 1).coeffs) = [0] ∧
      mkSlotConv2DCombineResidues 1 0 0 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] ∧
      mkSlotConv2DBFVDecryptResidues 1 5 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] ∧
      mkSlotConv2DBFVDecryptResidues 4 0 17 2 2 2 2
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
        (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
        (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) = [0, 0, 0, 0] ∧
      mkSlotConv2DBFVDecryptResidues 4 1 17 2 2 2 2
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witC2DNvRks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witC2DNvMasks dr dc).coeffs)
        (mkCtResidues witC2DNvCt) (polyVecResidues fun i => (witC2DNvS i).coeffs)
        (List.ofFn fun i => List.ofFn (witC2DNvEsm i).coeffs) = [0, 0, 0, 0] ∧
      mkSlotConv2DBGVDecryptResidues 1 1 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] ∧
      mkSlotConv2DBGVDecryptResidues 1 0 0 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] ∧
      mkSlotConv2DBGVDecryptResidues 1 2 0 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] := by
  dsimp only
  refine ⟨mkSlotConv2DResidues_eq 2 (by simp [slotConv2DActiveCount]) _ _ _,
    mkSlotConv2DResidues_eq 2 (by simp [slotConv2DActiveCount]) _ _ _,
    mkSlotConv2DResidues_eq 2 (by simp [slotConv2DActiveCount]) _ _ _,
    mkSlotConv2DResidues_eq 2 (by simp [slotConv2DActiveCount]) _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (mkSlotConv2DPartialsResidues_eq (m := 0) (n := 0) 2 2 (by simp) _ _ _ _ _).trans
      (by simp)
  · exact (mkSlotConv2DPartialsResidues_eq (m := 0) 0 2 (by simp [slotConv2DActiveCount])
      _ _ _ _ _).trans (by
      simp [mkSlotConv2D, slotConv2DActiveCount, mkPartial, ThresholdFHE.partialScaled,
        polyResidues_zero])
  · exact (mkSlotConv2DCombineResidues_eq (m := 0) (n := 0) 2 2 (by simp [slotConv2DActiveCount])
      _ _ _ _ _).trans (by
      simp [mkSlotConv2D, slotConv2DActiveCount, mkCombine, polyResidues_zero])
  · exact (mkSlotConv2DCombineResidues_eq (m := 0) 0 2 (by simp [slotConv2DActiveCount])
      _ _ _ _ _).trans (by
      simp [mkSlotConv2D, slotConv2DActiveCount, mkCombine, mkPartial, ThresholdFHE.partialScaled,
        polyResidues_zero])
  · exact (mkSlotConv2DBFVDecryptResidues_eq (m := 0) 2 _ _ _ _ _).trans (by
      simp [bfvDecrypt, BFV.decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)), polyResidues_zero])
  · exact (mkSlotConv2DBFVDecryptResidues_eq (m := 2) 2 _ _ _ _ _).trans (by
      simp [bfvDecrypt, BFV.decrypt_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)), polyResidues_zero])
  · exact (mkSlotConv2DBFVDecryptResidues_eq (m := 2) 2 _ _ _ _ _).trans (by
      simp [bfvDecrypt, BFV.decrypt_eq_zero_of_le_one (Or.inr le_rfl), polyResidues_zero])
  · exact (mkSlotConv2DBGVDecryptResidues_eq (m := 0) 2 (by simp) _ _ _ _ _).trans (by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)])
  · exact (mkSlotConv2DBGVDecryptResidues_eq (m := 0) 2 (by simp [slotConv2DActiveCount])
      _ _ _ _ _).trans (by
      simp [mkSlotConv2D, slotConv2DActiveCount, bgvDecrypt, mkCombine, BGV.decrypt,
        Ciphertext.phase, mkPartial, ThresholdFHE.partialScaled, polyResidues_zero])
  · refine (mkSlotConv2DBGVDecryptResidues_eq (m := 0) 2 (by simp [slotConv2DActiveCount])
      _ _ _ _ _).trans ?_
    have hcl0 (p : Negacyclic ℤ 1) : centerLiftPoly (castPoly (q := 0) p) = p :=
      Negacyclic.ext <| funext fun _ => (ZMod.valMinAbs_def_zero _).trans Int.cast_id
    have hz : slotConv2DActiveCount 0 1 1 1 = 0 := rfl
    simp only [mkSlotConv2D, hz, ↓reduceDIte, bgvDecrypt, mkCombine, BGV.decrypt,
      Ciphertext.phase, mkPartial, ThresholdFHE.partialScaled, Fin.sum_univ_one, witS0E1,
      Matrix.cons_val_zero, zero_mul, mul_zero, sub_zero, zero_add]
    rw [zero_sub, ← map_neg, hcl0, map_neg, castPoly_smul_self, neg_zero, Negacyclic.coeffs_zero,
      polyResidues_zero]
    rfl

private theorem witS0_fin0 (j : Fin (2 ^ 0)) : j = 0 :=
  Fin.ext (Nat.lt_one_iff.mp j.isLt)

private theorem witS0_hm0 : witS0Int 0 = 0 :=
  Negacyclic.ext <| funext fun j => by
    rw [witS0_fin0 j]
    simp [witS0Int]

private theorem witS0_hm1 : witS0Int 1 = 1 :=
  Negacyclic.ext <| funext fun j => by
    rw [witS0_fin0 j]
    simp [witS0Int]

private theorem witS0_hp0 : witS0Poly 0 = 0 :=
  Negacyclic.ext <| funext fun j => by
    rw [witS0_fin0 j]
    rfl

private theorem witS0_hp1 : witS0Poly 1 = 1 :=
  Negacyclic.ext <| funext fun j => by
    rw [witS0_fin0 j]
    rfl

private theorem witS0_conv1 (ct : MKCiphertext 1 (2 ^ 0) 0) :
    mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks ct = ct := by
  refine MKCiphertext.ext (funext fun i => ?_) ?_
  · rw [Subsingleton.elim i 0]
    simp [mkSlotConv2D, slotConv2DActiveCount, mkRotStep, materializePoly_eq,
      MKCiphertext.mulConst, witS0Masks, witS0_hm1]
  · simp [mkSlotConv2D, slotConv2DActiveCount, mkRotStep, materializePoly_eq,
      MKCiphertext.mulConst, witS0Masks, witS0_hm1]

private theorem witS0_convN0 : mkSlotConv2D 2 0 1 1 (fun _ _ => Fin.elim0) witS0Masks
    ⟨Fin.elim0, witS0Poly 1⟩ = ⟨Fin.elim0, witS0Poly 1⟩ := by
  refine MKCiphertext.ext (funext fun i => Fin.elim0 i) ?_
  simp [mkSlotConv2D, slotConv2DActiveCount, mkRotStep, materializePoly_eq,
    MKCiphertext.mulConst, witS0Masks, witS0_hm1]

private example :
    let rks := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc)
    let ms := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs
    mkSlotConv2DResidues 1 0 2 0 1 1 rks ms (mkCtResidues witS0Ct2) ≠
        mkCtResidues (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct2) ∧
      mkSlotConv2DPartialsResidues 1 0 0 2 0 1 1 rks ms (mkCtResidues witS0Ct2)
        (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) ≠
        (List.ofFn fun i => polyResidues (mkPartial 0
          (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct2) i (witS0S1 i) (witS0E0 i)).coeffs) ∧
      mkSlotConv2DPartialsResidues 1 0 1 2 0 0 1 rks ms (mkCtResidues witS0Ct0)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (![witS0Int (-1)] i).coeffs) ≠
        (List.ofFn fun i => polyResidues (mkPartial 1
          (mkSlotConv2D 2 0 0 1 witS0Rks witS0Masks witS0Ct0) i (witS0S0 i)
          (![witS0Int (-1)] i)).coeffs) ∧
      mkSlotConv2DCombineResidues 1 0 0 2 0 1 1 rks ms (mkCtResidues witS0Ct1)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) ≠
        polyResidues (mkCombine (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
          fun i => mkPartial 0 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
            i (witS0S0 i) (witS0E0 i)).coeffs ∧
      mkSlotConv2DCombineResidues 1 0 1 2 0 0 1 rks ms (mkCtResidues witS0Ct0)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) ≠
        polyResidues (mkCombine (mkSlotConv2D 2 0 0 1 witS0Rks witS0Masks witS0Ct0)
          fun i => mkPartial 1 (mkSlotConv2D 2 0 0 1 witS0Rks witS0Masks witS0Ct0)
            i (witS0S0 i) (witS0E1 i)).coeffs := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hL : (mkSlotConv2DResidues 1 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2)).body = [0] := by decide +kernel
    intro h
    have hR : (mkCtResidues (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct2)).body = [2] := by
      rw [witS0_conv1]
      simp only [mkCtResidues, witS0Ct2, witS0Poly, polyResidues, Negacyclic.coeffs_ofCoeffs,
        List.ofFn_succ, List.ofFn_zero, Fin.isValue]
      rfl
    have hbody := congrArg MKCtResidues.body h
    rw [hL, hR] at hbody
    exact absurd hbody (by decide)
  · have hL : mkSlotConv2DPartialsResidues 1 0 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct2) (polyVecResidues fun i => (witS0S1 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) = [[0]] := by decide +kernel
    rw [hL]
    intro h
    have hb := congrArg (fun x => x.head?.bind List.head?) h
    simp [witS0_conv1, mkPartial, ThresholdFHE.partialScaled, witS0Ct2, witS0S1, witS0E0,
      witS0_hp1, witS0_hm0, polyResidues] at hb
  · have hL : mkSlotConv2DPartialsResidues 1 0 1 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct0) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (![witS0Int (-1)] i).coeffs) = [[0]] := by decide +kernel
    rw [hL]
    intro h
    have hb := congrArg (fun x => x.head?.bind List.head?) h
    simp [mkSlotConv2D, slotConv2DActiveCount, mkPartial, ThresholdFHE.partialScaled,
      witS0S0, witS0_hp0, witS0Int, polyResidues] at hb
  · have hL : mkSlotConv2DCombineResidues 1 0 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct1) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) = [0] := by decide +kernel
    rw [hL]
    intro h
    have hb := congrArg List.head? h
    simp [witS0_conv1, mkCombine, mkPartial, ThresholdFHE.partialScaled, witS0Ct1, witS0S0, witS0E0,
      witS0_hp0, witS0_hp1, witS0_hm0, polyResidues] at hb
  · have hL : mkSlotConv2DCombineResidues 1 0 1 2 0 0 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct0) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E1 i).coeffs) = [0] := by decide +kernel
    rw [hL]
    intro h
    have hb := congrArg List.head? h
    simp [mkSlotConv2D, slotConv2DActiveCount, mkCombine, mkPartial, ThresholdFHE.partialScaled,
      witS0S0, witS0E1, witS0_hp0, witS0_hm1, polyResidues] at hb

private theorem witS0_hcl1 : centerLiftPoly (1 : Negacyclic (ZMod 0) (2 ^ 0)) = 1 := by
  have hcl0 (p : Negacyclic ℤ (2 ^ 0)) : centerLiftPoly (castPoly (q := 0) p) = p :=
    Negacyclic.ext <| funext fun _ => (ZMod.valMinAbs_def_zero _).trans Int.cast_id
  rw [show (1 : Negacyclic (ZMod 0) (2 ^ 0)) = castPoly (q := 0) 1 from (map_one _).symm, hcl0]

private theorem witS0_bgv_sep_eq (t : ℕ) :
    polyResidues (bgvDecrypt t (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
      fun i => mkPartial t (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
        i (witS0S0 i) (witS0E0 i)).coeffs = [ZMod.val (1 : ZMod t)] := by
  simp only [witS0_conv1, bgvDecrypt, mkCombine, BGV.decrypt, Ciphertext.phase, mkPartial,
    ThresholdFHE.partialScaled, witS0Ct1, witS0S0, witS0E0, witS0_hp0, witS0_hp1, witS0_hm0,
    polyResidues, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero, smul_zero, map_zero,
    zero_add, sub_zero, witS0_hcl1, map_one, Negacyclic.coeffs_one, List.ofFn_succ, List.ofFn_zero,
    Fin.isValue, Fin.val_zero, ↓reduceIte]

private example :
    let rks := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc)
    let ms := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs
    mkSlotConv2DBGVDecryptResidues 1 0 0 2 0 1 1 rks ms (mkCtResidues witS0Ct1)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) ≠
        polyResidues (bgvDecrypt 0 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
          fun i => mkPartial 0 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
            i (witS0S0 i) (witS0E0 i)).coeffs ∧
      mkSlotConv2DBGVDecryptResidues 1 2 0 2 0 1 1 rks ms (mkCtResidues witS0Ct1)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) ≠
        polyResidues (bgvDecrypt 2 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
          fun i => mkPartial 2 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
            i (witS0S0 i) (witS0E0 i)).coeffs ∧
      mkSlotConv2DBGVDecryptResidues 1 3 0 2 0 1 1 rks ms (mkCtResidues witS0Ct1)
        (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) ≠
        polyResidues (bgvDecrypt 3 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
          fun i => mkPartial 3 (mkSlotConv2D 2 0 1 1 witS0Rks witS0Masks witS0Ct1)
            i (witS0S0 i) (witS0E0 i)).coeffs := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hL : mkSlotConv2DBGVDecryptResidues 1 0 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct1) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) = [0] := by decide +kernel
    rw [hL, witS0_bgv_sep_eq 0]
    decide
  · have hL : mkSlotConv2DBGVDecryptResidues 1 2 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct1) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) = [0] := by decide +kernel
    rw [hL, witS0_bgv_sep_eq 2]
    decide
  · have hL : mkSlotConv2DBGVDecryptResidues 1 3 0 2 0 1 1
        (List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (witS0Rks dr dc))
        (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
        (mkCtResidues witS0Ct1) (polyVecResidues fun i => (witS0S0 i).coeffs)
        (List.ofFn fun i => List.ofFn (witS0E0 i).coeffs) = [0] := by decide +kernel
    rw [hL, witS0_bgv_sep_eq 3]
    decide

private example :
    let ms := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs
    let ctN0 : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, witS0Poly 1⟩
    let rkN0 : Fin 1 → Fin 1 → Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := fun _ _ => Fin.elim0
    let rksN0 := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rkN0 dr dc)
    mkSlotConv2DBGVDecryptResidues 1 2 0 2 0 1 1 rksN0 ms (mkCtResidues ctN0)
      (polyVecResidues fun i => (Fin.elim0 i : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun i => List.ofFn (Fin.elim0 i : Negacyclic ℤ 1).coeffs) ≠
      polyResidues (bgvDecrypt 2 (mkSlotConv2D 2 0 1 1 rkN0 witS0Masks ctN0)
        fun i => mkPartial 2 (mkSlotConv2D 2 0 1 1 rkN0 witS0Masks ctN0)
          i (Fin.elim0 i) (Fin.elim0 i)).coeffs := by
  dsimp only
  have hL : mkSlotConv2DBGVDecryptResidues 1 2 0 2 0 1 1
      (List.ofFn fun (dr : Fin 1) => List.ofFn fun (dc : Fin 1) =>
        kskFamilyResidues ((fun _ _ => (Fin.elim0 : Fin 0 → KeySwitchKey (2 ^ 0) 0 0)) dr dc))
      (List.ofFn fun dr => List.ofFn fun dc => List.ofFn (witS0Masks dr dc).coeffs)
      (mkCtResidues ⟨Fin.elim0, witS0Poly 1⟩)
      (polyVecResidues fun i => (Fin.elim0 i : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun i => List.ofFn (Fin.elim0 i : Negacyclic ℤ 1).coeffs) = [0] := by
    decide +kernel
  have hR : polyResidues (bgvDecrypt 2 (mkSlotConv2D 2 0 1 1 (fun _ _ => Fin.elim0) witS0Masks
      ⟨Fin.elim0, witS0Poly 1⟩)
      fun i => mkPartial 2 (mkSlotConv2D 2 0 1 1 (fun _ _ => Fin.elim0) witS0Masks
        ⟨Fin.elim0, witS0Poly 1⟩) i (Fin.elim0 i) (Fin.elim0 i)).coeffs = [1] := by
    rw [witS0_convN0]
    simp only [bgvDecrypt, mkCombine, BGV.decrypt, Ciphertext.phase, witS0_hp1, polyResidues,
      Finset.univ_eq_empty, Finset.sum_empty, zero_mul, sub_zero, witS0_hcl1, map_one,
      Negacyclic.coeffs_one, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.val_zero, ↓reduceIte,
      ZMod.val_one]
  rw [hL, hR]
  decide

/-! Boundary witnesses for `q = 1` (all 5 ops collapse to `0`) and `kH > H`, `kW > W` clipping
(nonzero masks at out-of-range offsets `(1, 0)`, `(0, 1)`, `(1, 1)` are ignored). -/

private example :
    let rk1 : Fin 1 → Fin 1 → Fin 1 → KeySwitchKey (2 ^ 0) 1 0 := fun _ _ _ => ⟨Fin.elim0⟩
    let ms1 : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => witS0Int 1
    let ct1 : MKCiphertext 1 (2 ^ 0) 1 := ⟨![0], 0⟩
    let s1 : Fin 1 → Negacyclic (ZMod 1) (2 ^ 0) := ![0]
    let e1 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![witS0Int 1]
    let rks1 := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rk1 dr dc)
    let msl1 := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (ms1 dr dc).coeffs
    let el1 := List.ofFn fun i => List.ofFn (e1 i).coeffs
    let sl1 := polyVecResidues fun i => (s1 i).coeffs
    let rkClip : Fin 2 → Fin 2 → Fin 1 → KeySwitchKey (2 ^ 0) 17 0 := fun _ _ _ => ⟨Fin.elim0⟩
    let msClip : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 0) :=
      ![![witS0Int 3, witS0Int 7], ![witS0Int 5, witS0Int 9]]
    let ctClip : MKCiphertext 1 (2 ^ 0) 17 :=
      ⟨![Negacyclic.ofCoeffs ![2]], Negacyclic.ofCoeffs ![4]⟩
    let rksClip := List.ofFn fun dr => List.ofFn fun dc => kskFamilyResidues (rkClip dr dc)
    let mslClip := List.ofFn fun dr => List.ofFn fun dc => List.ofFn (msClip dr dc).coeffs
    mkSlotConv2DResidues 1 1 0 0 1 1 rks1 msl1 (mkCtResidues ct1) =
        mkCtResidues (mkSlotConv2D 0 0 1 1 rk1 ms1 ct1) ∧
      mkSlotConv2DPartialsResidues 1 1 2 0 0 1 1 rks1 msl1 (mkCtResidues ct1) sl1 el1 = [[0]] ∧
      mkSlotConv2DCombineResidues 1 1 2 0 0 1 1 rks1 msl1 (mkCtResidues ct1) sl1 el1 = [0] ∧
      mkSlotConv2DBFVDecryptResidues 1 2 1 0 0 1 1 rks1 msl1 (mkCtResidues ct1) sl1 el1 = [0] ∧
      mkSlotConv2DBGVDecryptResidues 1 2 1 0 0 1 1 rks1 msl1 (mkCtResidues ct1) sl1 el1 = [0] ∧
      mkSlotConv2DResidues 1 17 0 0 1 1 rksClip mslClip (mkCtResidues ctClip) =
        mkCtResidues (mkSlotConv2D 0 0 1 1 rkClip msClip ctClip) ∧
      (mkSlotConv2DResidues 1 17 0 0 1 1 rksClip mslClip (mkCtResidues ctClip)).masks = [[6]] ∧
      (mkSlotConv2DResidues 1 17 0 0 1 1 rksClip mslClip (mkCtResidues ctClip)).body = [12] := by
  dsimp only
  refine ⟨mkSlotConv2DResidues_eq (m := 0) 0 (fun _ => by decide) _ _ _, ?_, ?_, ?_, ?_,
    mkSlotConv2DResidues_eq (m := 0) 0 (fun _ => by decide) _ _ _,
    by decide +kernel, by decide +kernel⟩
  · exact (mkSlotConv2DPartialsResidues_eq (m := 0) 2 0 (fun _ _ => by decide)
      _ _ _ _ _).trans (by simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)])
  · exact (mkSlotConv2DCombineResidues_eq (m := 0) 2 0 (fun _ => by decide)
      _ _ _ _ _).trans (by simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)])
  · exact (mkSlotConv2DBFVDecryptResidues_eq (m := 0) 0 _ _ _ _ _).trans (by
      have h0 : ∀ x : Negacyclic (ZMod 1) (2 ^ 0), x = 0 := fun x =>
        Negacyclic.ext <| funext fun _ => Subsingleton.elim _ 0
      simp [bfvDecrypt, h0, BFV.decrypt, Ciphertext.phase, ZMod.modulusSwitch, polyResidues])
  · exact (mkSlotConv2DBGVDecryptResidues_eq (m := 0) 0 (fun _ _ => by decide)
      _ _ _ _ _).trans (by
      have h0 : ∀ x : Negacyclic (ZMod 1) (2 ^ 0), x = 0 := fun x =>
        Negacyclic.ext <| funext fun _ => Subsingleton.elim _ 0
      simp only [bgvDecrypt, h0, BGV.decrypt, Ciphertext.phase]
      decide)

end Cslib.Crypto.RLWE.MultiKey
