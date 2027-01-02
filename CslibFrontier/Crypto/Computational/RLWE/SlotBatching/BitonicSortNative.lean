/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BFV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.CompareNative
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BitonicSort
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Packed BGV and BFV Bitonic Sorting

Provides full-input polynomial-time native `List ℕ` realizations, semantic agreement theorems,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` multi-tape Turing machine
witnesses for packed SIMD Batcher bitonic sorting over BGV and BFV ciphertexts in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BitonicSort.lean` (background:
[Batcher1968], [BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012],
[GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Centered CRT masks and partner pairing** (`slotMaskPolyResidues`, `partnerCtResidues`):
   reuses `slotEncodeResidues` with centered lift `valMinAbsResidue t` reduced modulo `q`, and
   pairs each slot with its bitonic partner at distance `2 ^ e` via `rotStepResidues` (computing
   `2 ^ e` with `powMod (d / 2) 2 e` when `e < d.size - 2` and saturating at `d / 2` otherwise so
   `e` stays binary while agreeing with `partnerCt` for all `e`).
2. **Single compare-and-exchange stages** (`slotBitonicStageBGVResidues`,
   `slotBitonicStageBFVResidues`): compose `partnerCtResidues`, `BGV.bgvLtResidues` /
   `BFV.bfvLtResidues`, centered `{0, 1}` and `{-1, 1}` CRT masks, and `BGV.bgvSelectResidues` /
   `BFV.bfvSelectResidues`.
3. **Layer runners, full sorting networks, and decrypt-and-decode pipelines**
   (`slotBitonicRunBGVResidues`, `slotBitonicRunBFVResidues`, `slotBitonicSortBGVResidues`,
   `slotBitonicSortBFVResidues`, `slotBitonicSortBGVDecryptResidues`,
   `slotBitonicSortBFVDecryptResidues`): fold comparator layers from `BitonicSort.schedule`, and
   compose full sorting with `BGV.bgvDecryptResidues` / `BFV.bfvDecryptResidues` and
   `slotDecodeResidues`.

## Scope

Parameters and keys (`b`, `ell`, `rlk`, `rotFwd`, `rotBwd`) are bundled in `BitonicSortKeys`
with `encBitonicSortKeys` and projection `bitonicSortKeysResidues`. On the `@[fun_prop]` PPT
witnesses, ring degree `d` and plaintext modulus `t` are encoded in unary (`encUnary`).
`slotMaskPolyResidues` and `partnerCtResidues` keep `t` in binary (`encNat`), and `q`, `ζ`,
`keys`, `asc`, `dLayer`, `e`, `sch`, `s`, and `ct` are encoded in binary throughout. The semantic
equivalences for BFV (`slotBitonicStageBFVResidues_eq`, `slotBitonicRunBFVResidues_eq`,
`slotBitonicSortBFVResidues_eq`, and `slotBitonicSortBFVDecryptResidues_eq`) hold for every
`q : ℕ` including `q = 0`, because `BFV.mul` collapses to zero at `q = 0`.
`slotMaskPolyResidues_eq`, `partnerCtResidues_eq`, and `slotBitonicSortBGVDecryptResidues_eq`
require `0 < q`, `slotBitonicStageBGVResidues_eq` guards `e < m - 1 → 0 < q`,
`slotBitonicRunBGVResidues_eq` guards `(∃ p ∈ sch, p.2 < m - 1) → 0 < q`, and
`slotBitonicSortBGVResidues_eq` guards `1 < m → 0 < q`. `partnerCtResidues_eq` is unconditional
in `e : ℕ`. Both `slotBitonicStageBGVResidues` and `slotBitonicStageBFVResidues` return `ct`
directly when `e ≥ d.size - 2` or `q = 0` so iterating layers stays bounded in polynomial time.
All semantic equivalences carry `[Fact t.Prime]`, `1 ≤ m`, and a primitive `(2 * 2 ^ m)`-th root
`ζ : ZMod t`. Noise bounds, sortedness, permutation preservation, and computational security remain
in `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BitonicSort.lean`.

Registered in `CslibFrontierResults.Entries.SlotBitonicSortNative` (`slot-bitonic-sort-native`).

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.BitonicSortKeys`,
  `Cslib.Crypto.RLWE.SlotBatching.encBitonicSortKeys`: bundled gadget parameters,
  relinearization key, and rotation key lists.
* `Cslib.Crypto.RLWE.SlotBatching.slotMaskPolyResidues`: native residue list of
  `castPoly (q := q) (slotMaskPoly hm ζ hprim f)`.
* `Cslib.Crypto.RLWE.SlotBatching.partnerCtResidues`: native residue-list partner pairing.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBFVResidues`: single BGV and BFV
  compare-and-exchange stages.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBFVResidues`: layer-list runners.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFVResidues`: full packed sorting networks.
* `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFVDecryptResidues`: end-to-end sort, decrypt,
  and slot-decode pipelines.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.slotMaskPolyResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.partnerCtResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicStageBFVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicRunBFVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFVResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.SlotBatching.slotBitonicSortBFVDecryptResidues_eq`: semantic agreement
  theorems.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotMaskPolyResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_partnerCtResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicStageBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicStageBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicRunBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicRunBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicSortBGVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicSortBFVResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicSortBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_slotBitonicSortBFVDecryptResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], AFIPS Spring Joint
  Computer Conference, pp. 307–314, 1968.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.BitonicSort Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Bundle and Native Bitonic-Sort Operations -/

/-- Parameter and evaluation-key bundle for packed BGV and BFV bitonic sorting. -/
@[ext]
structure BitonicSortKeys where
  /-- Decomposition bit-width `b`. -/
  b : ℕ
  /-- Decomposition length `ℓ`. -/
  ell : ℕ
  /-- Relinearization key residues `rlk`. -/
  rlk : List (List ℕ × List ℕ)
  /-- Forward rotation key residues `rotFwd` (length `m - 1`). -/
  rotFwd : List (List (List ℕ × List ℕ))
  /-- Backward rotation key residues `rotBwd` (length `m - 1`). -/
  rotBwd : List (List (List ℕ × List ℕ))

/-- Binary encoding of `BitonicSortKeys`. -/
enc_structure encBitonicSortKeys : BitonicSortKeys where
  b : encNat, ell : encNat, rlk : encKeySwitchKeyResidues,
    rotFwd : (encList encKeySwitchKeyResidues), rotBwd : (encList encKeySwitchKeyResidues)

/-- Native residue-list projection of gadget parameters, relinearization key, and rotation key
families into `BitonicSortKeys`. -/
@[expose] def bitonicSortKeysResidues {d q ℓ k : ℕ} (b : ℕ)
    (rlk : KeySwitchKey d q ℓ) (rotFwd rotBwd : Fin k → KeySwitchKey d q ℓ) : BitonicSortKeys :=
  ⟨b, ℓ, kskResidues rlk, List.ofFn fun i => kskResidues (rotFwd i),
    List.ofFn fun i => kskResidues (rotBwd i)⟩

/-- Native canonical mod-`q` residue list of `castPoly (q := q) (slotMaskPoly hm ζ hprim f)`,
composing `slotEncodeResidues` with centered lift `valMinAbsResidue t`. -/
@[expose] def slotMaskPolyResidues (t q ζ : ℕ) (f : List ℕ) : List ℕ :=
  (slotEncodeResidues t ζ (f, f)).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat

/-- Native partner pairing matching `partnerCt`, computing `2 ^ e` via `powMod (d / 2) 2 e` when
`e < d.size - 2` and saturating at `d / 2` otherwise so `e` stays binary while agreeing with
`partnerCt` for all `e`. -/
@[expose] def partnerCtResidues (d t q ζ b ℓ : ℕ)
    (kFwd kBwd : List (List ℕ × List ℕ)) (e : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let half := d / 2
  let sh := if half = 0 then 0 else if e < d.size - 2 then powMod half 2 e else half
  let ctF := rotStepResidues d q b ℓ sh kFwd ct
  let ctB := rotStepResidues d q b ℓ (half - sh) kBwd ct
  let mF := slotMaskPolyResidues t q ζ
    ((List.range half).map fun col => if col.bits.getD e false then 0 else 1 % t)
  let mB := slotMaskPolyResidues t q ζ
    ((List.range half).map fun col => if col.bits.getD e false then 1 % t else 0)
  ctAddResidues q (ctMulConstResidues d q mF ctF) (ctMulConstResidues d q mB ctB)

/-- Native single compare-and-exchange stage `(dLayer, e)` in packed BGV. Returns `ct` directly
when `e ≥ d.size - 2` or `q = 0`. -/
@[expose] def slotBitonicStageBGVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (dLayer e : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let τ := d.size - 2
  if e < τ ∧ q ≠ 0 then
    let half := d / 2
    let ctP := partnerCtResidues d t q ζ keys.b keys.ell
      (keys.rotFwd.getD e []) (keys.rotBwd.getD e []) e ct
    let cLt := BGV.bgvLtResidues d t q keys.b keys.ell keys.rlk ct ctP
    let wm (col : ℕ) : Bool :=
      col.bits.getD e false == !(if τ ≤ dLayer then asc else !col.bits.getD dLayer false)
    let minPt := slotMaskPolyResidues t q ζ
      ((List.range half).map fun col => if wm col then 1 % t else 0)
    let signPt := slotMaskPolyResidues t q ζ
      ((List.range half).map fun col => if wm col then (t - 1) % t else 1 % t)
    let sel := ctAddResidues q (List.replicate d 0, minPt) (ctMulConstResidues d q signPt cLt)
    BGV.bgvSelectResidues d q keys.b keys.ell keys.rlk sel ctP ct
  else ct

/-- Native single compare-and-exchange stage `(dLayer, e)` in packed BFV. Returns `ct` directly
when `e ≥ d.size - 2` or `q = 0`. -/
@[expose] def slotBitonicStageBFVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (dLayer e : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let τ := d.size - 2
  if e < τ ∧ q ≠ 0 then
    let half := d / 2
    let ctP := partnerCtResidues d t q ζ keys.b keys.ell
      (keys.rotFwd.getD e []) (keys.rotBwd.getD e []) e ct
    let cLt := BFV.bfvLtResidues d t q keys.b keys.ell keys.rlk ct ctP
    let wm (col : ℕ) : Bool :=
      col.bits.getD e false == !(if τ ≤ dLayer then asc else !col.bits.getD dLayer false)
    let minList := (List.range half).map fun col => if wm col then 1 % t else 0
    let minPt := BFV.bfvTrivialCtResidues d t q
      ((slotEncodeResidues t ζ (minList, minList)).map Int.ofNat)
    let signPt := slotMaskPolyResidues t q ζ
      ((List.range half).map fun col => if wm col then (t - 1) % t else 1 % t)
    let sel := ctAddResidues q minPt (ctMulConstResidues d q signPt cLt)
    BFV.bfvSelectResidues d t q keys.b keys.ell keys.rlk sel ctP ct
  else ct

/-- Native runner folding a list of bitonic comparator layers in packed BGV. -/
@[expose] def slotBitonicRunBGVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (sch : List (ℕ × ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  sch.foldl (fun acc p => slotBitonicStageBGVResidues d t q ζ keys asc p.1 p.2 acc) ct

/-- Native runner folding a list of bitonic comparator layers in packed BFV. -/
@[expose] def slotBitonicRunBFVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (sch : List (ℕ × ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  sch.foldl (fun acc p => slotBitonicStageBFVResidues d t q ζ keys asc p.1 p.2 acc) ct

/-- Full native packed SIMD bitonic sort in BGV over `BitonicSort.schedule (d.size - 2)`. -/
@[expose] def slotBitonicSortBGVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let sch := (List.range (d.size - 2)).flatMap fun i =>
    (List.range (i + 1)).reverse.map fun e => (i + 1, e)
  slotBitonicRunBGVResidues d t q ζ keys asc sch ct

/-- Full native packed SIMD bitonic sort in BFV over `BitonicSort.schedule (d.size - 2)`. -/
@[expose] def slotBitonicSortBFVResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let sch := (List.range (d.size - 2)).flatMap fun i =>
    (List.range (i + 1)).reverse.map fun e => (i + 1, e)
  slotBitonicRunBFVResidues d t q ζ keys asc sch ct

/-- End-to-end native packed BGV bitonic sort, decryption, and slot decoding. -/
@[expose] def slotBitonicSortBGVDecryptResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ
    (BGV.bgvDecryptResidues d t q s (slotBitonicSortBGVResidues d t q ζ keys asc ct))

/-- End-to-end native packed BFV bitonic sort, decryption, and slot decoding. -/
@[expose] def slotBitonicSortBFVDecryptResidues (d t q ζ : ℕ) (keys : BitonicSortKeys)
    (asc : Bool) (s : List ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ
    (BFV.bfvDecryptResidues d t q s (slotBitonicSortBFVResidues d t q ζ keys asc ct))

/-! ### 2. Semantic Agreement Theorems -/

private theorem size_two_pow_sub_two {m : ℕ} (hm : 1 ≤ m) : (2 ^ m).size - 2 = m - 1 := by
  have hs : (2 ^ m).size = m + 1 := Nat.size_pow
  omega

private theorem schedule_eq_flatMap (τ : ℕ) :
    schedule τ =
      (List.range τ).flatMap fun i => (List.range (i + 1)).reverse.map fun e => (i + 1, e) := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [schedule, ih]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem wantMinBit_bits_eq (m dLayer e : ℕ) (asc : Bool) (col : ℕ) :
    (col.bits.getD e false == !(if m - 1 ≤ dLayer then asc else !col.bits.getD dLayer false)) =
      wantMinBit m dLayer e asc col := by
  simp only [wantMinBit, dirFn, BinarySub.bits_getD]

/-- `slotMaskPolyResidues` agrees with `polyResidues (castPoly (slotMaskPoly hm ζ hprim f)).coeffs`
whenever `0 < q`. -/
theorem slotMaskPolyResidues_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : 0 < q)
    (f : Fin (2 ^ m / 2) → ZMod t) :
    slotMaskPolyResidues t q ζ.val (List.ofFn fun col => (f col).val) =
      polyResidues (castPoly (q := q) (slotMaskPoly hm ζ hprim f)).coeffs := by
  let : NeZero q := ⟨hq.ne'⟩
  have hmat : (List.ofFn fun col => (f col).val, List.ofFn fun col => (f col).val) =
      slotMatrixResidues fun _ col => f col := rfl
  rw [slotMaskPolyResidues, hmat, slotEncodeResidues_eq hm ζ hprim, polyResidues, polyResidues,
    List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  simp only [Function.comp_apply, valMinAbsResidue_val, slotMaskPoly, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly, ZMod.toNat_emod_eq_val]

private theorem powMod_half_eq_two_pow {m e : ℕ} (hm : 1 ≤ m) (he : e < m - 1) :
    powMod (2 ^ m / 2) 2 e = 2 ^ e := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  rw [hh, powMod_of_ne_zero (Nat.two_pow_pos _).ne',
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two he)]

private theorem slotMask_bool_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : 0 < q)
    (pred : ℕ → Bool) (a b : ZMod t) :
    slotMaskPolyResidues t q ζ.val
        ((List.range (2 ^ m / 2)).map fun col => if pred col then a.val else b.val) =
      polyResidues (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
        if pred col.val then a else b)).coeffs := by
  rw [← slotMaskPolyResidues_eq hm ζ hprim hq]
  congr 1
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn <| funext fun col => by cases pred col.val <;> rfl

private theorem rotStep_two_pow_of_ge {m q ℓ : ℕ} (hm : 1 ≤ m) (b e : ℕ) (he : m - 1 ≤ e)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    rotStep b ℓ (2 ^ (m - 1)) ksk ct = rotStep b ℓ (2 ^ e) ksk ct := by
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  have hmod (r : ℕ) (hr : 2 ^ (m - 1) ∣ r) : Nat.powMod 5 r (2 * 2 ^ m) = 1 := by
    obtain ⟨k, rfl⟩ := hr
    have h1 : ((5 ^ (2 ^ (m - 1) * k) : ℕ) : ZMod (2 * 2 ^ m)) = 1 := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← hh,
        zmod_five_pow_halfDim_eq_one hm, one_pow]
    have hgt : 1 < 2 * 2 ^ m :=
      lt_of_lt_of_le one_lt_two (Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos m))
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one'' (by omega), ← Nat.powMod_def] at hval
  simp only [rotStep, (Nat.two_pow_pos (m - 1)).ne', (Nat.two_pow_pos e).ne', ↓reduceIte,
    automorphKeySwitch, Ciphertext.mapAut, hmod _ dvd_rfl, hmod _ (Nat.pow_dvd_pow 2 he)]

private theorem slotMask_sign_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : 0 < q) (pred : ℕ → Bool) :
    slotMaskPolyResidues t q ζ.val
        ((List.range (2 ^ m / 2)).map fun col => if pred col then (t - 1) % t else 1 % t) =
      polyResidues (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
        if pred col.val then -1 else 1)).coeffs := by
  have ht : ((-1 : ZMod t)).val = (t - 1) % t := by
    have h : ((-1 : ZMod t)) = ((t - 1 : ℕ) : ZMod t) := by
      rw [Nat.cast_sub (NeZero.pos t), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [h, ZMod.val_natCast]
  rw [← ht, ← ZMod.val_one_eq_one_mod t]
  exact slotMask_bool_eq hm ζ hprim hq pred (-1) 1

private theorem slotMask_zero_one_eq {m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : 0 < q) (pred : ℕ → Bool) :
    slotMaskPolyResidues t q ζ.val
        ((List.range (2 ^ m / 2)).map fun col => if pred col then 1 % t else 0) =
      polyResidues (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
        if pred col.val then 1 else 0)).coeffs := by
  rw [← ZMod.val_one_eq_one_mod t, show (0 : ℕ) = (0 : ZMod t).val from ZMod.val_zero.symm]
  exact slotMask_bool_eq hm ζ hprim hq pred 1 0

/-- `partnerCtResidues` agrees with `ctResidues (partnerCt ...)` whenever `0 < q`, for every
`e : ℕ`. -/
theorem partnerCtResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b e : ℕ) (hq : 0 < q)
    (kFwd kBwd : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    partnerCtResidues (2 ^ m) t q ζ.val b ℓ (kskResidues kFwd) (kskResidues kBwd) e
        (ctResidues ct) =
      ctResidues (partnerCt hm ζ hprim b ℓ kFwd kBwd e ct) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hh : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  rw [partnerCtResidues]
  dsimp only
  have hbits0 : (fun col : ℕ => if col.bits.getD e false then 0 else 1 % t) =
      (fun col : ℕ => if !col.testBit e then 1 % t else 0) :=
    funext fun col => by
      rw [BinarySub.bits_getD]
      cases col.testBit e <;> rfl
  have hbits1 : (fun col : ℕ => if col.bits.getD e false then 1 % t else 0) =
      (fun col : ℕ => if col.testBit e then 1 % t else 0) :=
    funext fun col => by rw [BinarySub.bits_getD]
  have hrot := size_two_pow_sub_two hm
  rw [ite_eq_right (hh ▸ (Nat.two_pow_pos _).ne'), hrot]
  have hpair :
      rotStepResidues (2 ^ m) q b ℓ
          (if e < m - 1 then powMod (2 ^ m / 2) 2 e else 2 ^ m / 2)
          (kskResidues kFwd) (ctResidues ct) = ctResidues (rotStep b ℓ (2 ^ e) kFwd ct) ∧
      rotStepResidues (2 ^ m) q b ℓ
          (2 ^ m / 2 - if e < m - 1 then powMod (2 ^ m / 2) 2 e else 2 ^ m / 2)
          (kskResidues kBwd) (ctResidues ct) =
        ctResidues (rotStep b ℓ (2 ^ (m - 1) - 2 ^ e) kBwd ct) := by
    by_cases he : e < m - 1
    · simp only [ite_eq_left he, powMod_half_eq_two_pow hm he]
      rw [hh]
      exact ⟨rotStepResidues_eq b (2 ^ e) (fun _ => hq) kFwd ct,
        rotStepResidues_eq b (2 ^ (m - 1) - 2 ^ e) (fun _ => hq) kBwd ct⟩
    · have hge : m - 1 ≤ e := Nat.le_of_not_lt he
      have hsub := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right two_pos hge)
      simp only [ite_eq_right he, hh, Nat.sub_self, hsub]
      exact ⟨(rotStepResidues_eq b (2 ^ (m - 1)) (fun _ => hq) kFwd ct).trans
          (congrArg ctResidues (rotStep_two_pow_of_ge hm b e hge kFwd ct)),
        rotStepResidues_eq b 0 (fun _ => hq) kBwd ct⟩
  rw [hpair.1, hpair.2, hbits0, hbits1,
    slotMask_zero_one_eq hm ζ hprim hq (fun col => !col.testBit e),
    slotMask_zero_one_eq hm ζ hprim hq (fun col => col.testBit e),
    ctMulConstResidues_eq, ctMulConstResidues_eq, ctAddResidues_eq, partnerCt,
    materializeCiphertext_eq, materializePoly_eq, materializePoly_eq]
  exact congrArg (fun f => ctResidues
    (Ciphertext.mulConst (castPoly (q := q) (slotMaskPoly hm ζ hprim f)) _ + _))
    (funext fun col => by cases col.val.testBit e <;> rfl)

/-- `slotBitonicStageBGVResidues` agrees with `ctResidues (slotBitonicStageBGV ...)` whenever
`e < m - 1 → 0 < q`. -/
theorem slotBitonicStageBGVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b dLayer e : ℕ) (hq : e < m - 1 → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) :
    slotBitonicStageBGVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc dLayer e (ctResidues ct) =
      ctResidues (slotBitonicStageBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc dLayer e ct) := by
  by_cases he : e < m - 1
  · have hqpos : 0 < q := hq he
    let : NeZero q := ⟨hqpos.ne'⟩
    rw [slotBitonicStageBGVResidues, size_two_pow_sub_two hm,
      ite_eq_left ⟨he, hqpos.ne'⟩, slotBitonicStageBGV, dite_eq_left he]
    dsimp only [bitonicSortKeysResidues]
    simp only [List.getD_ofFn_of_lt _ he [], wantMinBit_bits_eq]
    rw [partnerCtResidues_eq hm ζ hprim b e hqpos (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) ct,
      BGV.bgvLtResidues_eq rlk _ _ (fun _ _ => hqpos),
      slotMask_zero_one_eq hm ζ hprim hqpos, slotMask_sign_eq hm ζ hprim hqpos,
      ctMulConstResidues_eq,
      show (List.replicate (2 ^ m) 0,
          polyResidues (castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
            if wantMinBit m dLayer e asc col.val then 1 else 0)).coeffs) =
        ctResidues (⟨0, castPoly (q := q) (slotMaskPoly hm ζ hprim fun col =>
          if wantMinBit m dLayer e asc col.val then 1 else 0)⟩ : Ciphertext (2 ^ m) q) by
          simp [ctResidues, polyResidues_zero],
      ctAddResidues_eq,
      BGV.bgvSelectResidues_eq rlk _ _ _ (fun _ => hqpos),
      materializeCiphertext_eq, materializePoly_eq, materializePoly_eq]
  · simp [slotBitonicStageBGVResidues, slotBitonicStageBGV, size_two_pow_sub_two hm, he]

/-- `slotBitonicStageBFVResidues` agrees with `ctResidues (slotBitonicStageBFV ...)` for all
`q : ℕ` (including `q = 0`, where `BFV.mul` collapses to zero). -/
theorem slotBitonicStageBFVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b dLayer e : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) :
    slotBitonicStageBFVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc dLayer e (ctResidues ct) =
      ctResidues (slotBitonicStageBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc dLayer e ct) := by
  by_cases he : e < m - 1
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [slotBitonicStageBFVResidues, size_two_pow_sub_two hm, he, ne_eq,
        not_true_eq_false, and_false, ↓reduceIte, slotBitonicStageBFV, dite_eq_left he,
        BFV.bfvSelect, BFV.bfvMul_zero_q0, materializeCiphertext_eq]
      exact congrArg ctResidues (Ciphertext.ext (add_zero _).symm (add_zero _).symm)
    · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      let : NeZero q := ⟨hq0⟩
      rw [slotBitonicStageBFVResidues, size_two_pow_sub_two hm, ite_eq_left ⟨he, hq0⟩,
        slotBitonicStageBFV, dite_eq_left he]
      dsimp only [bitonicSortKeysResidues]
      simp only [List.getD_ofFn_of_lt _ he [], wantMinBit_bits_eq]
      have hminEnc : (slotEncodeResidues t ζ.val
          ((List.range (2 ^ m / 2)).map fun col => if wantMinBit m dLayer e asc col
              then 1 % t else 0,
           (List.range (2 ^ m / 2)).map fun col => if wantMinBit m dLayer e asc col
              then 1 % t else 0)).map Int.ofNat =
          List.ofFn (BFV.plainLift ((batchEquiv hm ζ hprim).symm fun _ col =>
            if wantMinBit m dLayer e asc col.val then 1 else 0)).coeffs := by
        have hpair : ((List.range (2 ^ m / 2)).map fun col =>
            if wantMinBit m dLayer e asc col then 1 % t else 0) =
            List.ofFn fun col : Fin (2 ^ m / 2) =>
              ((if wantMinBit m dLayer e asc col.val then (1 : ZMod t) else 0)).val := by
          rw [List.map_range_eq_ofFn]
          exact congrArg List.ofFn <| funext fun col => by
            cases wantMinBit m dLayer e asc col.val <;> simp [ZMod.val_one_eq_one_mod]
        rw [hpair, show (List.ofFn fun col : Fin (2 ^ m / 2) =>
            ((if wantMinBit m dLayer e asc col.val then (1 : ZMod t) else 0)).val,
            List.ofFn fun col : Fin (2 ^ m / 2) =>
            ((if wantMinBit m dLayer e asc col.val then (1 : ZMod t) else 0)).val) =
          slotMatrixResidues (fun _ col =>
            if wantMinBit m dLayer e asc col.val then (1 : ZMod t) else 0) from rfl,
          slotEncodeResidues_eq hm ζ hprim, polyResidues, List.map_ofFn]
        rfl
      rw [partnerCtResidues_eq hm ζ hprim b e hqpos (rotFwd ⟨e, he⟩) (rotBwd ⟨e, he⟩) ct,
        BFV.bfvLtResidues_eq rlk _ _ (fun _ _ _ => hqpos),
        hminEnc, BFV.bfvTrivialCtResidues_eq, slotMask_sign_eq hm ζ hprim hqpos,
        ctMulConstResidues_eq, ctAddResidues_eq, BFV.bfvSelectResidues_eq,
        materializeCiphertext_eq, materializePoly_eq, materializePoly_eq]
  · simp [slotBitonicStageBFVResidues, slotBitonicStageBFV, size_two_pow_sub_two hm, he]

/-- `slotBitonicRunBGVResidues` agrees with `ctResidues (slotBitonicRunBGV ...)` whenever
`(∃ p ∈ sch, p.2 < m - 1) → 0 < q`. -/
theorem slotBitonicRunBGVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ) (sch : List (ℕ × ℕ))
    (hq : (∃ p ∈ sch, p.2 < m - 1) → 0 < q) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) :
    slotBitonicRunBGVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc sch (ctResidues ct) =
      ctResidues (slotBitonicRunBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc sch ct) := by
  induction sch generalizing ct with
  | nil => rfl
  | cons p rest ih =>
    simp only [slotBitonicRunBGVResidues, List.foldl_cons, slotBitonicRunBGV]
    rw [slotBitonicStageBGVResidues_eq hm ζ hprim b p.1 p.2
        (fun he => hq ⟨p, List.mem_cons_self, he⟩) rlk rotFwd rotBwd asc ct]
    exact ih (fun ⟨p', hp', he'⟩ => hq ⟨p', List.mem_cons_of_mem p hp', he'⟩) _

/-- `slotBitonicRunBFVResidues` agrees with `ctResidues (slotBitonicRunBFV ...)` for all `q : ℕ`
(including `q = 0`). -/
theorem slotBitonicRunBFVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (sch : List (ℕ × ℕ)) (ct : Ciphertext (2 ^ m) q) :
    slotBitonicRunBFVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc sch (ctResidues ct) =
      ctResidues (slotBitonicRunBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc sch ct) := by
  induction sch generalizing ct with
  | nil => rfl
  | cons p rest ih =>
    simp only [slotBitonicRunBFVResidues, List.foldl_cons, slotBitonicRunBFV]
    rw [slotBitonicStageBFVResidues_eq hm ζ hprim b p.1 p.2 rlk rotFwd rotBwd asc ct]
    exact ih _

/-- `slotBitonicSortBGVResidues` agrees with `ctResidues (slotBitonicSortBGV ...)` whenever
`1 < m → 0 < q` (at `m = 1`, `schedule 0 = []` and both sides return `ct` even at `q = 0`). -/
theorem slotBitonicSortBGVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ) (hq : 1 < m → 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) :
    slotBitonicSortBGVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc (ctResidues ct) =
      ctResidues (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct) := by
  rw [slotBitonicSortBGVResidues, size_two_pow_sub_two hm, ← schedule_eq_flatMap,
    slotBitonicSortBGV]
  refine slotBitonicRunBGVResidues_eq hm ζ hprim b _ ?_ rlk rotFwd rotBwd asc ct
  rintro ⟨p, -, he⟩
  exact hq (by omega)

/-- `slotBitonicSortBFVResidues` agrees with `ctResidues (slotBitonicSortBFV ...)` for all `q : ℕ`
(including `q = 0`). -/
theorem slotBitonicSortBFVResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (ct : Ciphertext (2 ^ m) q) :
    slotBitonicSortBFVResidues (2 ^ m) t q ζ.val (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc (ctResidues ct) =
      ctResidues (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct) := by
  rw [slotBitonicSortBFVResidues, size_two_pow_sub_two hm, ← schedule_eq_flatMap,
    slotBitonicSortBFV]
  exact slotBitonicRunBFVResidues_eq hm ζ hprim b rlk rotFwd rotBwd asc _ ct

/-- `slotBitonicSortBGVDecryptResidues` agrees with
`slotMatrixResidues (batchEquiv hm ζ hprim (BGV.decrypt t s (slotBitonicSortBGV ...)))` whenever
`0 < q`. -/
theorem slotBitonicSortBGVDecryptResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ) (hq : 0 < q)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    slotBitonicSortBGVDecryptResidues (2 ^ m) t q ζ.val
        (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc (polyResidues s.coeffs) (ctResidues ct) =
      slotMatrixResidues (batchEquiv hm ζ hprim
        (BGV.decrypt t s (slotBitonicSortBGV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [slotBitonicSortBGVDecryptResidues,
    slotBitonicSortBGVResidues_eq hm ζ hprim b (fun _ => hq) rlk rotFwd rotBwd asc ct,
    BGV.bgvDecryptResidues_eq, slotDecodeResidues_eq hm ζ hprim]

/-- `slotBitonicSortBFVDecryptResidues` agrees with
`slotMatrixResidues (batchEquiv hm ζ hprim (BFV.decrypt t s (slotBitonicSortBFV ...)))` for all
`q : ℕ` (including `q = 0`). -/
theorem slotBitonicSortBFVDecryptResidues_eq {m t q ℓ : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (asc : Bool)
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    slotBitonicSortBFVDecryptResidues (2 ^ m) t q ζ.val
        (bitonicSortKeysResidues b rlk rotFwd rotBwd)
        asc (polyResidues s.coeffs) (ctResidues ct) =
      slotMatrixResidues (batchEquiv hm ζ hprim
        (BFV.decrypt t s (slotBitonicSortBFV hm ζ hprim b ℓ rlk rotFwd rotBwd asc ct))) := by
  rw [slotBitonicSortBFVDecryptResidues,
    slotBitonicSortBFVResidues_eq hm ζ hprim b rlk rotFwd rotBwd asc ct,
    BFV.bfvDecryptResidues_eq, slotDecodeResidues_eq hm ζ hprim]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

private theorem ctSelect_polyTime_bounds (d q : ℕ) (hq : q ≠ 0) (ctC ctX ctY : List ℕ × List ℕ)
    {mul : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ}
    (hmul : ∀ a c, (mul a c).1.length ≤ d ∧ (mul a c).2.length ≤ d ∧
      (∀ r ∈ (mul a c).1, r < q) ∧ (∀ r ∈ (mul a c).2, r < q)) :
    (ctSelectWithResidues q mul ctC ctX ctY).1.length ≤ d ∧
      (ctSelectWithResidues q mul ctC ctX ctY).2.length ≤ d ∧
      (∀ r ∈ (ctSelectWithResidues q mul ctC ctX ctY).1, r < q) ∧
      (∀ r ∈ (ctSelectWithResidues q mul ctC ctX ctY).2, r < q) := by
  have hb := hmul ctC (ctSubResidues q ctX ctY)
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  refine ⟨by
      simp only [ctSelectWithResidues, ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega,
    by
      simp only [ctSelectWithResidues, ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega, ?_, ?_⟩ <;>
  · intro r hr
    simp only [ctSelectWithResidues, ctAddResidues, addResidues, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact Nat.mod_lt _ hpos

/-- `slotMaskPolyResidues` is computable in polynomial time with binary `t`, `q`, `ζ`, and `f`. -/
@[fun_prop]
theorem computableInPolyTime_slotMaskPolyResidues {α : Type} {enc : α ↪ List Bool}
    {t q ζ : α → ℕ} {f : α → List ℕ}
    (ht : ComputableInPolyTime t enc encNat) (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat) (hf : ComputableInPolyTime f enc (encList encNat)) :
    ComputableInPolyTime (fun x => slotMaskPolyResidues (t x) (q x) (ζ x) (f x))
      enc (encList encNat) := by
  have _ := @ComputableInPolyTime.valMinAbsResidue
  realize_ppt [slotMaskPolyResidues]

/-- `partnerCtResidues` is computable in polynomial time with unary `d` and binary `t`, `q`, `ζ`,
`b`, `ℓ`, `kFwd`, `kBwd`, `e`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_partnerCtResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ b ℓ e : α → ℕ} {kFwd kBwd : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkF : ComputableInPolyTime kFwd enc encKeySwitchKeyResidues)
    (hkB : ComputableInPolyTime kBwd enc encKeySwitchKeyResidues)
    (he : ComputableInPolyTime e enc encNat) (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => partnerCtResidues (d x) (t x) (q x) (ζ x) (b x) (ℓ x) (kFwd x) (kBwd x) (e x)
        (ct x))
      enc encCtResidues := by
  have hsh : ComputableInPolyTime
      (fun x => if d x / 2 = 0 then 0 else if e x < (d x).size - 2 then powMod (d x / 2) 2 (e x)
        else d x / 2)
      enc encNat := by
    have _ : ComputableInPolyTime (fun x => powMod (d x / 2) 2 (e x)) enc encNat :=
      computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) he
    realize_ppt
  have hctF : ComputableInPolyTime (fun x =>
      rotStepResidues (d x) (q x) (b x) (ℓ x)
        (if d x / 2 = 0 then 0 else if e x < (d x).size - 2 then powMod (d x / 2) 2 (e x)
          else d x / 2)
        (kFwd x) (ct x))
      enc encCtResidues := by realize_ppt
  have hctB : ComputableInPolyTime (fun x =>
      rotStepResidues (d x) (q x) (b x) (ℓ x)
        (d x / 2 - if d x / 2 = 0 then 0 else if e x < (d x).size - 2 then powMod (d x / 2) 2 (e x)
          else d x / 2)
        (kBwd x) (ct x))
      enc encCtResidues := by realize_ppt
  have hbit : ComputableInPolyTime (fun p : α × ℕ => p.2.bits.getD (e p.1) false)
      (encProd enc encUnary) encBool :=
    ComputableInPolyTime.listGetD_binary false (by realize_ppt) (by realize_ppt)
  have hmF : ComputableInPolyTime (fun x =>
      slotMaskPolyResidues (t x) (q x) (ζ x)
        ((List.range (d x / 2)).map fun col => if col.bits.getD (e x) false then 0 else 1 % t x))
      enc (encList encNat) :=
    computableInPolyTime_slotMaskPolyResidues ht hq hζ (by realize_ppt)
  have hmB : ComputableInPolyTime (fun x =>
      slotMaskPolyResidues (t x) (q x) (ζ x)
        ((List.range (d x / 2)).map fun col => if col.bits.getD (e x) false then 1 % t x else 0))
      enc (encList encNat) :=
    computableInPolyTime_slotMaskPolyResidues ht hq hζ (by realize_ppt)
  exact computableInPolyTime_ctAddResidues hq
    (computableInPolyTime_ctMulConstResidues hd hq hmF hctF)
    (computableInPolyTime_ctMulConstResidues hd hq hmB hctB)

private theorem computableInPolyTime_bitonicStageInputs {α : Type} {enc : α ↪ List Bool}
    {d t q ζ dLayer e : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hdL : ComputableInPolyTime dLayer enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    let minL := fun x => (List.range (d x / 2)).map fun col =>
      if (col.bits.getD (e x) false ==
        !(if (d x).size - 2 ≤ dLayer x then asc x else !col.bits.getD (dLayer x) false))
      then 1 % t x else 0
    let signL := fun x => (List.range (d x / 2)).map fun col =>
      if (col.bits.getD (e x) false ==
        !(if (d x).size - 2 ≤ dLayer x then asc x else !col.bits.getD (dLayer x) false))
      then (t x - 1) % t x else 1 % t x
    let ctP := fun x => partnerCtResidues (d x) (t x) (q x) (ζ x) (keys x).b (keys x).ell
      ((keys x).rotFwd.getD (e x) []) ((keys x).rotBwd.getD (e x) []) (e x) (ct x)
    ComputableInPolyTime (fun x => (keys x).b) enc encNat ∧
      ComputableInPolyTime (fun x => (keys x).ell) enc encNat ∧
      ComputableInPolyTime (fun x => (keys x).rlk) enc encKeySwitchKeyResidues ∧
      ComputableInPolyTime ctP enc encCtResidues ∧
      ComputableInPolyTime minL enc (encList encNat) ∧
      ComputableInPolyTime (fun x => slotMaskPolyResidues (t x) (q x) (ζ x) (signL x))
        enc (encList encNat) := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have hbK : ComputableInPolyTime (fun x => (keys x).b) enc encNat := by realize_ppt
  have hℓK : ComputableInPolyTime (fun x => (keys x).ell) enc encNat := by realize_ppt
  have hrlk : ComputableInPolyTime (fun x => (keys x).rlk) enc encKeySwitchKeyResidues := by
    realize_ppt
  have hkF : ComputableInPolyTime (fun x => (keys x).rotFwd.getD (e x) []) enc
      encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary [] (by realize_ppt) he
  have hkB : ComputableInPolyTime (fun x => (keys x).rotBwd.getD (e x) []) enc
      encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary [] (by realize_ppt) he
  have hbe : ComputableInPolyTime (fun p : α × ℕ => p.2.bits.getD (e p.1) false)
      (encProd enc encUnary) encBool :=
    ComputableInPolyTime.listGetD_binary false (by realize_ppt) (by realize_ppt)
  have hbd : ComputableInPolyTime (fun p : α × ℕ => p.2.bits.getD (dLayer p.1) false)
      (encProd enc encUnary) encBool :=
    ComputableInPolyTime.listGetD_binary false (by realize_ppt) (by realize_ppt)
  exact ⟨hbK, hℓK, hrlk,
    computableInPolyTime_partnerCtResidues hd htBin hq hζ hbK hℓK hkF hkB he hct,
    by realize_ppt,
    computableInPolyTime_slotMaskPolyResidues htBin hq hζ (by realize_ppt)⟩

/-- `slotBitonicStageBGVResidues` is computable in polynomial time with unary `d` and `t`, and
binary `q`, `ζ`, `keys`, `asc`, `dLayer`, `e`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicStageBGVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ dLayer e : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hdL : ComputableInPolyTime dLayer enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicStageBGVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (dLayer x)
        (e x) (ct x))
      enc encCtResidues := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  obtain ⟨hbK, hℓK, hrlk, hctP, hminL, hsign⟩ :=
    computableInPolyTime_bitonicStageInputs hd ht hq hζ hkeys hasc hdL he hct
  have hcLt := BGV.computableInPolyTime_bgvLtResidues hd ht hq hbK hℓK hrlk hct hctP
  have hmin := computableInPolyTime_slotMaskPolyResidues htBin hq hζ hminL
  have hsel := computableInPolyTime_ctAddResidues hq
    ((by realize_ppt : ComputableInPolyTime (fun x => List.replicate (d x) 0) enc
      (encList encNat)).prod hmin)
    (computableInPolyTime_ctMulConstResidues hd hq hsign hcLt)
  have hbody := BGV.computableInPolyTime_bgvSelectResidues hd hq hbK hℓK hrlk hsel hctP hct
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (e x < (d x).size - 2 ∧ q x ≠ 0))
      enc encBool) hbody hct).of_enc_eq fun x => by
    by_cases h : e x < (d x).size - 2 ∧ q x ≠ 0 <;> simp [slotBitonicStageBGVResidues, h]

/-- `slotBitonicStageBFVResidues` is computable in polynomial time with unary `d` and `t`, and
binary `q`, `ζ`, `keys`, `asc`, `dLayer`, `e`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicStageBFVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ dLayer e : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hdL : ComputableInPolyTime dLayer enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicStageBFVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (dLayer x)
        (e x) (ct x))
      enc encCtResidues := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  obtain ⟨hbK, hℓK, hrlk, hctP, hminL, hsign⟩ :=
    computableInPolyTime_bitonicStageInputs hd ht hq hζ hkeys hasc hdL he hct
  have hcLt := BFV.computableInPolyTime_bfvLtResidues hd ht hq hbK hℓK hrlk hct hctP
  have hminInt : ComputableInPolyTime (fun x =>
      (slotEncodeResidues (t x) (ζ x)
        ((List.range (d x / 2)).map fun col =>
          if (col.bits.getD (e x) false ==
            !(if (d x).size - 2 ≤ dLayer x then asc x else !col.bits.getD (dLayer x) false))
          then 1 % t x else 0,
         (List.range (d x / 2)).map fun col =>
          if (col.bits.getD (e x) false ==
            !(if (d x).size - 2 ≤ dLayer x then asc x else !col.bits.getD (dLayer x) false))
          then 1 % t x else 0)).map Int.ofNat) enc (encList encIntBin) := by
    have _ := computableInPolyTime_slotEncodeResidues htBin hζ (hminL.prod hminL)
    have _ : ComputableInPolyTime (fun p : α × ℕ => Int.ofNat p.2) (encProd enc encNat)
        encIntBin := ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd enc encNat)
    realize_ppt
  have hminPt := BFV.computableInPolyTime_bfvTrivialCtResidues hd htBin hq hminInt
  have hsel := computableInPolyTime_ctAddResidues hq hminPt
    (computableInPolyTime_ctMulConstResidues hd hq hsign hcLt)
  have hbody := BFV.computableInPolyTime_bfvSelectResidues hd htBin hq hbK hℓK hrlk hsel hctP hct
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (e x < (d x).size - 2 ∧ q x ≠ 0))
      enc encBool) hbody hct).of_enc_eq fun x => by
    by_cases h : e x < (d x).size - 2 ∧ q x ≠ 0 <;> simp [slotBitonicStageBFVResidues, h]

private theorem computableInPolyTime_slotBitonicRunWith {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {sch : α → List (ℕ × ℕ)} {ct : α → List ℕ × List ℕ}
    (stage : ℕ → ℕ → ℕ → ℕ → BitonicSortKeys → Bool → ℕ → ℕ → List ℕ × List ℕ → List ℕ × List ℕ)
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hsch : ComputableInPolyTime sch enc (encList (encProd encNat encNat)))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hstage_ppt : ∀ {β : Type} {encβ : β ↪ List Bool}
      {d' t' q' ζ' dL e : β → ℕ} {keys' : β → BitonicSortKeys} {asc' : β → Bool}
      {ct' : β → List ℕ × List ℕ},
      ComputableInPolyTime d' encβ encUnary → ComputableInPolyTime t' encβ encUnary →
      ComputableInPolyTime q' encβ encNat → ComputableInPolyTime ζ' encβ encNat →
      ComputableInPolyTime keys' encβ encBitonicSortKeys → ComputableInPolyTime asc' encβ encBool →
      ComputableInPolyTime dL encβ encNat → ComputableInPolyTime e encβ encNat →
      ComputableInPolyTime ct' encβ encCtResidues →
      ComputableInPolyTime
        (fun x => stage (d' x) (t' x) (q' x) (ζ' x) (keys' x) (asc' x) (dL x) (e x) (ct' x))
        encβ encCtResidues)
    (hstage_bd : ∀ d' t' q' ζ' keys' asc' dL e acc, e < d'.size - 2 → q' ≠ 0 →
      (stage d' t' q' ζ' keys' asc' dL e acc).1.length ≤ d' ∧
        (stage d' t' q' ζ' keys' asc' dL e acc).2.length ≤ d' ∧
        (∀ r ∈ (stage d' t' q' ζ' keys' asc' dL e acc).1, r < q') ∧
        (∀ r ∈ (stage d' t' q' ζ' keys' asc' dL e acc).2, r < q'))
    (hstage_id : ∀ d' t' q' ζ' keys' asc' dL e acc, ¬(e < d'.size - 2 ∧ q' ≠ 0) →
      stage d' t' q' ζ' keys' asc' dL e acc = acc) :
    ComputableInPolyTime
      (fun x => (sch x).foldl
        (fun acc p => stage (d x) (t x) (q x) (ζ x) (keys x) (asc x) p.1 p.2 acc) (ct x))
      enc encCtResidues := by
  let encP := encProd (encProd (encProd encUnary encUnary) (encProd encNat encNat))
    (encProd encBitonicSortKeys encBool)
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => (encCtResidues (ct x)).length +
        (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)) := by
    have hdB : PolyBounded (fun x => (enc x).length) d := by
      simpa [encUnary_apply] using hd.polyBounded_length
    growth_poly [hdB, hq.polyBounded_length, hct.polyBounded_length]
  exact ComputableInPolyTime.foldlWith_inv (encP := encP)
    (encA := encProd encNat encNat) (encB := encCtResidues)
    (par := fun x => (((d x, t x), (q x, ζ x)), (keys x, asc x))) (list := sch) (init := ct)
    (step := fun par acc p =>
      stage par.1.1.1 par.1.1.2 par.1.2.1 par.1.2.2 par.2.1 par.2.2 p.1 p.2 acc)
    (((hd.prod ht).prod (hq.prod hζ)).prod (hkeys.prod hasc)) hsch hct
    (hstage_ppt (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x acc => acc = ct x ∨ (acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)))
    (fun _ => Or.inl rfl)
    (fun x acc p _ hinv => by
      by_cases h : p.2 < (d x).size - 2 ∧ q x ≠ 0
      · exact Or.inr (hstage_bd _ _ _ _ _ _ _ _ _ h.1 h.2)
      · rw [hstage_id _ _ _ _ _ _ _ _ _ h]
        exact hinv)
    hsize
    (fun x acc hinv => hinv.elim (fun h => h ▸ Nat.le_add_right _ _) fun hbd =>
      (encCtResidues_length_le_of_bounds (d x) (q x) acc hbd).trans (Nat.le_add_left _ _))

/-- `slotBitonicRunBGVResidues` is computable in polynomial time with unary `d` and `t`, and binary
`q`, `ζ`, `keys`, `asc`, `sch`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicRunBGVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {sch : α → List (ℕ × ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hsch : ComputableInPolyTime sch enc (encList (encProd encNat encNat)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicRunBGVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (sch x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBitonicRunWith slotBitonicStageBGVResidues
    hd ht hq hζ hkeys hasc hsch hct computableInPolyTime_slotBitonicStageBGVResidues
    (fun d' _ q' _ keys' _ _ _ _ he hq0 => by
      dsimp only [slotBitonicStageBGVResidues]
      rw [ite_eq_left ⟨he, hq0⟩]
      exact ctSelect_polyTime_bounds d' q' hq0 _ _ _ fun a c =>
        relinResidues_bounds d' q' keys'.b keys'.ell (fun _ => hq0) keys'.rlk
          (ctTensorResidues d' q' a c))
    (fun _ _ _ _ _ _ _ _ _ h => by
      dsimp only [slotBitonicStageBGVResidues]
      rw [ite_eq_right h])

/-- `slotBitonicRunBFVResidues` is computable in polynomial time with unary `d` and `t`, and binary
`q`, `ζ`, `keys`, `asc`, `sch`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicRunBFVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {sch : α → List (ℕ × ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hsch : ComputableInPolyTime sch enc (encList (encProd encNat encNat)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicRunBFVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (sch x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBitonicRunWith slotBitonicStageBFVResidues
    hd ht hq hζ hkeys hasc hsch hct computableInPolyTime_slotBitonicStageBFVResidues
    (fun d' t' q' _ keys' _ _ _ _ he hq0 => by
      dsimp only [slotBitonicStageBFVResidues]
      rw [ite_eq_left ⟨he, hq0⟩]
      exact ctSelect_polyTime_bounds d' q' hq0 _ _ _ fun a c =>
        relinResidues_bounds d' q' keys'.b keys'.ell (fun _ => hq0) keys'.rlk
          (BFV.bfvTensorMulResidues d' t' q' a c))
    (fun _ _ _ _ _ _ _ _ _ h => by
      dsimp only [slotBitonicStageBFVResidues]
      rw [ite_eq_right h])

private theorem bitonicSchedule_polyTime {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime
      (fun x => (List.range ((d x).size - 2)).flatMap fun i =>
        (List.range (i + 1)).reverse.map fun e => (i + 1, e))
      enc (encList (encProd encNat encNat)) := by
  have hsize : ComputableInPolyTime (fun x => (d x).size - 2) enc encUnary := by
    have hbin : ComputableInPolyTime (fun x => (d x).size - 2) enc encNat := by realize_ppt
    refine (ComputableInPolyTime.binary_min_unary' hd hbin).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_eq_right ?_).symm
    have := Nat.size_le_self (d x)
    omega
  realize_ppt

/-- `slotBitonicSortBGVResidues` is computable in polynomial time with unary `d` and `t`, and
binary `q`, `ζ`, `keys`, `asc`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicSortBGVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicSortBGVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBitonicRunBGVResidues hd ht hq hζ hkeys hasc
    (bitonicSchedule_polyTime hd) hct

/-- `slotBitonicSortBFVResidues` is computable in polynomial time with unary `d` and `t`, and
binary `q`, `ζ`, `keys`, `asc`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicSortBFVResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicSortBFVResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_slotBitonicRunBFVResidues hd ht hq hζ hkeys hasc
    (bitonicSchedule_polyTime hd) hct

/-- `slotBitonicSortBGVDecryptResidues` is computable in polynomial time with unary `d` and `t`,
and binary `q`, `ζ`, `keys`, `asc`, `s`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicSortBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicSortBGVDecryptResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (s x)
        (ct x))
      enc encSlotMatrixResidues := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have _ := @computableInPolyTime_slotBitonicSortBGVResidues
  realize_ppt [slotBitonicSortBGVDecryptResidues]

/-- `slotBitonicSortBFVDecryptResidues` is computable in polynomial time with unary `d` and `t`,
and binary `q`, `ζ`, `keys`, `asc`, `s`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_slotBitonicSortBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q ζ : α → ℕ} {keys : α → BitonicSortKeys} {asc : α → Bool}
    {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hζ : ComputableInPolyTime ζ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encBitonicSortKeys)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotBitonicSortBFVDecryptResidues (d x) (t x) (q x) (ζ x) (keys x) (asc x) (s x)
        (ct x))
      enc encSlotMatrixResidues := by
  have htBin : ComputableInPolyTime t enc encNat := ComputableInPolyTime.unary_to_binary.comp ht
  have _ := @computableInPolyTime_slotBitonicSortBFVResidues
  realize_ppt [slotBitonicSortBFVDecryptResidues]

/-! ### 4. Active, Boundary, and Guard-Separation Witnesses -/

private theorem hprim_two_17 (hf : Fact (Nat.Prime 17)) :
    IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) := by
  have : hf = ⟨by decide⟩ := Subsingleton.elim _ _
  subst this
  exact @negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one 2 17 ⟨by decide⟩ (by decide) 2 (by decide)

private theorem hprim_two_5 (hf : Fact (Nat.Prime 5)) :
    IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) := by
  have : hf = ⟨by decide⟩ := Subsingleton.elim _ _
  subst this
  exact @negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one 1 5 ⟨by decide⟩ (by decide) 2 (by decide)

private theorem slotDecode_17_eq (a0 a1 c0 c1 c2 c3 : ℕ) (b0 b1 : ℕ)
    (h1 : (c0 : ZMod 17) + c1 * 2 + c2 * 4 + c3 * 8 = a0 ∧
          (c0 : ZMod 17) + c1 * 15 + c2 * 4 + c3 * 9 = a1 ∧
          (c0 : ZMod 17) + c1 * 9 + c2 * 13 + c3 * 15 = b0 ∧
          (c0 : ZMod 17) + c1 * 8 + c2 * 13 + c3 * 2 = b1)
    (hb : c0 < 17 ∧ c1 < 17 ∧ c2 < 17 ∧ c3 < 17) :
    slotDecodeResidues 17 2 [c0, c1, c2, c3] = ([a0 % 17, a1 % 17], [b0 % 17, b1 % 17]) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let p : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![c0, c1, c2, c3]
  have hp : polyResidues p.coeffs = [c0, c1, c2, c3] := by
    simp [p, polyResidues, List.ofFn_succ, List.ofFn_zero, ZMod.val_natCast_of_lt hb.1,
      ZMod.val_natCast_of_lt hb.2.1, ZMod.val_natCast_of_lt hb.2.2.1,
      ZMod.val_natCast_of_lt hb.2.2.2]
  rw [← hp]
  change slotDecodeResidues 17 (2 : ZMod 17).val (polyResidues p.coeffs) = _
  let h17 := hprim_two_17 inferInstance
  rw [slotDecodeResidues_eq (m := 2) (by decide) (2 : ZMod 17) h17 p]
  have hs (row : Fin 2) (col : Fin (2 ^ 2 / 2)) :
      (batchEquiv (m := 2) (by decide) (2 : ZMod 17) h17 p row col).val =
        if row.val = 0 then (if col.val = 0 then a0 % 17 else a1 % 17)
        else (if col.val = 0 then b0 % 17 else b1 % 17) := by
    rw [batchEquiv_apply, negacyclicCRTEquiv_apply, slotIndex_val]
    have h17 (n : ℕ) : n % 17 = (n : ZMod 17).val := (ZMod.val_natCast (n := 17) n).symm
    have hsum (r : ZMod 17) :
        (∑ x : Fin (2 ^ 2), (![(c0 : ZMod 17), c1, c2, c3] : Fin (2 ^ 2) → ZMod 17) x *
          r ^ x.val) = (c0 : ZMod 17) + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 := by
      have h4 : (∑ x : Fin (2 ^ 2),
          (![(c0 : ZMod 17), c1, c2, c3] : Fin (2 ^ 2) → ZMod 17) x * r ^ x.val) =
          ∑ x : Fin 4, (![(c0 : ZMod 17), c1, c2, c3] : Fin 4 → ZMod 17) x * r ^ x.val := rfl
      rw [h4, Fin.sum_univ_four]
      simp [pow_zero, pow_one]
    fin_cases row <;> fin_cases col <;> simp only [p, ↓reduceIte, one_ne_zero, h17]
    · exact congrArg ZMod.val ((hsum 2).trans (by
        simpa [show (2 : ZMod 17) ^ 2 = 4 by decide,
          show (2 : ZMod 17) ^ 3 = 8 by decide] using h1.1))
    · exact congrArg ZMod.val ((hsum (2 ^ (2 * (5 ^ 1 * (2 * 2 ^ 2 - 1) ^ 0 % (2 * 2 ^ 2) / 2)
        + 1))).trans (by
          have h32 : (2 : ZMod 17) ^ 5 = 15 := by decide
          simpa [show (2 * (5 ^ 1 * (2 * 2 ^ 2 - 1) ^ 0 % (2 * 2 ^ 2) / 2) + 1) = 5 by decide,
            h32, show (15 : ZMod 17) ^ 2 = 4 by decide,
            show (15 : ZMod 17) ^ 3 = 9 by decide] using h1.2.1))
    · exact congrArg ZMod.val ((hsum (2 ^ (2 * (5 ^ 0 * (2 * 2 ^ 2 - 1) ^ 1 % (2 * 2 ^ 2) / 2)
        + 1))).trans (by
          have h128 : (2 : ZMod 17) ^ 7 = 9 := by decide
          simpa [show (2 * (5 ^ 0 * (2 * 2 ^ 2 - 1) ^ 1 % (2 * 2 ^ 2) / 2) + 1) = 7 by decide,
            h128, show (9 : ZMod 17) ^ 2 = 13 by decide,
            show (9 : ZMod 17) ^ 3 = 15 by decide] using h1.2.2.1))
    · exact congrArg ZMod.val ((hsum (2 ^ (2 * (5 ^ 1 * (2 * 2 ^ 2 - 1) ^ 1 % (2 * 2 ^ 2) / 2)
        + 1))).trans (by
          simpa [show (2 * (5 ^ 1 * (2 * 2 ^ 2 - 1) ^ 1 % (2 * 2 ^ 2) / 2) + 1) = 3 by decide,
            show (2 : ZMod 17) ^ 3 = 8 by decide, show (8 : ZMod 17) ^ 2 = 13 by decide,
          show (8 : ZMod 17) ^ 3 = 2 by decide] using h1.2.2.2))
  simp [slotMatrixResidues, List.ofFn_succ, List.ofFn_zero, hs]

private theorem slotEncode_17_pair (a b c0 c1 c2 c3 : ℕ)
    (h1 : (c0 : ZMod 17) + c1 * 2 + c2 * 4 + c3 * 8 = a ∧
          (c0 : ZMod 17) + c1 * 15 + c2 * 4 + c3 * 9 = b ∧
          (c0 : ZMod 17) + c1 * 9 + c2 * 13 + c3 * 15 = a ∧
          (c0 : ZMod 17) + c1 * 8 + c2 * 13 + c3 * 2 = b)
    (hb : c0 < 17 ∧ c1 < 17 ∧ c2 < 17 ∧ c3 < 17) :
    slotEncodeResidues 17 2 ([a % 17, b % 17], [a % 17, b % 17]) = [c0, c1, c2, c3] := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let p : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![c0, c1, c2, c3]
  have hp : polyResidues p.coeffs = [c0, c1, c2, c3] := by
    simp [p, polyResidues, List.ofFn_succ, List.ofFn_zero, ZMod.val_natCast_of_lt hb.1,
      ZMod.val_natCast_of_lt hb.2.1, ZMod.val_natCast_of_lt hb.2.2.1,
      ZMod.val_natCast_of_lt hb.2.2.2]
  rw [← slotDecode_17_eq a b c0 c1 c2 c3 a b h1 hb, ← hp]
  exact slotEncodeResidues_slotDecodeResidues (m := 2) (by decide) (2 : ZMod 17)
    (hprim_two_17 inferInstance) p

private theorem slotEncode_17_10 : slotEncodeResidues 17 2 ([1, 0], [1, 0]) = [9, 7, 0, 10] :=
  slotEncode_17_pair 1 0 9 7 0 10 (by decide) (by decide)

private theorem slotEncode_17_01 : slotEncodeResidues 17 2 ([0, 1], [0, 1]) = [9, 10, 0, 7] :=
  slotEncode_17_pair 0 1 9 10 0 7 (by decide) (by decide)

private theorem slotEncode_17_m11 : slotEncodeResidues 17 2 ([16, 1], [16, 1]) = [0, 3, 0, 14] :=
  slotEncode_17_pair 16 1 0 3 0 14 (by decide) (by decide)

private theorem slotEncode_17_1m1 : slotEncodeResidues 17 2 ([1, 16], [1, 16]) = [0, 14, 0, 3] :=
  slotEncode_17_pair 1 16 0 14 0 3 (by decide) (by decide)

private theorem slotMask_17_eq (hf : Fact (Nat.Prime 17)) (a b c0 c1 c2 c3 : ℕ)
    (he : slotEncodeResidues 17 2 ([a, b], [a, b]) = [c0, c1, c2, c3])
    (ha : a < 17) (hb : b < 17) (hc : c0 < 17 ∧ c1 < 17 ∧ c2 < 17 ∧ c3 < 17) :
    @slotMaskPoly 2 17 hf (by decide) (2 : ZMod 17) (hprim_two_17 hf)
        (![(a : ZMod 17), (b : ZMod 17)] : Fin (2 ^ 2 / 2) → ZMod 17) =
      centerLiftPoly (Negacyclic.ofCoeffs
        ![(c0 : ZMod 17), (c1 : ZMod 17), (c2 : ZMod 17), (c3 : ZMod 17)]) := by
  let _ : Fact (Nat.Prime 17) := hf
  have h1 := slotEncodeResidues_eq (m := 2) (by decide) (2 : ZMod 17) (hprim_two_17 hf)
    (fun _ col => (![(a : ZMod 17), (b : ZMod 17)] : Fin 2 → ZMod 17) (finCongr (by decide) col))
  have hmat : slotMatrixResidues
      (fun _ (col : Fin (2 ^ 2 / 2)) =>
        (![(a : ZMod 17), (b : ZMod 17)] : Fin 2 → ZMod 17)
          (finCongr (show 2 ^ 2 / 2 = 2 by decide) col)) = ([a, b], [a, b]) := by
    simp [slotMatrixResidues, List.ofFn_succ, List.ofFn_zero, ZMod.val_natCast_of_lt ha,
      ZMod.val_natCast_of_lt hb]
  rw [hmat, show ((2 : ZMod 17)).val = 2 from rfl, he] at h1
  unfold slotMaskPoly
  congr 1
  ext i
  have hi := congrArg (fun l => l.getD i.val 0) h1
  simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some] at hi
  apply ZMod.val_injective
  have hf_eq : (![(a : ZMod 17), (b : ZMod 17)] : Fin (2 ^ 2 / 2) → ZMod 17) =
      fun col => (![(a : ZMod 17), (b : ZMod 17)] : Fin 2 → ZMod 17)
        (finCongr (show 2 ^ 2 / 2 = 2 by decide) col) := by
    funext col
    fin_cases col <;> rfl
  rw [hf_eq, ← hi]
  fin_cases i <;> simp [ZMod.val_natCast_of_lt hc.1, ZMod.val_natCast_of_lt hc.2.1,
    ZMod.val_natCast_of_lt hc.2.2.1, ZMod.val_natCast_of_lt hc.2.2.2]

private def witBitPoly (a b c e : ℕ) : Negacyclic (ZMod 37) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witBitRLK : KeySwitchKey 4 37 2 :=
  ⟨![⟨witBitPoly 1 2 0 3, witBitPoly 4 1 2 0⟩, ⟨witBitPoly 2 0 1 1, witBitPoly 3 2 0 4⟩]⟩

private def witBitRotF : Fin 1 → KeySwitchKey 4 37 2 :=
  ![⟨![⟨witBitPoly 3 1 2 0, witBitPoly 1 4 0 2⟩, ⟨witBitPoly 0 2 3 1, witBitPoly 2 1 1 3⟩]⟩]

private def witBitRotB : Fin 1 → KeySwitchKey 4 37 2 :=
  ![⟨![⟨witBitPoly 2 3 0 1, witBitPoly 5 0 1 2⟩, ⟨witBitPoly 1 1 2 4, witBitPoly 3 0 2 1⟩]⟩]

private def witBitS : Negacyclic (ZMod 37) 4 := witBitPoly 1 36 0 1
private def witBitCt : Ciphertext 4 37 := ⟨witBitPoly 3 5 7 11, witBitPoly 2 13 1 6⟩

private def witBitKeys : BitonicSortKeys :=
  bitonicSortKeysResidues 3 witBitRLK witBitRotF witBitRotB

-- Active witness at `m = 2, d = 4, t = 17, ζ = 2, q = 37, b = 3, ℓ = 2` pinning exact nonzero
-- outputs for centered masks and partner pairing, linked to the algebraic specs via `*_eq`.
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h17 := hprim_two_17 inferInstance
    let f0 : Fin (2 ^ 2 / 2) → ZMod 17 := ![1, 0]
    let f1 : Fin (2 ^ 2 / 2) → ZMod 17 := ![-1, 1]
    let ctP := partnerCtResidues 4 17 37 2 3 2 (kskResidues (witBitRotF 0))
      (kskResidues (witBitRotB 0)) 0 (ctResidues witBitCt)
    slotMaskPolyResidues 17 37 2 [1, 0] = [29, 7, 0, 30] ∧
      slotMaskPolyResidues 17 37 2 [1, 0] =
        polyResidues (castPoly (q := 37) (slotMaskPoly (by decide) 2 h17 f0)).coeffs ∧
      slotMaskPolyResidues 17 37 2 [16, 1] = [0, 3, 0, 34] ∧
      slotMaskPolyResidues 17 37 2 [16, 1] =
        polyResidues (castPoly (q := 37) (slotMaskPoly (by decide) 2 h17 f1)).coeffs ∧
      ctP = ([17, 6, 12, 34], [25, 33, 34, 14]) ∧
      ctP = ctResidues (partnerCt (by decide) 2 h17 3 2 (witBitRotF 0) (witBitRotB 0)
        0 witBitCt) := by
  intro _ h17 f0 f1 ctP
  have hζ : ((2 : ZMod 17)).val = 2 := rfl
  refine ⟨by
      rw [slotMaskPolyResidues, slotEncode_17_10]
      decide, ?_,
    by
      rw [slotMaskPolyResidues, slotEncode_17_m11]
      decide, ?_, ?_, ?_⟩
  · simpa only [hζ, show (List.ofFn fun col => (f0 col).val) = [1, 0] by decide] using
      slotMaskPolyResidues_eq (m := 2) (by decide) 2 h17 (by decide) f0
  · simpa only [hζ, show (List.ofFn fun col => (f1 col).val) = [16, 1] by decide] using
      slotMaskPolyResidues_eq (m := 2) (by decide) 2 h17 (by decide) f1
  · dsimp only [ctP, partnerCtResidues, slotMaskPolyResidues]
    rw [show (List.range 2).map (fun col => if col.bits.getD 0 false then 0 else 1 % 17) = [1, 0]
        by decide,
      show (List.range 2).map (fun col => if col.bits.getD 0 false then 1 % 17 else 0) = [0, 1]
        by decide,
      slotEncode_17_10, slotEncode_17_01]
    decide +kernel
  · exact partnerCtResidues_eq (m := 2) (by decide) 2 h17 3 0 (by decide) _ _ witBitCt

private theorem witBit_sort_vals :
    slotBitonicSortBGVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt) =
        ([24, 25, 21, 1], [25, 15, 29, 15]) ∧
      slotBitonicSortBGVResidues 4 17 37 2 witBitKeys false (ctResidues witBitCt) =
        ([18, 7, 9, 1], [5, 27, 6, 6]) ∧
      slotBitonicSortBFVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt) =
        ([2, 19, 0, 27], [0, 31, 26, 13]) := by
  have hkeys : witBitKeys = ⟨3, 2, kskResidues witBitRLK,
      [kskResidues (witBitRotF 0)], [kskResidues (witBitRotB 0)]⟩ := by
    simp [witBitKeys, bitonicSortKeysResidues]
  have hsch : ((List.range ((4 : ℕ).size - 2)).flatMap fun i =>
      (List.range (i + 1)).reverse.map fun e => (i + 1, e)) = [(1, 0)] := by decide
  have hp0 : (List.range (4 / 2)).map
      (fun col => if col.bits.getD 0 false then 0 else 1 % 17) = [1, 0] := by decide
  have hp1 : (List.range (4 / 2)).map
      (fun col => if col.bits.getD 0 false then 1 % 17 else 0) = [0, 1] := by decide
  have hwmT : (List.range (4 / 2)).map (fun col =>
      if (col.bits.getD 0 false ==
        !(if (4 : ℕ).size - 2 ≤ 1 then true else !col.bits.getD 1 false)) = true
      then 1 % 17 else 0) = [1, 0] := by decide
  have hwsT : (List.range (4 / 2)).map (fun col =>
      if (col.bits.getD 0 false ==
        !(if (4 : ℕ).size - 2 ≤ 1 then true else !col.bits.getD 1 false)) = true
      then (17 - 1) % 17 else 1 % 17) = [16, 1] := by decide
  have hwmF : (List.range (4 / 2)).map (fun col =>
      if (col.bits.getD 0 false ==
        !(if (4 : ℕ).size - 2 ≤ 1 then false else !col.bits.getD 1 false)) = true
      then 1 % 17 else 0) = [0, 1] := by decide
  have hwsF : (List.range (4 / 2)).map (fun col =>
      if (col.bits.getD 0 false ==
        !(if (4 : ℕ).size - 2 ≤ 1 then false else !col.bits.getD 1 false)) = true
      then (17 - 1) % 17 else 1 % 17) = [1, 16] := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [slotBitonicSortBGVResidues, slotBitonicRunBGVResidues,
      slotBitonicStageBGVResidues, partnerCtResidues, slotMaskPolyResidues]
    simp only [hsch, hkeys, List.foldl_cons, List.foldl_nil,
      show (0 : ℕ) < (4 : ℕ).size - 2 ∧ 37 ≠ 0 by decide, List.getD_cons_zero,
      hp0, hp1, hwmT, hwsT, slotEncode_17_10, slotEncode_17_01, slotEncode_17_m11]
    decide +kernel
  · dsimp only [slotBitonicSortBGVResidues, slotBitonicRunBGVResidues,
      slotBitonicStageBGVResidues, partnerCtResidues, slotMaskPolyResidues]
    simp only [hsch, hkeys, List.foldl_cons, List.foldl_nil,
      show (0 : ℕ) < (4 : ℕ).size - 2 ∧ 37 ≠ 0 by decide, List.getD_cons_zero,
      hp0, hp1, hwmF, hwsF, slotEncode_17_10, slotEncode_17_01, slotEncode_17_1m1]
    decide +kernel
  · dsimp only [slotBitonicSortBFVResidues, slotBitonicRunBFVResidues,
      slotBitonicStageBFVResidues, partnerCtResidues, slotMaskPolyResidues]
    simp only [hsch, hkeys, List.foldl_cons, List.foldl_nil,
      show (0 : ℕ) < (4 : ℕ).size - 2 ∧ 37 ≠ 0 by decide, ↓reduceIte, List.getD_cons_zero,
      hp0, hp1, hwmT, hwsT, slotEncode_17_10, slotEncode_17_01, slotEncode_17_m11]
    decide +kernel

-- Active witness pinning exact nonzero BGV sort (`asc = true` and `false`) and decrypt-decode
-- outputs linked to the algebraic specs via `*_eq`.
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h17 := hprim_two_17 inferInstance
    let bgvAsc := slotBitonicSortBGVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt)
    let bgvDesc := slotBitonicSortBGVResidues 4 17 37 2 witBitKeys false (ctResidues witBitCt)
    let bgvDec := slotBitonicSortBGVDecryptResidues 4 17 37 2 witBitKeys true
      (polyResidues witBitS.coeffs) (ctResidues witBitCt)
    bgvAsc = ([24, 25, 21, 1], [25, 15, 29, 15]) ∧
      bgvAsc = ctResidues (slotBitonicSortBGV (by decide) 2 h17 3 2 witBitRLK
        witBitRotF witBitRotB true witBitCt) ∧
      bgvDesc = ([18, 7, 9, 1], [5, 27, 6, 6]) ∧
      bgvDesc = ctResidues (slotBitonicSortBGV (by decide) 2 h17 3 2 witBitRLK
        witBitRotF witBitRotB false witBitCt) ∧
      bgvDec = ([9, 11], [11, 6]) ∧
      bgvDec = slotMatrixResidues (batchEquiv (by decide) 2 h17
        (BGV.decrypt 17 witBitS (slotBitonicSortBGV (by decide) 2 h17 3 2 witBitRLK
          witBitRotF witBitRotB true witBitCt))) := by
  intro _ h17 bgvAsc bgvDesc bgvDec
  obtain ⟨hbgv, hbgvf, _⟩ := witBit_sort_vals
  refine ⟨hbgv,
    slotBitonicSortBGVResidues_eq (m := 2) (by decide) 2 h17 3 (fun _ => by decide)
      witBitRLK witBitRotF witBitRotB true witBitCt,
    hbgvf,
    slotBitonicSortBGVResidues_eq (m := 2) (by decide) 2 h17 3 (fun _ => by decide)
      witBitRLK witBitRotF witBitRotB false witBitCt, ?_,
    slotBitonicSortBGVDecryptResidues_eq (m := 2) (by decide) 2 h17 3 (by decide)
      witBitRLK witBitRotF witBitRotB true witBitS witBitCt⟩
  dsimp only [bgvDec, slotBitonicSortBGVDecryptResidues]
  rw [show slotBitonicSortBGVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt) =
      ([24, 25, 21, 1], [25, 15, 29, 15]) from hbgv,
    show BGV.bgvDecryptResidues 4 17 37 (polyResidues witBitS.coeffs)
      ([24, 25, 21, 1], [25, 15, 29, 15]) = [5, 15, 14, 11] by decide +kernel]
  exact slotDecode_17_eq 9 11 5 15 14 11 11 6 (by decide) (by decide)

-- Active witness pinning exact nonzero BFV sort and decrypt-decode outputs via `*_eq`.
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h17 := hprim_two_17 inferInstance
    let bfvAsc := slotBitonicSortBFVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt)
    let bfvDec := slotBitonicSortBFVDecryptResidues 4 17 37 2 witBitKeys true
      (polyResidues witBitS.coeffs) (ctResidues witBitCt)
    bfvAsc = ([2, 19, 0, 27], [0, 31, 26, 13]) ∧
      bfvAsc = ctResidues (slotBitonicSortBFV (by decide) 2 h17 3 2 witBitRLK
        witBitRotF witBitRotB true witBitCt) ∧
      bfvDec = ([15, 1], [16, 16]) ∧
      bfvDec = slotMatrixResidues (batchEquiv (by decide) 2 h17
        (BFV.decrypt 17 witBitS (slotBitonicSortBFV (by decide) 2 h17 3 2 witBitRLK
          witBitRotF witBitRotB true witBitCt))) := by
  intro _ h17 bfvAsc bfvDec
  obtain ⟨_, _, hbfv⟩ := witBit_sort_vals
  refine ⟨hbfv,
    slotBitonicSortBFVResidues_eq (m := 2) (by decide) 2 h17 3 witBitRLK witBitRotF
      witBitRotB true witBitCt, ?_,
    slotBitonicSortBFVDecryptResidues_eq (m := 2) (by decide) 2 h17 3 witBitRLK
      witBitRotF witBitRotB true witBitS witBitCt⟩
  dsimp only [bfvDec, slotBitonicSortBFVDecryptResidues]
  rw [show slotBitonicSortBFVResidues 4 17 37 2 witBitKeys true (ctResidues witBitCt) =
      ([2, 19, 0, 27], [0, 31, 26, 13]) from hbfv,
    show BFV.bfvDecryptResidues 4 17 37 (polyResidues witBitS.coeffs)
      ([2, 19, 0, 27], [0, 31, 26, 13]) = [12, 6, 16, 10] by decide +kernel]
  exact slotDecode_17_eq 15 1 12 6 16 10 16 16 (by decide) (by decide)

-- Boundary agreements at `q = 0` (`m = 1`, `e ≥ m - 1`, `sch = []`, `sch = [(2, 1)]`, BFV `m = 2`),
-- total `partnerCtResidues_eq` at `m = 1, e = 0, q = 37`, and `q = 1`.
private example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h5 := hprim_two_5 inferInstance
    let h17 := hprim_two_17 inferInstance
    let k1 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let ks1 : BitonicSortKeys := ⟨0, 0, [], [], []⟩
    let ct1 : Ciphertext 2 0 := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
    let k2 : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let r2 : Fin 1 → KeySwitchKey 4 0 0 := ![k2]
    let ks2 : BitonicSortKeys := ⟨0, 0, [], [[]], [[]]⟩
    let ct2 : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩
    let k1q : KeySwitchKey 2 37 0 := ⟨Fin.elim0⟩
    let ct1q : Ciphertext 2 37 := ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![5, 7]⟩
    let k21 : KeySwitchKey 4 1 0 := ⟨Fin.elim0⟩
    let r21 : Fin 1 → KeySwitchKey 4 1 0 := ![k21]
    let ks21 : BitonicSortKeys := ⟨0, 0, [], [[]], [[]]⟩
    let ct21 : Ciphertext 4 1 := ⟨0, 0⟩
    slotBitonicRunBGVResidues 4 17 0 2 ks2 true [] (ctResidues ct2) =
        ctResidues (slotBitonicRunBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2 true [] ct2) ∧
      slotBitonicSortBGVResidues 2 5 0 2 ks1 true (ctResidues ct1) =
        ctResidues (slotBitonicSortBGV (m := 1) (by decide) 2 h5 0 0 k1
          Fin.elim0 Fin.elim0 true ct1) ∧
      slotBitonicSortBFVDecryptResidues 2 5 0 2 ks1 true [0, 0] (ctResidues ct1) =
        slotMatrixResidues (batchEquiv (m := 1) (by decide) 2 h5
          (BFV.decrypt 5 0 (slotBitonicSortBFV (m := 1) (by decide) 2 h5 0 0 k1
            Fin.elim0 Fin.elim0 true ct1))) ∧
      slotBitonicStageBGVResidues 4 17 0 2 ks2 true 2 1 (ctResidues ct2) =
        ctResidues (slotBitonicStageBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true 2 1 ct2) ∧
      slotBitonicRunBGVResidues 4 17 0 2 ks2 true [(2, 1)] (ctResidues ct2) =
        ctResidues (slotBitonicRunBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true [(2, 1)] ct2) ∧
      slotBitonicSortBFVResidues 4 17 0 2 ks2 true (ctResidues ct2) =
        ctResidues (slotBitonicSortBFV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true ct2) ∧
      slotBitonicSortBFVDecryptResidues 4 17 0 2 ks2 true [0, 0, 0, 0] (ctResidues ct2) =
        slotMatrixResidues (batchEquiv (m := 2) (by decide) 2 h17
          (BFV.decrypt 17 0 (slotBitonicSortBFV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
            true ct2))) ∧
      partnerCtResidues 2 5 37 2 0 0 [] [] 0 (ctResidues ct1q) =
        ctResidues (partnerCt (m := 1) (by decide) 2 h5 0 0 k1q k1q 0 ct1q) ∧
      slotBitonicSortBGVResidues 4 17 1 2 ks21 true (ctResidues ct21) =
        ctResidues (slotBitonicSortBGV (m := 2) (by decide) 2 h17 0 0 k21 r21 r21 true ct21) ∧
      slotBitonicSortBFVDecryptResidues 4 17 1 2 ks21 true [0, 0, 0, 0] (ctResidues ct21) =
        slotMatrixResidues (batchEquiv (m := 2) (by decide) 2 h17
          (BFV.decrypt 17 0 (slotBitonicSortBFV (m := 2) (by decide) 2 h17 0 0 k21 r21 r21
            true ct21))) := by
  intro _ _ h5 h17 k1 ks1 ct1 k2 r2 ks2 ct2 k1q ct1q k21 r21 ks21 ct21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact slotBitonicRunBGVResidues_eq (m := 2) (by decide) 2 h17 0 []
      (fun ⟨_, hp, _⟩ => absurd hp List.not_mem_nil) k2 r2 r2 true ct2
  · exact slotBitonicSortBGVResidues_eq (m := 1) (by decide) 2 h5 0
      (fun h => absurd h (by omega)) k1 Fin.elim0 Fin.elim0 true ct1
  · exact slotBitonicSortBFVDecryptResidues_eq (m := 1) (by decide) 2 h5 0
      k1 Fin.elim0 Fin.elim0 true 0 ct1
  · exact slotBitonicStageBGVResidues_eq (m := 2) (by decide) 2 h17 0 2 1
      (fun h => absurd h (by omega)) k2 r2 r2 true ct2
  · exact slotBitonicRunBGVResidues_eq (m := 2) (by decide) 2 h17 0 [(2, 1)]
      (fun ⟨p, hp, he⟩ => by
        have : p = (2, 1) := List.mem_singleton.mp hp
        subst this
        omega) k2 r2 r2 true ct2
  · exact slotBitonicSortBFVResidues_eq (m := 2) (by decide) 2 h17 0 k2 r2 r2 true ct2
  · exact slotBitonicSortBFVDecryptResidues_eq (m := 2) (by decide) 2 h17 0 k2 r2 r2
      true 0 ct2
  · exact partnerCtResidues_eq (m := 1) (by decide) 2 h5 0 0 (by decide) k1q k1q ct1q
  · exact slotBitonicSortBGVResidues_eq (m := 2) (by decide) 2 h17 0 (fun _ => by decide)
      k21 r21 r21 true ct21
  · exact slotBitonicSortBFVDecryptResidues_eq (m := 2) (by decide) 2 h17 0 k21 r21 r21
      true 0 ct21

-- Concrete `≠` separation witnesses for `slotMaskPolyResidues` and `partnerCtResidues` at `q = 0`.
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h17 := hprim_two_17 inferInstance
    let f10 : Fin (2 ^ 2 / 2) → ZMod 17 := ![1, 0]
    let k2 : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let ct2 : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩
    slotMaskPolyResidues 17 0 2 [1, 0] ≠
        polyResidues (castPoly (q := 0) (slotMaskPoly (m := 2) (by decide) 2 h17
          f10)).coeffs ∧
      partnerCtResidues 4 17 0 2 0 0 [] [] 0 (ctResidues ct2) ≠
        ctResidues (partnerCt (m := 2) (by decide) 2 h17 0 0 k2 k2 0 ct2) := by
  intro _ h17 f10 k2 ct2
  have hm10 := slotMask_17_eq inferInstance 1 0 9 7 0 10 slotEncode_17_10 (by decide) (by decide)
    (by decide)
  have hm01 := slotMask_17_eq inferInstance 0 1 9 10 0 7 slotEncode_17_01 (by decide) (by decide)
    (by decide)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun l => l.getD 0 0) h
    have hl : (slotMaskPolyResidues 17 0 2 [1, 0]).getD 0 0 = 0 := by
      rw [slotMaskPolyResidues, slotEncode_17_10]
      decide
    have hr : ((castPoly (q := 0) (slotMaskPoly (m := 2) (by decide) 2 h17
        f10)).coeffs 0).val = 8 := by
      have hf : f10 = (![(1 : ZMod 17), (0 : ZMod 17)] : Fin (2 ^ 2 / 2) → ZMod 17) := rfl
      rw [hf, show (1 : ZMod 17) = ((1 : ℕ) : ZMod 17) from rfl,
        show (0 : ZMod 17) = ((0 : ℕ) : ZMod 17) from rfl, hm10]
      decide
    rw [hl] at h0
    simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h0
    rw [dite_eq_left (by decide), Option.getD_some,
      show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr] at h0
    omega
  · have h0 := congrArg (fun p => p.2.getD 0 0) h
    have hl : (partnerCtResidues 4 17 0 2 0 0 [] [] 0 (ctResidues ct2)).2.getD 0 0 = 0 := by
      dsimp only [partnerCtResidues, slotMaskPolyResidues]
      rw [show (List.range 2).map (fun col => if col.bits.getD 0 false then 0 else 1 % 17) = [1, 0]
          by decide,
        show (List.range 2).map (fun col => if col.bits.getD 0 false then 1 % 17 else 0) = [0, 1]
          by decide,
        slotEncode_17_10, slotEncode_17_01]
      decide
    have hr : ((partnerCt (m := 2) (by decide) 2 h17 0 0 k2 k2 0 ct2).body.coeffs 0).val =
        16 := by
      unfold partnerCt
      simp only [
        show (fun col : Fin (2 ^ 2 / 2) =>
            if col.val.testBit 0 then (0 : ZMod 17) else 1) =
          ![((1 : ℕ) : ZMod 17), ((0 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        show (fun col : Fin (2 ^ 2 / 2) =>
            if col.val.testBit 0 then (1 : ZMod 17) else 0) =
          ![((0 : ℕ) : ZMod 17), ((1 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        hm10, hm01]
      decide +kernel
    rw [hl] at h0
    simp only [ctResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h0
    rw [dite_eq_left (by decide), Option.getD_some,
      show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr] at h0
    omega

-- Concrete `≠` separation witnesses for BGV stage/run/sort and decrypt-decode at `q = 0`.
private example :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let h17 := hprim_two_17 inferInstance
    let k2 : KeySwitchKey 4 0 0 := ⟨Fin.elim0⟩
    let r2 : Fin 1 → KeySwitchKey 4 0 0 := ![k2]
    let ks2 : BitonicSortKeys := ⟨0, 0, [], [[]], [[]]⟩
    let ct2 : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩
    slotBitonicStageBGVResidues 4 17 0 2 ks2 true 1 0 (ctResidues ct2) ≠
        ctResidues (slotBitonicStageBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true 1 0 ct2) ∧
      slotBitonicRunBGVResidues 4 17 0 2 ks2 true [(1, 0)] (ctResidues ct2) ≠
        ctResidues (slotBitonicRunBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true [(1, 0)] ct2) ∧
      slotBitonicSortBGVResidues 4 17 0 2 ks2 true (ctResidues ct2) ≠
        ctResidues (slotBitonicSortBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
          true ct2) := by
  intro _ h17 k2 r2 ks2 ct2
  have hm10 := slotMask_17_eq inferInstance 1 0 9 7 0 10 slotEncode_17_10 (by decide) (by decide)
    (by decide)
  have hm01 := slotMask_17_eq inferInstance 0 1 9 10 0 7 slotEncode_17_01 (by decide) (by decide)
    (by decide)
  have hmm11 := slotMask_17_eq inferInstance 16 1 0 3 0 14 slotEncode_17_m11 (by decide)
    (by decide) (by decide)
  have hst : slotBitonicStageBGVResidues 4 17 0 2 ks2 true 1 0 (ctResidues ct2) ≠
      ctResidues (slotBitonicStageBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
        true 1 0 ct2) := fun h => by
    have h0 := congrArg (fun p => p.2.getD 0 0) h
    have hl : (slotBitonicStageBGVResidues 4 17 0 2 ks2 true 1 0 (ctResidues ct2)).2.getD 0 0 =
        1 := by decide
    have hr : ((slotBitonicStageBGV (m := 2) (by decide) 2 h17 0 0 k2 r2 r2
        true 1 0 ct2).body.coeffs 0).val = 137 := by
      unfold slotBitonicStageBGV partnerCt
      simp only [show (0 : ℕ) < 2 - 1 by decide, ↓reduceDIte,
        show (fun col : Fin (2 ^ 2 / 2) => if col.val.testBit 0 then (0 : ZMod 17) else 1) =
          ![((1 : ℕ) : ZMod 17), ((0 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        show (fun col : Fin (2 ^ 2 / 2) => if col.val.testBit 0 then (1 : ZMod 17) else 0) =
          ![((0 : ℕ) : ZMod 17), ((1 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        show (fun col : Fin (2 ^ 2 / 2) =>
          if wantMinBit 2 1 0 true col.val then (1 : ZMod 17) else 0) =
          ![((1 : ℕ) : ZMod 17), ((0 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        show (fun col : Fin (2 ^ 2 / 2) =>
          if wantMinBit 2 1 0 true col.val then (-1 : ZMod 17) else 1) =
          ![((16 : ℕ) : ZMod 17), ((1 : ℕ) : ZMod 17)] by
            funext c
            fin_cases c <;> decide,
        hm10, hm01, hmm11]
      decide +kernel
    rw [hl] at h0
    simp only [ctResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at h0
    rw [dite_eq_left (by decide), Option.getD_some,
      show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr] at h0
    omega
  exact ⟨hst, hst, hst⟩

private example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let h5 := hprim_two_5 inferInstance
    let k1 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let ks1 : BitonicSortKeys := ⟨0, 0, [], [], []⟩
    let ct1 : Ciphertext 2 0 := ⟨0, Negacyclic.ofCoeffs ![-1, 0]⟩
    slotBitonicSortBGVDecryptResidues 2 5 0 2 ks1 true [0, 0] (ctResidues ct1) ≠
      slotMatrixResidues (batchEquiv (m := 1) (by decide) 2 h5
        (BGV.decrypt 5 0 (slotBitonicSortBGV (m := 1) (by decide) 2 h5 0 0 k1
          Fin.elim0 Fin.elim0 true ct1))) := by
  intro _ h5 k1 ks1 ct1 h
  have h0 := congrArg (fun p => p.1.getD 0 0) h
  have hl : (slotBitonicSortBGVDecryptResidues 2 5 0 2 ks1 true [0, 0]
      (ctResidues ct1)).1.getD 0 0 = 1 := by
    have hp1 : polyResidues (Negacyclic.ofCoeffs ![(1 : ZMod 5), 0]).coeffs = [1, 0] := by decide
    rw [show ctResidues ct1 = ([0, 0], [1, 0]) by decide,
      slotBitonicSortBGVDecryptResidues,
      show BGV.bgvDecryptResidues 2 5 0 [0, 0]
        (slotBitonicSortBGVResidues 2 5 0 2 ks1 true ([0, 0], [1, 0])) = [1, 0] by decide,
      ← hp1]
    change (slotDecodeResidues 5 (2 : ZMod 5).val (polyResidues _)).1.getD 0 0 = 1
    rw [slotDecodeResidues_eq (m := 1) (by decide) (2 : ZMod 5) h5, slotMatrixResidues]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 0 < 2 ^ 1 / 2 by decide,
      ↓reduceDIte, Option.getD_some, batchEquiv_apply, negacyclicCRTEquiv_apply, slotIndex_val]
    decide
  have hr : (batchEquiv (m := 1) (by decide) 2 h5
      (BGV.decrypt 5 0 (slotBitonicSortBGV (m := 1) (by decide) 2 h5 0 0 k1
        Fin.elim0 Fin.elim0 true ct1)) 0 ⟨0, by decide⟩).val = 4 := by
    rw [batchEquiv_apply, negacyclicCRTEquiv_apply, slotIndex_val]
    simp only [slotBitonicSortBGV, BGV.decrypt, ct1, Ciphertext.phase, mul_zero, sub_zero]
    decide
  rw [hl] at h0
  simp only [slotMatrixResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    show 0 < 2 ^ 1 / 2 by decide, ↓reduceDIte, Option.getD_some, Fin.isValue] at h0
  omega

end Cslib.Crypto.RLWE.SlotBatching
