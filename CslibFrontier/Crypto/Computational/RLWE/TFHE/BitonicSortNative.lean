/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.BitonicSort
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Homomorphic TFHE Bitonic Sorting

Provides full-input native `List ℕ` realizations, exact semantic equivalences, unconditional
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses, and concrete active/boundary
witnesses for the depth-independent TFHE Batcher bitonic sorting network in
`CslibFrontier.Crypto.Computational.RLWE.TFHE.BitonicSort`:

1. **Negacyclic ReLU lookup table** (`tfheReluLUTResidues`): builds the `d`-entry test polynomial
   of `tfheReluLUT` directly without evaluating the negated half `[d, 2 * d)`.
2. **Compare-and-swap gate and layer** (`tfheCompareSwapResidues`, `tfheCompareLayerResidues`):
   reuses `pbsResidues`, `lweSubResidues`, and `lweAddResidues` from `TFHE.Native`, preserving odd
   trailing elements in `tfheCompareLayerResidues`.
3. **Iterative Batcher bitonic layer step, merge, and sort** (`tfheBitonicLayerStepResidues`,
   `tfheBitonicMergeResidues`, `tfheBitonicSortResidues`): splits each compare-exchange pass into
   power-of-two blocks via linear `take`/`drop`/`zip` chunk passes (`flatMap`), composes one merge
   stage matching `tfheBitonicMergeVec`, and drives all `depth * (depth + 1) / 2` layers (with
   `depth := cts.length.size - 1`) without requiring `depth` or `n` in unary.
4. **Modulus-switch decoding and end-to-end pipelines** (`tfheBitonicDecodeResidues`,
   `tfheCompareSwapDecodeResidues`, `tfheBitonicSortDecodeResidues`): reuses
   `lwePhaseResidues`, `ZMod.modulusSwitchResidue`, and `TFHEPBSParams` from `TFHE.NativeParams`.

## Scope

All nine semantic equivalences require no `[NeZero q]` or `0 < q` guard because
`tfheReluLUT d 0 S B r` is identically `0` (so `pbs_zero_lut_eq` and `pbsResidues_q_zero` both
collapse to zero ciphertexts at `q = 0`) and `ZMod.modulusSwitch` / `ZMod.modulusSwitchResidue`
both collapse to `0` at `q ≤ 1`. `tfheReluLUTResidues_eq` and `tfheBitonicDecodeResidues_eq` also
require no `[NeZero d]`, while the remaining seven carry `[NeZero d]` from `tfheCompareSwap`,
`tfheCompareLayerVec`, `tfheBitonicMergeVec`, `tfheBitonicSort`, and `tfheBitonicSortGates`.
`tfheBitonicLayerStepResidues_length`, `tfheBitonicLayerStepResidues_bound`, and
`tfheBitonicLayerStepResidues_append` hold for raw residue lists with no `[NeZero d]` or
`[NeZero q]` guard.

Every `ComputableInPolyTime` witness keeps `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, `S`, `B`, `r`, `depth`,
`kj`, keys, secret key, and ciphertexts in binary (`encNat` / `encTFHEPBSParams` /
`encLWECtResidues` / `encBKResidues` / `encLWEKSKResidues`), `ascending` in `encBool`, and `d` in
`encUnary` (except `tfheBitonicDecodeResidues`, where `d` is also binary). Mask dimension `n` is
derived from the input ciphertext list, and `cts.length.size - 1` is derived from the input
ciphertext list in `tfheBitonicMergeResidues` (as `m`), `tfheBitonicSortResidues`, and
`tfheBitonicSortDecodeResidues` (whereas `tfheBitonicLayerStepResidues` takes binary `depth` and
`kj` explicitly). Noise bounds, decoding-error probabilities, and security reductions belong to
separate modules. All 18 semantic-equivalence and polynomial-time theorems are registered in
`CslibFrontierResults.Entries.TFHEBitonicSortNative` (the three `tfheBitonicLayerStepResidues`
structural laws remain public in this module).

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheReluLUTResidues`: native test-polynomial residue list for
  `tfheReluLUT`.
* `Cslib.Crypto.RLWE.TFHE.tfheCompareSwapResidues`: native 3-PBS compare-and-swap gate.
* `Cslib.Crypto.RLWE.TFHE.tfheCompareLayerResidues`: native half-split compare-and-swap layer.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicLayerStepResidues`: single compare-exchange layer pass of the
  iterative Batcher bitonic sorter.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicMergeResidues`: iterative native bitonic merge stage matching
  `tfheBitonicMergeVec`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortResidues`: iterative native Batcher bitonic sorter with
  `depth := cts.length.size - 1`.
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicDecodeResidues`: native modulus-switch decoder reusing
  `lwePhaseResidues` and `ZMod.modulusSwitchResidue`.
* `Cslib.Crypto.RLWE.TFHE.tfheCompareSwapDecodeResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortDecodeResidues`: end-to-end compare-and-swap and bitonic
  sort decode pipelines parameterized by `TFHEPBSParams`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheReluLUTResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheCompareSwapResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheCompareLayerResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicMergeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortResidues_eq_gates`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicDecodeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheCompareSwapDecodeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicSortDecodeResidues_eq`: exact semantic agreements with
  `TFHE.BitonicSort` across all moduli `q : ℕ` (including `q = 0` and `q = 1`).
* `Cslib.Crypto.RLWE.TFHE.tfheBitonicLayerStepResidues_length`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicLayerStepResidues_bound`,
  `Cslib.Crypto.RLWE.TFHE.tfheBitonicLayerStepResidues_append`: structural length, residue-size,
  and power-of-two halving laws for `tfheBitonicLayerStepResidues`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheReluLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheCompareSwapResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheCompareLayerResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheBitonicLayerStepResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheBitonicMergeResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheBitonicSortResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheBitonicDecodeResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheCompareSwapDecodeResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheBitonicSortDecodeResidues`: unconditional
  `@[fun_prop]` uniform polynomial-time witnesses.

## References

Background references only.

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968], Proceedings of the
  Spring Joint Computer Conference, AFIPS Conference Proceedings 32, pp. 307–314, 1968.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.BitonicSort Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native TFHE Bitonic-Sort Definitions -/

/-- Native `d`-entry test-polynomial residue list for `tfheReluLUT d q S B r`. -/
@[expose] def tfheReluLUTResidues (d q S B r : ℕ) : List ℕ :=
  let scale := q / (2 * d)
  let lim := S * (B - 1) + r
  (List.range d).map fun j =>
    if j ≤ lim then (S * ((j + r) / S) * scale) % q else 0

/-- Native 3-PBS homomorphic compare-and-swap gate returning `(ct_min, ct_max)`. -/
@[expose] def tfheCompareSwapResidues (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ct_a ct_b : List ℕ × ℕ) : (List ℕ × ℕ) × (List ℕ × ℕ) :=
  let lut := tfheReluLUTResidues d q S B r
  let ct_pos := pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk lut (lweSubResidues q ct_a ct_b)
  (pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk lut (lweSubResidues q ct_a ct_pos),
   pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk lut (lweAddResidues q ct_b ct_pos))

/-- Native half-split compare-and-swap layer on `cts`, leaving an odd trailing element unchanged. -/
@[expose] def tfheCompareLayerResidues (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ascending : Bool) (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let half := cts.length / 2
  let pairs := ((cts.take half).zip (cts.drop half)).map fun p =>
    tfheCompareSwapResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk p.1 p.2
  let tail := cts.drop (2 * half)
  if ascending then pairs.map Prod.fst ++ pairs.map Prod.snd ++ tail
  else pairs.map Prod.snd ++ pairs.map Prod.fst ++ tail

/-- One compare-exchange layer pass of the iterative TFHE Batcher bitonic sorter at stage `kj.1`
and step `kj.2`, splitting `cts` into blocks of size `2 * min (2 ^ min kj.2 cts.length.size)
cts.length`. -/
@[expose] def tfheBitonicLayerStepResidues (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (depth : ℕ) (ascending : Bool)
    (cts : List (List ℕ × ℕ)) (kj : ℕ × ℕ) : List (List ℕ × ℕ) :=
  let half := min (2 ^ min kj.2 cts.length.size) cts.length
  let chunk := 2 * half
  let nChunks := if chunk = 0 then 0 else cts.length / chunk
  ((List.range nChunks).flatMap fun b =>
    let dir := if kj.1 + 1 = depth then ascending else !(b.testBit (kj.1 - kj.2))
    tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk dir
      ((cts.drop (min (b * chunk) cts.length)).take chunk)) ++
    cts.drop (min (nChunks * chunk) cts.length)

/-- Iterative native TFHE bitonic merge stage matching `tfheBitonicMergeVec` over
`m := cts.length.size - 1` halving compare-exchange steps in direction `ascending`. -/
@[expose] def tfheBitonicMergeResidues (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ascending : Bool) (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let m := cts.length.size - 1
  (List.range m).reverse.foldl (fun acc j =>
    tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (m + 1) ascending acc (m, j)) cts

/-- Iterative native Batcher bitonic sorter over `depth := cts.length.size - 1` stages, folding
all `depth * (depth + 1) / 2` comparator layers without requiring `depth` or `n` in unary. -/
@[expose] def tfheBitonicSortResidues (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ascending : Bool) (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let depth := cts.length.size - 1
  let schedule := (List.range depth).flatMap fun k => (List.range (k + 1)).reverse.map (k, ·)
  schedule.foldl (fun acc kj =>
    tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk depth ascending acc kj) cts

/-- Native stride-`S`, `⌊q / (2 * d)⌋`-scaled LWE decoder via `lwePhaseResidues` and
`ZMod.modulusSwitchResidue`. -/
@[expose] def tfheBitonicDecodeResidues (d q S : ℕ) (s : List ℕ) (ct : List ℕ × ℕ) : ℕ :=
  ZMod.modulusSwitchResidue q (2 * d) (lwePhaseResidues q s ct : ℤ) / S

/-- End-to-end native TFHE compare-and-swap followed by slotwise `tfheBitonicDecodeResidues`. -/
@[expose] def tfheCompareSwapDecodeResidues (d q S B r : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (s : List ℕ)
    (ct_a ct_b : List ℕ × ℕ) : ℕ × ℕ :=
  let out := tfheCompareSwapResidues d q p.bG p.bKs p.ellBr p.ellKs S B r bk ksk ct_a ct_b
  (tfheBitonicDecodeResidues d q S s out.1, tfheBitonicDecodeResidues d q S s out.2)

/-- End-to-end native TFHE bitonic sort followed by slotwise `tfheBitonicDecodeResidues`. -/
@[expose] def tfheBitonicSortDecodeResidues (d q S B r : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ascending : Bool) (s : List ℕ)
    (cts : List (List ℕ × ℕ)) : List ℕ :=
  (tfheBitonicSortResidues d q p.bG p.bKs p.ellBr p.ellKs S B r bk ksk ascending cts).map
    (tfheBitonicDecodeResidues d q S s)

/-! ### 2. Exact Semantic Equivalences -/

/-- `tfheReluLUTResidues` agrees with `polyResidues (testPoly (tfheReluLUT d q S B r)).coeffs`
for all `d, q, S, B, r : ℕ` (including `d = 0`, `q = 0`, `q = 1`, `S = 0`, and `B ≤ 1`). -/
theorem tfheReluLUTResidues_eq (d q S B r : ℕ) :
    tfheReluLUTResidues d q S B r = polyResidues (testPoly (tfheReluLUT d q S B r)).coeffs := by
  refine List.ext_getElem (by simp [tfheReluLUTResidues, polyResidues]) fun j hj _ => ?_
  have hjd : j < d := by simpa [tfheReluLUTResidues] using hj
  have hval : ((j : ℕ) : ZMod (2 * d)).val = j := ZMod.val_natCast_of_lt (by omega)
  simp only [tfheReluLUTResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, coeffs_testPoly, tfheReluLUT, hval, hjd, ↓reduceIte]
  split_ifs
  · cases q with
    | zero => simp [ZMod.val_zero]
    | succ q' => exact (ZMod.val_natCast (n := q' + 1) _).symm
  · exact (ZMod.val_zero (n := q)).symm

private theorem tfheReluLUT_q_zero (d S B r : ℕ) :
    tfheReluLUT d 0 S B r = fun _ => 0 := by
  funext x
  simp [tfheReluLUT]

private theorem pbs_relu_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct : LWECiphertext n q) :
    pbsResidues d q b_g b_ks ℓ ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (tfheReluLUTResidues d q S B r) (lweCtResidues ct) =
      lweCtResidues (materializeLWECt (pbs b_g b_ks bk ksk (tfheReluLUT d q S B r) ct)) := by
  cases q with
  | zero =>
    rw [pbsResidues_q_zero, tfheReluLUT_q_zero, pbs_zero_lut_eq, materializeLWECt_eq]
    have hm : (⟨0, 0⟩ : LWECiphertext n 0).mask = 0 := rfl
    have hb : (⟨0, 0⟩ : LWECiphertext n 0).body = 0 := rfl
    simp [lweCtResidues, polyResidues, ZMod.val_zero]
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    rw [tfheReluLUTResidues_eq, pbsResidues_eq, materializeLWECt_eq]

/-- `tfheCompareSwapResidues` agrees with `tfheCompareSwap` on canonical residue pairs for all
`q : ℕ` (including `q = 0` and `q = 1`). -/
theorem tfheCompareSwapResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct_a ct_b : LWECiphertext n q) :
    tfheCompareSwapResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk) (lweKSKResidues ksk)
        (lweCtResidues ct_a) (lweCtResidues ct_b) =
      let out := tfheCompareSwap b_g b_ks S B r bk ksk ct_a ct_b
      (lweCtResidues out.1, lweCtResidues out.2) := by
  cases q with
  | zero =>
    simp only [tfheCompareSwapResidues, tfheCompareSwap, tfheReluLUT_q_zero, pbs_zero_lut_eq,
      materializeLWECt_eq, pbsResidues_q_zero, lweSubResidues, subResidues, lweAddResidues,
      addResidues, lweCtResidues, polyResidues, List.length_map, List.length_zip,
      List.length_ofFn, List.length_replicate, Nat.min_self]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;>
      exact List.ext_getElem (by simp) fun _ _ _ => by simp
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    simp only [tfheCompareSwapResidues, tfheCompareSwap, lweSubResidues_eq,
      lweAddResidues_eq, pbs_relu_eq]

private theorem toList_map_fin_append {n q m : ℕ} (lo hi : Vector (LWECiphertext n q) m) :
    (Vector.ofFn (Fin.append lo.get hi.get)).toList.map lweCtResidues =
      lo.toList.map lweCtResidues ++ hi.toList.map lweCtResidues := by
  have h1 : List.ofFn lo.get = lo.toList :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [Vector.get]
  have h2 : List.ofFn hi.get = hi.toList :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [Vector.get]
  rw [Vector.toList_ofFn, List.ofFn_fin_append, List.map_append, h1, h2]

private theorem toList_map_halves {n q m : ℕ} (v : Vector (LWECiphertext n q) (m + m)) :
    v.toList.map lweCtResidues =
      (Vector.ofFn (v.get ∘ Fin.castAdd m)).toList.map lweCtResidues ++
      (Vector.ofFn (v.get ∘ Fin.natAdd m)).toList.map lweCtResidues := by
  rw [← toList_map_fin_append]
  congr 2
  refine Vector.ext fun i hi => ?_
  have h1 : (Vector.ofFn (v.get ∘ Fin.castAdd m)).get = v.get ∘ Fin.castAdd m :=
    funext (Vector.get_ofFn _)
  have h2 : (Vector.ofFn (v.get ∘ Fin.natAdd m)).get = v.get ∘ Fin.natAdd m :=
    funext (Vector.get_ofFn _)
  simp only [Vector.getElem_ofFn, h1, h2]
  exact (congrFun (Fin.append_castAdd_natAdd (f := v.get)) ⟨i, hi⟩).symm

/-- `tfheCompareLayerResidues` agrees with `tfheCompareLayerVec` on canonical residue lists for
all `k, q : ℕ` (including `k = 0` and `q = 0`). -/
theorem tfheCompareLayerResidues_eq {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ascending : Bool) (cts : Vector (LWECiphertext n q) (k + k)) :
    tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk) (lweKSKResidues ksk)
        ascending (cts.toList.map lweCtResidues) =
      (tfheCompareLayerVec b_g b_ks S B r bk ksk ascending cts).toList.map lweCtResidues := by
  have hlist : cts.toList.map lweCtResidues = List.ofFn fun i : Fin (k + k) =>
      lweCtResidues (cts.get i) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [Vector.get]
  have hhalf : (cts.toList.map lweCtResidues).length / 2 = k := by
    simp only [hlist, List.length_ofFn]
    omega
  have htake : (cts.toList.map lweCtResidues).take k =
      List.ofFn fun i : Fin k => lweCtResidues (cts.get (Fin.castAdd k i)) :=
    List.ext_getElem (by simp [hlist]) fun _ _ _ => by simp [hlist, Vector.get]
  have hdrop : (cts.toList.map lweCtResidues).drop k =
      List.ofFn fun i : Fin k => lweCtResidues (cts.get (Fin.natAdd k i)) :=
    List.ext_getElem (by simp [hlist]) fun i _ _ => by
      simp only [List.getElem_drop, hlist, List.getElem_ofFn, Vector.get, Fin.natAdd]
  have htail : (cts.toList.map lweCtResidues).drop (2 * k) = [] := by
    rw [List.drop_eq_nil_iff]
    simp only [hlist, List.length_ofFn]
    omega
  have hpairs : ((cts.toList.map lweCtResidues).take k |>.zip
      ((cts.toList.map lweCtResidues).drop k)).map
      (fun p => tfheCompareSwapResidues d q b_g b_ks ℓ ℓ_ks S B r
        (bkResidues bk) (lweKSKResidues ksk) p.1 p.2) =
      List.ofFn fun i : Fin k =>
        let out := tfheCompareSwap b_g b_ks S B r bk ksk
          (cts.get (Fin.castAdd k i)) (cts.get (Fin.natAdd k i))
        (lweCtResidues out.1, lweCtResidues out.2) := by
    rw [htake, hdrop]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    exact tfheCompareSwapResidues_eq b_g b_ks S B r bk ksk _ _
  rw [tfheCompareLayerResidues]
  dsimp only
  rw [hhalf, hpairs, htail]
  cases ascending <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] <;>
    refine List.ext_getElem (by simp) fun j hj _ => ?_ <;>
    (have hlt2 : j < k + k := by
       simp only [List.length_append, List.length_map, List.length_ofFn] at hj
       omega
     simp only [List.getElem_append, List.getElem_map, List.getElem_ofFn, Vector.getElem_toList,
       tfheCompareLayerVec, Vector.getElem_ofFn, Vector.get_ofFn, List.length_map,
       List.length_ofFn, Fin.addCases]
     by_cases hjk : j < k <;> simp [hjk])

private theorem tfheCompareLayerResidues_length (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (asc : Bool) (cts : List (List ℕ × ℕ)) :
    (tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk asc cts).length = cts.length := by
  have h1 : (cts.take (cts.length / 2)).length = cts.length / 2 :=
    (List.length_take ..).trans (Nat.min_eq_left (Nat.div_le_self _ _))
  have h2 : (cts.drop (cts.length / 2)).length = cts.length - cts.length / 2 := by simp
  have hzip : ((cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2))).length =
      cts.length / 2 := by
    rw [List.length_zip, h1, h2]
    omega
  rw [tfheCompareLayerResidues]
  cases asc <;> simp [hzip] <;> omega

/-- `tfheBitonicLayerStepResidues` preserves the length of any ciphertext list. -/
theorem tfheBitonicLayerStepResidues_length (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (depth : ℕ) (ascending : Bool)
    (cts : List (List ℕ × ℕ)) (kj : ℕ × ℕ) :
    (tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk
      depth ascending cts kj).length = cts.length := by
  rw [tfheBitonicLayerStepResidues]
  dsimp only
  set half := min (2 ^ min kj.2 cts.length.size) cts.length
  by_cases hch : 2 * half = 0
  · simp [hch]
  · have hmul : cts.length / (2 * half) * (2 * half) ≤ cts.length := Nat.div_mul_le_self _ _
    have hmap : ((List.range (cts.length / (2 * half))).map fun b =>
        ((cts.drop (min (b * (2 * half)) cts.length)).take (2 * half)).length) =
        List.replicate (cts.length / (2 * half)) (2 * half) :=
      List.ext_getElem (by simp) fun b hb _ => by
        simp only [List.length_map, List.length_range] at hb
        have hle := (Nat.mul_le_mul_right (2 * half) hb).trans hmul
        have hble := (Nat.mul_le_mul_right (2 * half) (Nat.le_succ b)).trans hle
        have hsub : 2 * half ≤ cts.length - b * (2 * half) :=
          Nat.le_sub_of_add_le (by
            rw [Nat.add_comm, ← Nat.succ_mul]
            exact hle)
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
          List.length_take, List.length_drop, Nat.min_eq_left hble, Nat.min_eq_left hsub]
    simp only [hch, ↓reduceIte, List.length_append, List.length_flatMap,
      tfheCompareLayerResidues_length, hmap, List.sum_replicate, smul_eq_mul,
      List.length_drop, Nat.min_eq_left hmul]
    omega

private theorem flatMapChunks_append (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (half q₁ q₂ : ℕ) (dir : ℕ → Bool)
    (u₁ u₂ : List (List ℕ × ℕ)) (h₁ : u₁.length = q₁ * (2 * half))
    (h₂ : u₂.length = q₂ * (2 * half)) :
    ((List.range (if 2 * half = 0 then 0 else (u₁ ++ u₂).length / (2 * half))).flatMap fun b =>
        tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (dir b)
          (((u₁ ++ u₂).drop (min (b * (2 * half)) (u₁ ++ u₂).length)).take (2 * half))) ++
        (u₁ ++ u₂).drop (min ((if 2 * half = 0 then 0 else (u₁ ++ u₂).length / (2 * half)) *
          (2 * half)) (u₁ ++ u₂).length) =
      (((List.range (if 2 * half = 0 then 0 else u₁.length / (2 * half))).flatMap fun b =>
        tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (dir b)
          ((u₁.drop (min (b * (2 * half)) u₁.length)).take (2 * half))) ++
        u₁.drop (min ((if 2 * half = 0 then 0 else u₁.length / (2 * half)) * (2 * half))
          u₁.length)) ++
      (((List.range (if 2 * half = 0 then 0 else u₂.length / (2 * half))).flatMap fun b =>
        tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (dir (q₁ + b))
          ((u₂.drop (min (b * (2 * half)) u₂.length)).take (2 * half))) ++
        u₂.drop (min ((if 2 * half = 0 then 0 else u₂.length / (2 * half)) * (2 * half))
          u₂.length)) := by
  by_cases hch : 2 * half = 0
  · simp [hch]
  · have hpos : 0 < 2 * half := Nat.pos_of_ne_zero hch
    have hd1 : u₁.length / (2 * half) = q₁ := by rw [h₁, Nat.mul_div_cancel _ hpos]
    have hd2 : u₂.length / (2 * half) = q₂ := by rw [h₂, Nat.mul_div_cancel _ hpos]
    have hd12 : (u₁ ++ u₂).length / (2 * half) = q₁ + q₂ := by
      rw [List.length_append, h₁, h₂, ← Nat.add_mul, Nat.mul_div_cancel _ hpos]
    simp only [hch, ↓reduceIte, hd1, hd2, hd12, show u₁.drop (min (q₁ * (2 * half)) u₁.length) = []
      by simp [h₁], show u₂.drop (min (q₂ * (2 * half)) u₂.length) = [] by simp [h₂],
      show (u₁ ++ u₂).drop (min ((q₁ + q₂) * (2 * half)) (u₁ ++ u₂).length) = []
        by simp [h₁, h₂, Nat.add_mul], List.append_nil, List.range_add, List.flatMap_append,
      List.flatMap_map]
    congr 1
    · refine congrArg List.flatten (List.map_congr_left fun b hb => ?_)
      have hle := Nat.mul_le_mul_right (2 * half) (List.mem_range.mp hb)
      have hlb := (Nat.mul_le_mul_right (2 * half) (Nat.le_succ b)).trans hle
      congr 1
      rw [Nat.min_eq_left (by
          rw [List.length_append, h₁, h₂]
          exact hlb.trans (Nat.le_add_right _ _)),
        Nat.min_eq_left (h₁ ▸ hlb), List.drop_append_of_le_length (h₁ ▸ hlb),
        List.take_append_of_le_length (by
          rw [List.length_drop, h₁]
          exact Nat.le_sub_of_add_le (by
            rw [Nat.add_comm, ← Nat.succ_mul]
            exact hle))]
    · refine congrArg List.flatten (List.map_congr_left fun b hb => ?_)
      have hle := Nat.mul_le_mul_right (2 * half) (List.mem_range.mp hb).le
      congr 1
      rw [Nat.min_eq_left (by
          rw [List.length_append, h₁, h₂, Nat.add_mul]
          exact Nat.add_le_add_left hle _),
        Nat.min_eq_left (h₂ ▸ hle),
        show (q₁ + b) * (2 * half) = u₁.length + b * (2 * half) by rw [Nat.add_mul, h₁],
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]

private theorem half_len_eq {u : List (List ℕ × ℕ)} {k j : ℕ}
    (hu : u.length = arity k) (hj : j ≤ k) :
    min (2 ^ min j u.length.size) u.length = 2 ^ j := by
  rw [hu, arity_eq_two_pow, Nat.size_pow, Nat.min_eq_left (by omega : j ≤ k + 1)]
  exact Nat.min_eq_left (Nat.pow_le_pow_right (by decide) hj)

private theorem flatMapChunks_congr_dir (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (half q₁ : ℕ) (u : List (List ℕ × ℕ))
    (hu : u.length = q₁ * (2 * half)) (hpos : 0 < half) (f₁ f₂ : ℕ → Bool)
    (hf : ∀ b < q₁, f₁ b = f₂ b) :
    ((List.range (if 2 * half = 0 then 0 else u.length / (2 * half))).flatMap fun b =>
        tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (f₁ b)
          ((u.drop (min (b * (2 * half)) u.length)).take (2 * half))) =
      ((List.range (if 2 * half = 0 then 0 else u.length / (2 * half))).flatMap fun b =>
        tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk (f₂ b)
          ((u.drop (min (b * (2 * half)) u.length)).take (2 * half))) := by
  simp only [show 2 * half ≠ 0 by omega, ↓reduceIte, hu,
    Nat.mul_div_cancel _ (by omega : 0 < 2 * half)]
  exact congrArg List.flatten (List.map_congr_left fun b hb => by rw [hf b (List.mem_range.mp hb)])

/-- Power-of-two halving law for `tfheBitonicLayerStepResidues`: any stage `k < depth` splits
across two equal `arity depth`-element halves, orienting the left half ascending and the right
half descending. -/
theorem tfheBitonicLayerStepResidues_append (d q b_g b_ks ℓ ℓ_ks S B r : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (depth k j : ℕ) (hk : k < depth) (hj : j ≤ k) (asc : Bool)
    (u₁ u₂ : List (List ℕ × ℕ)) (hu₁ : u₁.length = arity depth) (hu₂ : u₂.length = arity depth) :
    tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk
        (depth + 1) asc (u₁ ++ u₂) (k, j) =
      tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk depth true u₁ (k, j) ++
      tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk depth false u₂ (k, j) := by
  obtain ⟨q₁, hq₁⟩ := (arity_eq_two_pow depth ▸ Nat.pow_dvd_pow 2 (by omega) :
    2 ^ (j + 1) ∣ arity depth)
  have hm1 : 2 ^ (depth - 1 - j) = q₁ := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (j + 1)) (by
    rw [← pow_add, show j + 1 + (depth - 1 - j) = depth by omega, ← arity_eq_two_pow, hq₁])
  have hlen : arity depth = q₁ * (2 * 2 ^ j) := by rw [hq₁, pow_succ', Nat.mul_comm]
  rw [tfheBitonicLayerStepResidues, tfheBitonicLayerStepResidues, tfheBitonicLayerStepResidues]
  dsimp only
  rw [half_len_eq (by simp [hu₁, hu₂, arity] : (u₁ ++ u₂).length = arity (depth + 1)) (by omega),
    half_len_eq hu₁ (by omega), half_len_eq hu₂ (by omega),
    flatMapChunks_append d q b_g b_ks ℓ ℓ_ks S B r bk ksk (2 ^ j) q₁ q₁ _ u₁ u₂
      (hu₁.trans hlen) (hu₂.trans hlen)]
  congr 1
  · exact congrArg (· ++ _) (flatMapChunks_congr_dir _ _ _ _ _ _ _ _ _ _ _ _ q₁ u₁
      (hu₁.trans hlen) (Nat.two_pow_pos j) _ _ fun b hb => by
      by_cases hk' : k + 1 = depth
      · have hq : q₁ = 2 ^ (k - j) := hm1.symm.trans (congrArg (2 ^ ·) (by omega))
        simp [hk', Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (hq ▸ hb)]
      · simp only [show k + 1 ≠ depth + 1 by omega, hk', ↓reduceIte])
  · exact congrArg (· ++ _) (flatMapChunks_congr_dir _ _ _ _ _ _ _ _ _ _ _ _ q₁ u₂
      (hu₂.trans hlen) (Nat.two_pow_pos j) _ _ fun b hb => by
      by_cases hk' : k + 1 = depth
      · have hq : q₁ = 2 ^ (k - j) := hm1.symm.trans (congrArg (2 ^ ·) (by omega))
        simp [hk', Nat.testBit_eq_decide_div_mod_eq, show (q₁ + b) / 2 ^ (k - j) = 1 by
          rw [hq, Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (hq ▸ hb)]]
      · obtain ⟨c, hc⟩ : 2 * 2 ^ (k - j) ∣ q₁ :=
          hm1 ▸ pow_succ' 2 (k - j) ▸ Nat.pow_dvd_pow 2 (by omega)
        have hdiv : ((q₁ + b) / 2 ^ (k - j)) % 2 = (b / 2 ^ (k - j)) % 2 := by
          rw [hc, show 2 * 2 ^ (k - j) * c + b = b + 2 ^ (k - j) * (2 * c) by ring,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
          omega
        simp only [show k + 1 ≠ depth + 1 by omega, hk', ↓reduceIte,
          Nat.testBit_eq_decide_div_mod_eq, hdiv])

/-- `tfheBitonicMergeResidues` agrees with `tfheBitonicMergeVec` on canonical residue lists for
all `m, q : ℕ` (including `m = 0`, `q = 0`, and `q = 1`). -/
theorem tfheBitonicMergeResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (m : ℕ) (ascending : Bool) (cts : Vector (LWECiphertext n q) (arity m)) :
    tfheBitonicMergeResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk) (lweKSKResidues ksk)
        ascending (cts.toList.map lweCtResidues) =
      (tfheBitonicMergeVec b_g b_ks S B r bk ksk m ascending cts).toList.map lweCtResidues := by
  let step := tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk)
    (lweKSKResidues ksk)
  have hcomm (k : ℕ) (js : List ℕ) (hjs : ∀ j ∈ js, j < k) (a₁ a₂ : List (List ℕ × ℕ))
      (ha₁ : a₁.length = arity k) (ha₂ : a₂.length = arity k) :
      js.foldl (fun a j => step (k + 2) ascending a (k + 1, j)) (a₁ ++ a₂) =
      js.foldl (fun a j => step (k + 1) ascending a (k, j)) a₁ ++
      js.foldl (fun a j => step (k + 1) ascending a (k, j)) a₂ := by
    induction js generalizing a₁ a₂ with
    | nil => rfl
    | cons j js ihj =>
      have hjk : j < k := hjs j (by simp)
      obtain ⟨q₁, hq₁⟩ := (arity_eq_two_pow k ▸ Nat.pow_dvd_pow 2 hjk : 2 ^ (j + 1) ∣ arity k)
      have hlen_k : arity k = q₁ * (2 * 2 ^ j) := by rw [hq₁, pow_succ', Nat.mul_comm]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
        show step (k + 2) ascending (a₁ ++ a₂) (k + 1, j) =
          step (k + 1) ascending a₁ (k, j) ++ step (k + 1) ascending a₂ (k, j) from by
        dsimp only [step]
        rw [tfheBitonicLayerStepResidues, tfheBitonicLayerStepResidues,
          tfheBitonicLayerStepResidues]
        dsimp only
        simp only [↓reduceIte]
        rw [half_len_eq (by simp [ha₁, ha₂, arity] : (a₁ ++ a₂).length = arity (k + 1)) (by omega),
          half_len_eq ha₁ hjk.le, half_len_eq ha₂ hjk.le]
        exact flatMapChunks_append d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk)
          (lweKSKResidues ksk) (2 ^ j) q₁ q₁ _ a₁ a₂ (ha₁.trans hlen_k) (ha₂.trans hlen_k)]
      exact ihj (fun x hx => hjs x (List.mem_cons_of_mem _ hx)) _ _
        ((tfheBitonicLayerStepResidues_length ..).trans ha₁)
        ((tfheBitonicLayerStepResidues_length ..).trans ha₂)
  rw [tfheBitonicMergeResidues, show (cts.toList.map lweCtResidues).length.size - 1 = m by
    simp only [List.length_map, Vector.length_toList, arity_eq_two_pow, Nat.size_pow,
      Nat.add_sub_cancel]]
  dsimp only
  induction m with
  | zero => simp [tfheBitonicMergeVec]
  | succ k ih =>
    let cmp := tfheCompareLayerVec b_g b_ks S B r bk ksk ascending cts
    have hlen : (cts.toList.map lweCtResidues).length = 2 * 2 ^ k := by
      simp [arity_eq_two_pow, pow_succ, Nat.mul_comm]
    have hch : 2 * 2 ^ k ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.two_pow_pos k).ne'
    have hlay : step (k + 2) ascending (cts.toList.map lweCtResidues) (k + 1, k) =
        cmp.toList.map lweCtResidues := by
      dsimp only [step]
      rw [tfheBitonicLayerStepResidues]
      dsimp only
      rw [half_len_eq (by simp : (cts.toList.map lweCtResidues).length = arity (k + 1))
        (Nat.le_succ k), ite_eq_right hch, hlen, Nat.div_self (Nat.pos_of_ne_zero hch)]
      simp only [↓reduceIte, List.range_one, List.flatMap_singleton, Nat.zero_mul, Nat.zero_min,
        Nat.one_mul, Nat.min_self, List.drop_zero, ← hlen, List.take_length, List.drop_length,
        List.append_nil]
      exact tfheCompareLayerResidues_eq b_g b_ks S B r bk ksk ascending cts
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, show tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks
        S B r (bkResidues bk) (lweKSKResidues ksk) (k + 1 + 1) ascending =
        step (k + 2) ascending from rfl,
      hlay, toList_map_halves cmp,
      hcomm k _ (fun _ hj => List.mem_range.mp (List.mem_reverse.mp hj)) _ _ (by simp) (by simp),
      ih _, ih _, ← toList_map_fin_append]
    rfl

/-- `tfheBitonicSortResidues` agrees with `tfheBitonicSort` on canonical residue lists for all
`depth, q : ℕ` (including `depth = 0`, `q = 0`, and `q = 1`). -/
theorem tfheBitonicSortResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (depth : ℕ) (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) :
    tfheBitonicSortResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk) (lweKSKResidues ksk)
        ascending (List.ofFn fun i => lweCtResidues (cts i)) =
      List.ofFn fun i => lweCtResidues
        (tfheBitonicSort b_g b_ks S B r bk ksk depth ascending cts i) := by
  let step := tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk)
    (lweKSKResidues ksk)
  let stg D a0 k acc := (List.range (k + 1)).reverse.foldl (fun a j => step D a0 a (k, j)) acc
  have hfold_app {P : ℕ → Prop} D a0 (F : ℕ → Bool → ℕ → List (List ℕ × ℕ) → List (List ℕ × ℕ))
      (hL : ∀ a' i u, P i → (F D a' i u).length = u.length)
      (hA : ∀ i u₁ u₂, P i → u₁.length = arity D → u₂.length = arity D →
        F (D + 1) a0 i (u₁ ++ u₂) = F D true i u₁ ++ F D false i u₂)
      (is : List ℕ) (hi : ∀ i ∈ is, P i) (u₁ u₂ : List (List ℕ × ℕ))
      (hu₁ : u₁.length = arity D) (hu₂ : u₂.length = arity D) :
      is.foldl (fun a i => F (D + 1) a0 i a) (u₁ ++ u₂) =
        is.foldl (fun a i => F D true i a) u₁ ++ is.foldl (fun a i => F D false i a) u₂ := by
    induction is generalizing u₁ u₂ with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, hA i u₁ u₂ (hi i (by simp)) hu₁ hu₂]
      exact ih (fun x hx => hi x (List.mem_cons_of_mem _ hx)) _ _
        ((hL true i u₁ (hi i (by simp))).trans hu₁) ((hL false i u₂ (hi i (by simp))).trans hu₂)
  have hsort (D : ℕ) (asc : Bool) (v : Vector (LWECiphertext n q) (arity D)) :
      (List.range D).foldl (fun acc k => stg D asc k acc) (v.toList.map lweCtResidues) =
        (tfheBitonicSortVec b_g b_ks S B r bk ksk D asc v).toList.map lweCtResidues := by
    induction D generalizing asc with
    | zero => simp [tfheBitonicSortVec]
    | succ D ih =>
      have hlen_stg k a' u : (stg D a' k u).length = u.length := by
        dsimp only [stg]
        induction (List.range (k + 1)).reverse generalizing u with
        | nil => rfl
        | cons _ _ ih' => exact (ih' _).trans (tfheBitonicLayerStepResidues_length ..)
      have hsplit : v.toList.map lweCtResidues = _ := toList_map_halves (m := arity D) v
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hsplit,
        hfold_app (P := (· < D)) D asc stg (fun a' k u _ => hlen_stg k a' u) (fun k _ _ hk h1 h2 =>
          hfold_app (P := (· ≤ k)) D asc (fun D' a' j a => step D' a' a (k, j))
            (fun _ _ _ _ => tfheBitonicLayerStepResidues_length ..)
            (fun j _ _ hj hx₁ hx₂ => tfheBitonicLayerStepResidues_append d q b_g b_ks ℓ ℓ_ks
              S B r (bkResidues bk) (lweKSKResidues ksk) D k j hk hj asc _ _ hx₁ hx₂)
            _ (fun _ h => Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_reverse.mp h))) _ _ h1 h2)
          (List.range D) (fun _ hk => List.mem_range.mp hk) _ _ (by simp) (by simp),
        ih true _, ih false _, ← toList_map_fin_append, tfheBitonicSortVec]
      have hm := tfheBitonicMergeResidues_eq b_g b_ks S B r bk ksk (D + 1) asc (Vector.ofFn
        (Fin.append (tfheBitonicSortVec b_g b_ks S B r bk ksk D true (Vector.ofFn (v.get ∘
          Fin.castAdd (arity D)))).get (tfheBitonicSortVec b_g b_ks S B r bk ksk D false
          (Vector.ofFn (v.get ∘ Fin.natAdd (arity D)))).get))
      rw [tfheBitonicMergeResidues, show (List.map lweCtResidues _).length.size - 1 = D + 1 by
        simp [arity_eq_two_pow, Nat.size_pow]] at hm
      dsimp only [stg, step] at hm ⊢
      simp only [tfheBitonicLayerStepResidues, ↓reduceIte] at hm ⊢
      exact hm
  rw [tfheBitonicSortResidues, show (List.ofFn fun i : Fin (arity depth) =>
      lweCtResidues (cts i)).length.size - 1 = depth by simp [arity_eq_two_pow, Nat.size_pow],
    List.foldl_flatMap, show (List.ofFn fun i : Fin (arity depth) => lweCtResidues (cts i)) =
      (Vector.ofFn cts).toList.map lweCtResidues from
        List.ext_getElem (by simp) fun _ _ _ => by simp]
  have h := hsort depth ascending (Vector.ofFn cts)
  simp only [List.foldl_map] at h ⊢
  refine h.trans (List.ext_getElem (by simp) fun i h1 _ => ?_)
  cases depth with
  | zero => simp [tfheBitonicSort, tfheBitonicSortVec, Fin.cast,
      Nat.lt_one_iff.mp (by simpa [tfheBitonicSortVec, arity] using h1)]
  | succ _ => simp [tfheBitonicSort, Vector.get]

/-- `tfheBitonicSortResidues` agrees with `tfheBitonicSortGates` on canonical residue lists for
all `depth, q : ℕ` (including `depth = 0`, `q = 0`, and `q = 1`). -/
theorem tfheBitonicSortResidues_eq_gates {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks S B r : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (depth : ℕ) (ascending : Bool) (cts : Fin (arity depth) → LWECiphertext n q) :
    tfheBitonicSortResidues d q b_g b_ks ℓ ℓ_ks S B r (bkResidues bk) (lweKSKResidues ksk)
        ascending (List.ofFn fun i => lweCtResidues (cts i)) =
      (tfheBitonicSortGates b_g b_ks S B r bk ksk depth ascending cts).toList.map
        lweCtResidues := by
  rw [tfheBitonicSortResidues_eq]
  cases depth with
  | zero =>
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp only [tfheBitonicSort, tfheBitonicSortGates, List.getElem_ofFn, List.getElem_map,
        Vector.getElem_toList, Vector.getElem_ofFn]
  | succ depth =>
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp [tfheBitonicSort, tfheBitonicSortGates, Vector.get]

/-- `tfheBitonicDecodeResidues` agrees with `tfheBitonicDecode` for all `d, q, n, S : ℕ`
(including `d = 0`, `q = 0`, `q = 1`, `n = 0`, and `S = 0`). -/
theorem tfheBitonicDecodeResidues_eq (d q n S : ℕ) (s_in : Fin n → Bool)
    (ct : LWECiphertext n q) :
    tfheBitonicDecodeResidues d q S (polyResidues (binarySecret q s_in)) (lweCtResidues ct) =
      tfheBitonicDecode d q n S s_in ct := by
  by_cases hq : q ≤ 1
  · rw [tfheBitonicDecodeResidues, tfheBitonicDecode,
      Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inl hq),
      Cslib.ForMathlib.ZMod.modulusSwitch_eq_zero_of_le_one (Or.inl hq)]
    simp
  · have : NeZero q := ⟨by omega⟩
    rw [tfheBitonicDecodeResidues, tfheBitonicDecode, lwePhaseResidues_eq,
      Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq]

/-- `tfheCompareSwapDecodeResidues` agrees with decoding both outputs of `tfheCompareSwap` for
all `q, S : ℕ` (including `q = 0`, `q = 1`, and `S = 0`). -/
theorem tfheCompareSwapDecodeResidues_eq {d q n : ℕ} [NeZero d] (S B r : ℕ) (p : TFHEPBSParams)
    (bk : Fin n → RGSWCiphertext d q p.ellBr) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (s_in : Fin n → Bool) (ct_a ct_b : LWECiphertext n q) :
    tfheCompareSwapDecodeResidues d q S B r p (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (binarySecret q s_in)) (lweCtResidues ct_a) (lweCtResidues ct_b) =
      let out := tfheCompareSwap p.bG p.bKs S B r bk ksk ct_a ct_b
      (tfheBitonicDecode d q n S s_in out.1, tfheBitonicDecode d q n S s_in out.2) := by
  simp only [tfheCompareSwapDecodeResidues, tfheCompareSwapResidues_eq,
    tfheBitonicDecodeResidues_eq]

/-- `tfheBitonicSortDecodeResidues` agrees with slotwise decoding of `tfheBitonicSort` for all
`depth, q, S : ℕ` (including `depth = 0`, `q = 0`, `q = 1`, and `S = 0`). -/
theorem tfheBitonicSortDecodeResidues_eq {d q n : ℕ} [NeZero d] (S B r : ℕ) (p : TFHEPBSParams)
    (bk : Fin n → RGSWCiphertext d q p.ellBr) (ksk : LWEKeySwitchKey d n q p.ellKs)
    (depth : ℕ) (ascending : Bool) (s_in : Fin n → Bool)
    (cts : Fin (arity depth) → LWECiphertext n q) :
    tfheBitonicSortDecodeResidues d q S B r p (bkResidues bk) (lweKSKResidues ksk) ascending
        (polyResidues (binarySecret q s_in)) (List.ofFn fun i => lweCtResidues (cts i)) =
      List.ofFn fun i => tfheBitonicDecode d q n S s_in
        (tfheBitonicSort p.bG p.bKs S B r bk ksk depth ascending cts i) := by
  rw [tfheBitonicSortDecodeResidues, tfheBitonicSortResidues_eq, List.map_ofFn]
  congr 1
  funext i
  exact tfheBitonicDecodeResidues_eq d q n S s_in _

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

private structure BitonicSortP where
  d : ℕ
  q : ℕ
  bG : ℕ
  bKs : ℕ
  ellBr : ℕ
  ellKs : ℕ
  S : ℕ
  B : ℕ
  r : ℕ
  bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
  ksk : List (List (List ℕ × ℕ))
  depth : ℕ
  ascending : Bool

private enc_structure encBitonicSortP : BitonicSortP where
  d : encUnary, q : encNat, bG : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat,
  S : encNat, B : encNat, r : encNat, bk : encBKResidues, ksk : encLWEKSKResidues,
  depth : encNat, ascending : encBool

private def ctBounded (maxLen maxBits : ℕ) (ct : List ℕ × ℕ) : Prop :=
  ct.1.length ≤ maxLen ∧ (∀ r ∈ ct.1, (encNat r).length ≤ maxBits) ∧
    (encNat ct.2).length ≤ maxBits

private theorem ctBounded_of_mem_encList (cts : List (List ℕ × ℕ)) {M B : ℕ}
    (hM : (encList encLWECtResidues cts).length ≤ M)
    (hB : (encList encLWECtResidues cts).length ≤ B)
    {ct : List ℕ × ℕ} (hct : ct ∈ cts) : ctBounded M B ct := by
  have hctL : (encLWECtResidues ct).length ≤ (encList encLWECtResidues cts).length :=
    length_le_encList_of_mem encLWECtResidues hct
  have hprod : (encLWECtResidues ct).length =
      2 * (encList encNat ct.1).length + 1 + (encNat ct.2).length := by
    simp only [encLWECtResidues, length_encProd]
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have := Cslib.Encoding.length_le_length_encList encNat ct.1
    omega
  · have := length_le_encList_of_mem encNat hr
    omega
  · omega

private theorem ctBounded_length_le (maxLen maxBits : ℕ) (ct : List ℕ × ℕ)
    (h : ctBounded maxLen maxBits ct) :
    (encLWECtResidues ct).length ≤ 2 * (maxLen * (2 * maxBits + 1)) + 1 + maxBits := by
  have hl := length_encList_le_mul encNat h.1 h.2.1
  have hr := h.2.2
  enc_len [encLWECtResidues]

private theorem pbsResidues_ctBounded (d q b_g b_ks ℓ ℓ_ks maxLen maxBits : ℕ)
    (hqB : (encNat q).length ≤ maxBits)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ)
    (hct : ct.1.length ≤ maxLen) :
    ctBounded maxLen maxBits (pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk lut ct) := by
  have hres (r : ℕ) (hr : q = 0 → r = 0) (hlt : 0 < q → r < q) :
      (encNat r).length ≤ maxBits := by
    cases q with
    | zero => simpa only [hr rfl] using (length_encNat_mono (Nat.zero_le 0)).trans hqB
    | succ q' => exact (length_encNat_mono (hlt (Nat.succ_pos q')).le).trans hqB
  cases q with
  | zero =>
    rw [pbsResidues_q_zero]
    have hz := hres 0 (fun _ => rfl) (by omega)
    exact ⟨by simpa using hct, fun r hr => by simp [List.eq_of_mem_replicate hr], hz⟩
  | succ q' =>
    simp only [pbsResidues, lweKeySwitchResidues, ctBounded, List.length_map, List.length_range]
    refine ⟨hct, fun r hr => ?_, hres _ (by omega) fun _ => ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact hres _ (by omega) fun _ => Nat.mod_lt _ (Nat.succ_pos q')
    · exact (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))

private theorem tfheCompareLayer_ctBounded (d q b_g b_ks ℓ ℓ_ks S B r maxLen maxBits : ℕ)
    (hqB : (encNat q).length ≤ maxBits)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (asc : Bool) (cts : List (List ℕ × ℕ))
    (hcts : ∀ ct ∈ cts, ctBounded maxLen maxBits ct) :
    ∀ ct ∈ tfheCompareLayerResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk asc cts,
      ctBounded maxLen maxBits ct := by
  intro ct hct
  have hpair p (hp : p ∈ ((cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2))).map
      (fun p => tfheCompareSwapResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk p.1 p.2)) :
      ctBounded maxLen maxBits p.1 ∧ ctBounded maxLen maxBits p.2 := by
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hp
    let pos := pbsResidues d q b_g b_ks ℓ ℓ_ks bk ksk (tfheReluLUTResidues d q S B r)
      (lweSubResidues q ab.1 ab.2)
    have ha : (lweSubResidues q ab.1 pos).1.length ≤ maxLen := by
      simpa only [lweSubResidues, subResidues, List.length_map, List.length_zip] using
        (Nat.min_le_left _ _).trans (hcts ab.1 (List.mem_of_mem_take (List.of_mem_zip hab).1)).1
    have hb : (lweAddResidues q ab.2 pos).1.length ≤ maxLen := by
      simpa only [lweAddResidues, addResidues, List.length_map, List.length_zip] using
        (Nat.min_le_left _ _).trans (hcts ab.2 (List.mem_of_mem_drop (List.of_mem_zip hab).2)).1
    exact ⟨pbsResidues_ctBounded d q b_g b_ks ℓ ℓ_ks maxLen maxBits hqB bk ksk _ _ ha,
           pbsResidues_ctBounded d q b_g b_ks ℓ ℓ_ks maxLen maxBits hqB bk ksk _ _ hb⟩
  rw [tfheCompareLayerResidues] at hct
  dsimp only at hct
  set pairs := ((cts.take (cts.length / 2)).zip (cts.drop (cts.length / 2))).map
    (fun p => tfheCompareSwapResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk p.1 p.2)
  have hmem : (ct ∈ pairs.map Prod.fst ∨ ct ∈ pairs.map Prod.snd) ∨
      ct ∈ cts.drop (2 * (cts.length / 2)) := by
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hct <;> tauto
  rcases hmem with (h1 | h2) | htail
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    exact (hpair p hp).1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
    exact (hpair p hp).2
  · exact hcts ct (List.mem_of_mem_drop htail)

/-- `tfheBitonicLayerStepResidues` preserves mask-length bound `maxLen` and keeps all residue
encoding lengths bounded by `maxBits` whenever `(encNat q).length ≤ maxBits` (see
`tfheBitonicLayerStepResidues_length` for list length). -/
theorem tfheBitonicLayerStepResidues_bound (d q b_g b_ks ℓ ℓ_ks S B r depth : ℕ)
    (maxLen maxBits : ℕ) (hqB : (encNat q).length ≤ maxBits)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ascending : Bool)
    (cts : List (List ℕ × ℕ)) (kj : ℕ × ℕ)
    (hcts : ∀ ct ∈ cts, ct.1.length ≤ maxLen ∧ (∀ c ∈ ct.1, (encNat c).length ≤ maxBits) ∧
      (encNat ct.2).length ≤ maxBits) :
    ∀ ct ∈ tfheBitonicLayerStepResidues d q b_g b_ks ℓ ℓ_ks S B r bk ksk
        depth ascending cts kj,
      ct.1.length ≤ maxLen ∧ (∀ c ∈ ct.1, (encNat c).length ≤ maxBits) ∧
        (encNat ct.2).length ≤ maxBits := by
  intro ct hct
  rw [tfheBitonicLayerStepResidues] at hct
  rcases List.mem_append.mp hct with h1 | h2
  · obtain ⟨_, _, hb⟩ := List.mem_flatMap.mp h1
    exact tfheCompareLayer_ctBounded _ _ _ _ _ _ _ _ _ _ _ hqB _ _ _ _
      (fun x hx => hcts x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) ct hb
  · exact hcts ct (List.mem_of_mem_drop h2)

/-- `tfheReluLUTResidues` is computable in polynomial time with unary `d` and binary
`q, S, B, r`. -/
@[fun_prop]
theorem computableInPolyTime_tfheReluLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q S B r : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => tfheReluLUTResidues (d x) (q x) (S x) (B x) (r x))
      enc (encList encNat) := by
  unfold tfheReluLUTResidues
  realize_ppt

/-- `tfheCompareSwapResidues` is computable in polynomial time with unary `d` and binary `q, b_g,
b_ks, ℓ, ℓ_ks, S, B, r`. -/
@[fun_prop]
theorem computableInPolyTime_tfheCompareSwapResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ct_a ct_b : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (ha : ComputableInPolyTime ct_a enc encLWECtResidues)
    (hb : ComputableInPolyTime ct_b enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheCompareSwapResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (ct_a x) (ct_b x))
      enc (encProd encLWECtResidues encLWECtResidues) := by
  unfold tfheCompareSwapResidues
  realize_ppt

/-- `tfheCompareLayerResidues` is computable in polynomial time with unary `d` and binary `q, b_g,
b_ks, ℓ, ℓ_ks, S, B, r`. -/
@[fun_prop]
theorem computableInPolyTime_tfheCompareLayerResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {asc : α → Bool} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheCompareLayerResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (asc x) (cts x))
      enc (encList encLWECtResidues) := by
  unfold tfheCompareLayerResidues
  realize_ppt

/-- `tfheBitonicLayerStepResidues` is computable in polynomial time with unary `d` and binary
`q, b_g, b_ks, ℓ, ℓ_ks, S, B, r, depth, kj`; `n` is derived from `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheBitonicLayerStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r depth : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {asc : α → Bool}
    {cts : α → List (List ℕ × ℕ)} {kj : α → ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hkj : ComputableInPolyTime kj enc (encProd encNat encNat)) :
    ComputableInPolyTime
      (fun x => tfheBitonicLayerStepResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (depth x) (asc x) (cts x) (kj x))
      enc (encList encLWECtResidues) := by
  have hctsLen : ComputableInPolyTime (fun x => (cts x).length) enc encUnary := by realize_ppt
  let chunk (x : α) : ℕ := 2 * min (2 ^ min (kj x).2 (cts x).length.size) (cts x).length
  have hchunk : ComputableInPolyTime chunk enc encUnary := by
    have hsz : ComputableInPolyTime (fun x => (cts x).length.size) enc encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hctsLen)
    have hexp : ComputableInPolyTime (fun x => min (kj x).2 (cts x).length.size) enc encUnary :=
      (ComputableInPolyTime.binary_min_unary' hsz
        (by realize_ppt : ComputableInPolyTime (fun x => (kj x).2) enc encNat)).of_enc_eq
        fun _ => congrArg encUnary (Nat.min_comm _ _)
    have hhalf := ComputableInPolyTime.binary_min_unary' hctsLen
      (ComputableInPolyTime.binary_two_pow.comp hexp)
    exact (ComputableInPolyTime.unary_add.comp (hhalf.pair hhalf)).of_enc_eq fun x =>
      congrArg encUnary (by
        dsimp only [chunk, Function.comp_def]
        rw [Nat.min_comm]
        omega)
  have hnChunks : ComputableInPolyTime
      (fun x => if chunk x = 0 then 0 else (cts x).length / chunk x) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hctsLen (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.unary_to_binary.comp hctsLen)
      (ComputableInPolyTime.unary_to_binary.comp hchunk))).of_enc_eq fun x =>
      congrArg encUnary (by
        split_ifs with h0
        · simp [h0]
        · exact (Nat.min_eq_right (Nat.div_le_self _ _)).symm)
  have hflat := ComputableInPolyTime.flatMapWithInput (encA := encUnary) (encB := encLWECtResidues)
    (f := fun (x : α) (b : ℕ) =>
      tfheCompareLayerResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x)
        (if (kj x).1 + 1 = depth x then asc x else !(b.testBit ((kj x).1 - (kj x).2)))
        (((cts x).drop (min (b * chunk x) (cts x).length)).take (chunk x)))
    (by realize_ppt : ComputableInPolyTime
      (fun x => List.range (if chunk x = 0 then 0 else (cts x).length / chunk x))
      enc (encList encUnary))
    (by
      have hfs := ComputableInPolyTime.fst enc encUnary
      have hb := ComputableInPolyTime.snd enc encUnary
      have hoff : ComputableInPolyTime (fun p : α × ℕ =>
          min (p.2 * chunk p.1) (cts p.1).length) (encProd enc encUnary) encUnary :=
        (ComputableInPolyTime.binary_min_unary' (hctsLen.comp hfs)
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hb)
            (ComputableInPolyTime.unary_to_binary.comp (hchunk.comp hfs)))).of_enc_eq
          fun _ => congrArg encUnary (Nat.min_comm _ _)
      have hsub := ComputableInPolyTime.binary_sub'
        (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).1) _ encNat)
        (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => (kj p.1).2) _ encNat)
      have ht := ComputableInPolyTime.binary_testBit_binary
        (ComputableInPolyTime.unary_to_binary.comp hb) hsub
      realize_ppt)
  have htail : ComputableInPolyTime (fun x =>
      min ((if chunk x = 0 then 0 else (cts x).length / chunk x) * chunk x) (cts x).length)
      enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hctsLen (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.unary_to_binary.comp hnChunks)
      (ComputableInPolyTime.unary_to_binary.comp hchunk))).of_enc_eq
      fun _ => congrArg encUnary (Nat.min_comm _ _)
  exact (ComputableInPolyTime.listAppend encLWECtResidues).comp
    (hflat.prod (ComputableInPolyTime.listDropWithInput hcts htail))

private theorem computableInPolyTime_foldLayerSchedule {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r depth : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {asc : α → Bool}
    {cts : α → List (List ℕ × ℕ)} {sched : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hdepth : ComputableInPolyTime depth enc encNat)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hsched : ComputableInPolyTime sched enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => (sched x).foldl (fun acc kj =>
      tfheBitonicLayerStepResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (depth x) (asc x) acc kj) (cts x))
      enc (encList encLWECtResidues) := by
  let par (x : α) : BitonicSortP :=
    ⟨d x, q x, b_g x, b_ks x, ℓ x, ℓ_ks x, S x, B x, r x, bk x, ksk x, depth x, asc x⟩
  let MB (x : α) := max (encNat (q x)).length (encList encLWECtResidues (cts x)).length
  have hlenB := hcts.polyBounded_length
  have hctsLenB : PolyBounded (fun x => (enc x).length) (fun x => (cts x).length) := by
    have h : ComputableInPolyTime (fun x => (cts x).length) enc encUnary := by realize_ppt
    simpa only [encUnary_apply, List.length_replicate] using h.polyBounded_length
  have hmaxB : PolyBounded (fun x => (enc x).length) MB :=
    (hq.polyBounded_length.add hlenB).mono fun _ =>
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact ComputableInPolyTime.foldlWith_inv
    (encP := encBitonicSortP) (encA := encProd encNat encNat)
    (encL := encList (encProd encNat encNat)) (encB := encList encLWECtResidues)
    (par := par) (step := fun p acc kj => tfheBitonicLayerStepResidues p.d p.q p.bG p.bKs
      p.ellBr p.ellKs p.S p.B p.r p.bk p.ksk p.depth p.ascending acc kj)
    (list := sched)
    (by
      dsimp only [par]
      realize_ppt)
    hsched hcts (by realize_ppt)
    (fun x acc => acc.length = (cts x).length ∧
      ∀ ct ∈ acc, ctBounded (encList encLWECtResidues (cts x)).length (MB x) ct)
    (fun x => ⟨rfl, fun _ hct => ctBounded_of_mem_encList (cts x) le_rfl (le_max_right _ _) hct⟩)
    (fun x acc _ _ ⟨hl, hc⟩ => ⟨(tfheBitonicLayerStepResidues_length ..).trans hl,
      tfheBitonicLayerStepResidues_bound _ _ _ _ _ _ _ _ _ _ _ _ (le_max_left _ _) _ _ _ _ _ hc⟩)
    (size := fun x => (cts x).length * (2 * (2 * ((encList encLWECtResidues (cts x)).length *
      (2 * MB x + 1)) + 1 + MB x) + 1))
    (by growth_poly)
    (fun x acc ⟨hl, hc⟩ => length_encList_le_mul encLWECtResidues hl.le
      fun ct hct => ctBounded_length_le _ _ ct (hc ct hct))

/-- `tfheBitonicMergeResidues` is computable in polynomial time with unary `d` and binary `q, b_g,
b_ks, ℓ, ℓ_ks, S, B, r`; both `n` and `m` are derived from `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheBitonicMergeResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {asc : α → Bool} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheBitonicMergeResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (asc x) (cts x))
      enc (encList encLWECtResidues) := by
  have hm : ComputableInPolyTime (fun x => (cts x).length.size - 1) enc encUnary := by
    have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
      (by realize_ppt : ComputableInPolyTime (fun x => (cts x).length) enc encUnary))
    realize_ppt
  have hmB := ComputableInPolyTime.unary_to_binary.comp hm
  have h := computableInPolyTime_foldLayerSchedule (depth := fun x => (cts x).length.size - 1 + 1)
    (sched := fun x => (List.range ((cts x).length.size - 1)).reverse.map
      ((cts x).length.size - 1, ·))
    hd hq hb_g hb_ks hℓ hℓ_ks hS hB hr hbk hksk (by realize_ppt) hasc hcts
    (ComputableInPolyTime.mapWith (encP := encNat) (encA := encUnary)
      (encB := encProd encNat encNat)
      ((ComputableInPolyTime.fst encNat encUnary).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)))
      hmB (by realize_ppt : ComputableInPolyTime
        (fun x => (List.range ((cts x).length.size - 1)).reverse) enc (encList encUnary)))
  exact h.of_enc_eq fun x => congrArg (encList encLWECtResidues) (by
    rw [tfheBitonicMergeResidues, List.foldl_map])

/-- `tfheBitonicSortResidues` is computable in polynomial time with unary `d` and binary `q, b_g,
b_ks, ℓ, ℓ_ks, S, B, r`; both `n` and `depth` are derived from `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheBitonicSortResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks S B r : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {asc : α → Bool} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheBitonicSortResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (S x) (B x) (r x) (bk x) (ksk x) (asc x) (cts x))
      enc (encList encLWECtResidues) := by
  have hd_u : ComputableInPolyTime (fun x => (cts x).length.size - 1) enc encUnary := by
    have hs := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
      (by realize_ppt : ComputableInPolyTime (fun x => (cts x).length) enc encUnary))
    realize_ppt
  have hd_b := ComputableInPolyTime.unary_to_binary.comp hd_u
  have hschedU : ComputableInPolyTime (fun x => (List.range ((cts x).length.size - 1)).flatMap
      fun k => (List.range (k + 1)).reverse.map (k, ·)) enc (encList (encProd encUnary encUnary)) :=
    by realize_ppt
  have hschedB : ComputableInPolyTime (fun x => (List.range ((cts x).length.size - 1)).flatMap
      fun k => (List.range (k + 1)).reverse.map (k, ·)) enc (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.mapWith (encP := encBool) (encA := encProd encUnary encUnary)
      (encB := encProd encNat encNat)
      ((ComputableInPolyTime.unary_to_binary.comp
          (by realize_ppt : ComputableInPolyTime
            (fun p : Bool × (ℕ × ℕ) => p.2.1) _ encUnary)).prod
       (ComputableInPolyTime.unary_to_binary.comp
          (by realize_ppt : ComputableInPolyTime
            (fun p : Bool × (ℕ × ℕ) => p.2.2) _ encUnary)))
      (ComputableInPolyTime.const false) hschedU).of_enc_eq fun _ => congrArg _ (by simp)
  exact computableInPolyTime_foldLayerSchedule (depth := fun x => (cts x).length.size - 1)
    hd hq hb_g hb_ks hℓ hℓ_ks hS hB hr hbk hksk hd_b hasc hcts hschedB

/-- `tfheBitonicDecodeResidues` is computable in polynomial time with all scalars (`d`, `q`, `S`)
in binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_tfheBitonicDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {d q S : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => tfheBitonicDecodeResidues (d x) (q x) (S x) (s x) (ct x))
      enc encNat := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  unfold tfheBitonicDecodeResidues
  realize_ppt

/-- `tfheCompareSwapDecodeResidues` is computable in polynomial time with unary `d` and binary
`q, S, B, r`, and `TFHEPBSParams`. -/
@[fun_prop]
theorem computableInPolyTime_tfheCompareSwapDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {d q S B r : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {s : α → List ℕ}
    {ct_a ct_b : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime ct_a enc encLWECtResidues)
    (hb : ComputableInPolyTime ct_b enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => tfheCompareSwapDecodeResidues (d x) (q x) (S x) (B x) (r x) (p x)
        (bk x) (ksk x) (s x) (ct_a x) (ct_b x))
      enc (encProd encNat encNat) := by
  unfold tfheCompareSwapDecodeResidues
  realize_ppt

/-- `tfheBitonicSortDecodeResidues` is computable in polynomial time with unary `d` and binary
`q, S, B, r`, and `TFHEPBSParams`; both `n` and `depth` are derived from `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheBitonicSortDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {d q S B r : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {asc : α → Bool}
    {s : α → List ℕ} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc encNat)
    (hB : ComputableInPolyTime B enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hasc : ComputableInPolyTime asc enc encBool)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheBitonicSortDecodeResidues (d x) (q x) (S x) (B x) (r x) (p x)
        (bk x) (ksk x) (asc x) (s x) (cts x))
      enc (encList encNat) := by
  unfold tfheBitonicSortDecodeResidues
  realize_ppt

/-! ### 4. Concrete Active, Boundary, and Direction-Separation Witnesses -/

private def bsortWitPBSParams : TFHEPBSParams := ⟨2, 2, 2, 2⟩
private def bsortWitS : Fin 2 → Bool := ![true, false]
private def bsortWitPoly (a b : ℕ) : Negacyclic (ZMod 13) 2 := Negacyclic.ofCoeffs ![a, b]
private def bsortWitCt : LWECiphertext 2 13 := ⟨![9, 4], 6⟩

private def bsortWitBK2 : Fin 2 → RGSWCiphertext 2 13 2 :=
  ![⟨![⟨bsortWitPoly 1 4, bsortWitPoly 2 3⟩, ⟨bsortWitPoly 5 2, bsortWitPoly 6 8⟩],
     ![⟨bsortWitPoly 3 1, bsortWitPoly 7 2⟩, ⟨bsortWitPoly 4 6, bsortWitPoly 9 5⟩]⟩,
    ⟨![⟨bsortWitPoly 2 5, bsortWitPoly 1 7⟩, ⟨bsortWitPoly 3 8, bsortWitPoly 4 2⟩],
     ![⟨bsortWitPoly 6 3, bsortWitPoly 5 1⟩, ⟨bsortWitPoly 8 4, bsortWitPoly 2 9⟩]⟩]

private def bsortWitKSK2 : LWEKeySwitchKey 2 2 13 2 :=
  ⟨![![⟨![2, 3], 5⟩, ⟨![7, 1], 3⟩], ![⟨![4, 6], 9⟩, ⟨![1, 5], 6⟩]]⟩

private def bsortWitCts4 : Vector (LWECiphertext 2 13) (arity 2) :=
  Vector.ofFn ![⟨![9, 4], 6⟩, ⟨![3, 7], 11⟩, ⟨![5, 2], 8⟩, ⟨![10, 1], 4⟩]

private def bsortWitCts2 : Vector (LWECiphertext 2 13) (arity 1) :=
  Vector.ofFn ![⟨![9, 4], 6⟩, ⟨![3, 7], 11⟩]

private def bsortWitBK0 : Fin 0 → RGSWCiphertext 2 0 0 := Fin.elim0
private def bsortWitKSK0 : LWEKeySwitchKey 2 0 0 0 := ⟨fun _ => Fin.elim0⟩
private def bsortWitCt0 : LWECiphertext 0 0 := ⟨Fin.elim0, 5⟩
private def bsortWitCts2q0 : Vector (LWECiphertext 0 0) (arity 1) :=
  Vector.ofFn ![⟨Fin.elim0, 5⟩, ⟨Fin.elim0, 9⟩]
private def bsortWitBK1 : Fin 2 → RGSWCiphertext 2 1 0 := fun _ => ⟨Fin.elim0, Fin.elim0⟩
private def bsortWitKSK1 : LWEKeySwitchKey 2 2 1 0 := ⟨fun _ => Fin.elim0⟩
private def bsortWitCts2q1 : Vector (LWECiphertext 2 1) (arity 1) :=
  Vector.ofFn ![⟨![0, 0], 0⟩, ⟨![0, 0], 0⟩]
private def bsortWitCtq0 : LWECiphertext 2 0 := ⟨![9, 4], 6⟩
private def bsortWitCtq1 : LWECiphertext 2 1 := ⟨![0, 0], 0⟩

-- Active nonzero-mask witness for `tfheReluLUTResidues` and `tfheBitonicDecodeResidues`.
private example :
    tfheReluLUTResidues 4 13 2 2 1 = [0, 2, 2, 4] ∧
      tfheReluLUTResidues 4 13 2 2 1 =
        polyResidues (testPoly (tfheReluLUT 4 13 2 2 1)).coeffs ∧
      tfheBitonicDecodeResidues 2 13 1 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = 3 ∧
      tfheBitonicDecodeResidues 2 13 1 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = tfheBitonicDecode 2 13 2 1 bsortWitS bsortWitCt := by
  refine ⟨by decide, tfheReluLUTResidues_eq 4 13 2 2 1, by decide,
    tfheBitonicDecodeResidues_eq 2 13 2 1 bsortWitS bsortWitCt⟩

-- Zero-binder boundary witnesses: `d = 0`, `q = 0`, `q = 1`, `S = 0`, `B = 0`, `depth = 0, 1`,
-- `n = 0`, and `ℓ = 0`, linked via the public `*_eq` theorems.
private example :
    tfheReluLUTResidues 0 13 2 2 1 = [] ∧
      tfheReluLUTResidues 4 0 2 2 1 = [0, 0, 0, 0] ∧
      tfheReluLUTResidues 4 1 2 2 1 = [0, 0, 0, 0] ∧
      tfheReluLUTResidues 4 13 0 2 1 = [0, 0, 0, 0] ∧
      tfheBitonicDecodeResidues 0 13 1 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = 0 ∧
      tfheBitonicDecodeResidues 0 13 1 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = tfheBitonicDecode 0 13 2 1 bsortWitS bsortWitCt ∧
      tfheBitonicDecodeResidues 2 0 1 (polyResidues (binarySecret 0 bsortWitS))
        (lweCtResidues bsortWitCtq0) = 0 ∧
      tfheBitonicDecodeResidues 2 0 1 (polyResidues (binarySecret 0 bsortWitS))
        (lweCtResidues bsortWitCtq0) = tfheBitonicDecode 2 0 2 1 bsortWitS bsortWitCtq0 ∧
      tfheBitonicDecodeResidues 2 1 1 (polyResidues (binarySecret 1 bsortWitS))
        (lweCtResidues bsortWitCtq1) = 0 ∧
      tfheBitonicDecodeResidues 2 1 1 (polyResidues (binarySecret 1 bsortWitS))
        (lweCtResidues bsortWitCtq1) = tfheBitonicDecode 2 1 2 1 bsortWitS bsortWitCtq1 ∧
      tfheBitonicDecodeResidues 2 13 0 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = 0 ∧
      tfheBitonicDecodeResidues 2 13 0 (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues bsortWitCt) = tfheBitonicDecode 2 13 2 0 bsortWitS bsortWitCt := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    tfheBitonicDecodeResidues_eq 0 13 2 1 bsortWitS bsortWitCt, by decide,
    tfheBitonicDecodeResidues_eq 2 0 2 1 bsortWitS bsortWitCtq0, by decide,
    tfheBitonicDecodeResidues_eq 2 1 2 1 bsortWitS bsortWitCtq1, by decide,
    tfheBitonicDecodeResidues_eq 2 13 2 0 bsortWitS bsortWitCt⟩

private example :
    tfheBitonicSortResidues 2 0 0 0 0 0 0 0 0 (bkResidues bsortWitBK0)
        (lweKSKResidues bsortWitKSK0) true [lweCtResidues bsortWitCt0] =
        [lweCtResidues bsortWitCt0] ∧
      tfheBitonicSortResidues 2 0 0 0 0 0 0 0 0 (bkResidues bsortWitBK0)
        (lweKSKResidues bsortWitKSK0) true [lweCtResidues bsortWitCt0] =
        List.ofFn (fun i => lweCtResidues
          (tfheBitonicSort 0 0 0 0 0 bsortWitBK0 bsortWitKSK0 0 true ![bsortWitCt0] i)) ∧
      tfheCompareSwapResidues 2 0 0 0 0 0 1 0 0 (bkResidues bsortWitBK0)
        (lweKSKResidues bsortWitKSK0) (lweCtResidues bsortWitCt0) (lweCtResidues bsortWitCt0) =
        (([], 0), ([], 0)) ∧
      tfheBitonicSortResidues 2 0 0 0 0 0 0 0 0 (bkResidues bsortWitBK0)
        (lweKSKResidues bsortWitKSK0) true (bsortWitCts2q0.toList.map lweCtResidues) =
        [([], 0), ([], 0)] ∧
      tfheBitonicSortResidues 2 1 0 0 0 0 1 0 0 (bkResidues bsortWitBK1)
        (lweKSKResidues bsortWitKSK1) true (bsortWitCts2q1.toList.map lweCtResidues) =
        [([0, 0], 0), ([0, 0], 0)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 0 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (bsortWitCts2.toList.map lweCtResidues) =
        [([0, 0], 0), ([0, 0], 0)] := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide +kernel⟩
  · simpa [arity] using tfheBitonicSortResidues_eq (d := 2) (q := 0) (ℓ := 0) (ℓ_ks := 0) (n := 0)
      0 0 0 0 0 bsortWitBK0 bsortWitKSK0 0 true ![bsortWitCt0]
  · simpa [tfheCompareSwap, tfheReluLUT_q_zero, pbs_zero_lut_eq, materializeLWECt_eq,
      lweCtResidues, polyResidues] using
      tfheCompareSwapResidues_eq (d := 2) (q := 0) (ℓ := 0) (ℓ_ks := 0) (n := 0)
        0 0 1 0 0 bsortWitBK0 bsortWitKSK0 bsortWitCt0 bsortWitCt0

private example :
    tfheBitonicSortResidues 2 0 0 0 0 0 0 0 0 (bkResidues bsortWitBK0)
        (lweKSKResidues bsortWitKSK0) true
        (List.ofFn fun i => lweCtResidues (bsortWitCts2q0.get i)) =
        List.ofFn (fun i => lweCtResidues
          (tfheBitonicSort 0 0 0 0 0 bsortWitBK0 bsortWitKSK0 1 true bsortWitCts2q0.get i)) ∧
      tfheBitonicSortResidues 2 1 0 0 0 0 1 0 0 (bkResidues bsortWitBK1)
        (lweKSKResidues bsortWitKSK1) true
        (List.ofFn fun i => lweCtResidues (bsortWitCts2q1.get i)) =
        List.ofFn (fun i => lweCtResidues
          (tfheBitonicSort 0 0 1 0 0 bsortWitBK1 bsortWitKSK1 1 true bsortWitCts2q1.get i)) ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 0 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) =
        List.ofFn (fun i => lweCtResidues
          (tfheBitonicSort 2 2 1 0 0 bsortWitBK2 bsortWitKSK2 1 true bsortWitCts2.get i)) :=
  ⟨tfheBitonicSortResidues_eq 0 0 0 0 0 bsortWitBK0 bsortWitKSK0 1 true bsortWitCts2q0.get,
   tfheBitonicSortResidues_eq 0 0 1 0 0 bsortWitBK1 bsortWitKSK1 1 true bsortWitCts2q1.get,
   tfheBitonicSortResidues_eq 2 2 1 0 0 bsortWitBK2 bsortWitKSK2 1 true bsortWitCts2.get⟩

-- Exact residue pins for `layerStep`, `merge`, `compareSwap`, `compareLayer`, `depth = 1`
-- (`false`/`true`), `depth = 2` (`false`/`true`), decode variants, odd trailing preservation, and
-- direction separation.
private example :
    tfheBitonicLayerStepResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) 2 true (bsortWitCts4.toList.map lweCtResidues) (1, 1) =
        [([11, 0], 6), ([0, 0], 1), ([0, 9], 1), ([0, 0], 3)] ∧
      tfheBitonicLayerStepResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) 2 false (bsortWitCts4.toList.map lweCtResidues) (1, 0) =
        [([5, 3], 12), ([0, 9], 1), ([12, 5], 10), ([4, 12], 12)] ∧
      tfheBitonicMergeResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (bsortWitCts4.toList.map lweCtResidues) =
        [([5, 10], 4), ([0, 9], 12), ([8, 1], 1), ([9, 10], 8)] ∧
      tfheBitonicMergeResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (bsortWitCts4.toList.map lweCtResidues) =
        [([9, 10], 8), ([8, 1], 1), ([0, 9], 12), ([5, 10], 4)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) =
        [([0, 0], 0), ([12, 11], 10), ([10, 11], 6), ([0, 3], 0)] ∧
      tfheBitonicSortDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (polyResidues (binarySecret 13 bsortWitS))
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) = [0, 3, 3, 0] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) ≠
        tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
          (lweKSKResidues bsortWitKSK2) true
          (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) := by
  decide +kernel

private example :
    tfheCompareSwapResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) (lweCtResidues (bsortWitCts2.get ⟨0, by decide⟩))
        (lweCtResidues (bsortWitCts2.get ⟨1, by decide⟩)) = (([0, 9], 1), ([5, 3], 12)) ∧
      tfheCompareLayerResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (bsortWitCts2.toList.map lweCtResidues) =
        [([5, 3], 12), ([0, 9], 1)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) =
        [([5, 3], 12), ([0, 9], 1)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true
        (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) =
        [([0, 9], 1), ([5, 3], 12)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) =
        [([0, 3], 0), ([10, 11], 6), ([12, 11], 10), ([0, 0], 0)] ∧
      tfheCompareSwapDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues (bsortWitCts2.get ⟨0, by decide⟩))
        (lweCtResidues (bsortWitCts2.get ⟨1, by decide⟩)) = (0, 2) ∧
      tfheBitonicSortDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (polyResidues (binarySecret 13 bsortWitS))
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) = [0, 3, 3, 0] ∧
      tfheBitonicSortDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (polyResidues (binarySecret 13 bsortWitS))
        (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) = [2, 0] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true [([9, 4], 6), ([3, 7], 11), ([5, 2], 8)] =
        [([0, 9], 1), ([5, 3], 12), ([5, 2], 8)] ∧
      tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) ≠
        tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
          (lweKSKResidues bsortWitKSK2) true
          (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) := by
  decide +kernel

-- Active nonzero-mask `depth = 1` (`false`), `depth = 2` (`true`), and `compareSwap` /
-- `compareLayer` witnesses chained to the public `*_eq` theorems.
private example :
    (tfheCompareSwapResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) (lweCtResidues (bsortWitCts2.get ⟨0, by decide⟩))
        (lweCtResidues (bsortWitCts2.get ⟨1, by decide⟩)) =
      let out := tfheCompareSwap 2 2 1 2 0 bsortWitBK2 bsortWitKSK2
        (bsortWitCts2.get ⟨0, by decide⟩) (bsortWitCts2.get ⟨1, by decide⟩)
      (lweCtResidues out.1, lweCtResidues out.2)) ∧
      (tfheCompareLayerResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (bsortWitCts2.toList.map lweCtResidues) =
        (tfheCompareLayerVec 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 false bsortWitCts2).toList.map
          lweCtResidues) ∧
      (tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts2.get i)) =
        List.ofFn fun i => lweCtResidues
          (tfheBitonicSort 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 1 false bsortWitCts2.get i)) ∧
      (tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) =
        (tfheBitonicSortGates 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 true bsortWitCts4.get).toList.map
          lweCtResidues) ∧
      (tfheCompareSwapDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) (polyResidues (binarySecret 13 bsortWitS))
        (lweCtResidues (bsortWitCts2.get ⟨0, by decide⟩))
        (lweCtResidues (bsortWitCts2.get ⟨1, by decide⟩)) =
        let out := tfheCompareSwap 2 2 1 2 0 bsortWitBK2 bsortWitKSK2
          (bsortWitCts2.get ⟨0, by decide⟩) (bsortWitCts2.get ⟨1, by decide⟩)
        (tfheBitonicDecode 2 13 2 1 bsortWitS out.1, tfheBitonicDecode 2 13 2 1 bsortWitS out.2)) ∧
      (tfheBitonicSortDecodeResidues 2 13 1 2 0 bsortWitPBSParams (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (polyResidues (binarySecret 13 bsortWitS))
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) =
        List.ofFn fun i => tfheBitonicDecode 2 13 2 1 bsortWitS
          (tfheBitonicSort 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 true bsortWitCts4.get i)) ∧
      (tfheBitonicMergeResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) true (bsortWitCts4.toList.map lweCtResidues) =
        (tfheBitonicMergeVec 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 true bsortWitCts4).toList.map
          lweCtResidues) ∧
      (tfheBitonicMergeResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false (bsortWitCts4.toList.map lweCtResidues) =
        (tfheBitonicMergeVec 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 false bsortWitCts4).toList.map
          lweCtResidues) ∧
      (tfheBitonicSortResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) false
        (List.ofFn fun i => lweCtResidues (bsortWitCts4.get i)) =
        List.ofFn fun i => lweCtResidues
          (tfheBitonicSort 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 false bsortWitCts4.get i)) ∧
      (tfheBitonicLayerStepResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
        (lweKSKResidues bsortWitKSK2) 2 true
        (bsortWitCts2.toList.map lweCtResidues ++ bsortWitCts2.toList.map lweCtResidues) (0, 0) =
        tfheBitonicLayerStepResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
          (lweKSKResidues bsortWitKSK2) 1 true (bsortWitCts2.toList.map lweCtResidues) (0, 0) ++
        tfheBitonicLayerStepResidues 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
          (lweKSKResidues bsortWitKSK2) 1 false (bsortWitCts2.toList.map lweCtResidues) (0, 0)) :=
  ⟨tfheCompareSwapResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 _ _,
   tfheCompareLayerResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 false _,
   tfheBitonicSortResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 1 false bsortWitCts2.get,
   tfheBitonicSortResidues_eq_gates 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 true bsortWitCts4.get,
   tfheCompareSwapDecodeResidues_eq 1 2 0 bsortWitPBSParams bsortWitBK2 bsortWitKSK2 bsortWitS _ _,
   tfheBitonicSortDecodeResidues_eq 1 2 0 bsortWitPBSParams bsortWitBK2 bsortWitKSK2 2 true
     bsortWitS bsortWitCts4.get,
   tfheBitonicMergeResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 true bsortWitCts4,
   tfheBitonicMergeResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 false bsortWitCts4,
   tfheBitonicSortResidues_eq 2 2 1 2 0 bsortWitBK2 bsortWitKSK2 2 false bsortWitCts4.get,
   tfheBitonicLayerStepResidues_append 2 13 2 2 2 2 1 2 0 (bkResidues bsortWitBK2)
     (lweKSKResidues bsortWitKSK2) 1 0 0 (by decide) (by decide) true _ _ (by simp) (by simp)⟩

end Cslib.Crypto.RLWE.TFHE
