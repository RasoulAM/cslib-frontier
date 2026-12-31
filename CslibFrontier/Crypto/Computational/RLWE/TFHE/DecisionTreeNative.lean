/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AffineCombNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.DecisionTree
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomainNative

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Oblivious TFHE Decision Trees and Forests

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the oblivious
arbitrary-shape binary decision trees and weighted tree ensembles in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/DecisionTree.lean`, reusing `pbsResidues`,
`pbsResidues_q_zero`, `sampleExtractResidues`, `encLWECtResidues`, `encBKResidues`, and
`encLWEKSKResidues` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`,
`pbs_zero_lut_eq` from `CslibFrontier/Crypto/Computational/RLWE/TFHE.lean`,
`circuitBootstrapResidues` and `encCircuitBootKeyResidues` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomainNative.lean`,
`lweAffineCombResidues` from `CslibFrontier/Crypto/Computational/RLWE/TFHE/AffineCombNative.lean`,
and `rgswCMuxResidues`, `ctAddResidues_bounds`, `encCtResidues`, and
`encCtResidues_length_le_of_bounds` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` (background:
[ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017], [GentrySahaiWaters2013]):

1. **Named records and postorder projections** (`DecisionTreeStep`, `encDecisionTreeStep`,
   `thresholdTreeSteps`, `DecisionForestResidues`, `encDecisionForestResidues`,
   `decisionForestResidues`): serializes arbitrary-shape `ThresholdTree` instances as postorder
   `List DecisionTreeStep` programs and weighted ensembles as `DecisionForestResidues` records via
   `enc_structure`.
2. **Homomorphic threshold comparison** (`lweThresholdCmpResidues`, `lweThresholdCmpResidues_eq`,
   `computableInPolyTime_lweThresholdCmpResidues`): shifts the encrypted feature by
   `⌊q / (4 * M)⌋ - thresh * ⌊q / (2 * M)⌋` modulo `q` and applies `pbsResidues` with the constant
   quarter-modulus LUT `List.replicate d (q / 4)`.
3. **Linear postorder tree evaluators** (`tfheDecisionTreeResidues`, `tfheDecisionTreeLWEResidues`,
   and their `*_eq` and PPT theorems): folds a bounded-stack postorder step over the instruction
   list, short-circuiting on `d = 0 || q / P_out % q = 0` and on `b_out = 0`.
4. **Weighted random forest evaluator** (`tfheDecisionForestResidues`,
   `tfheDecisionForestResidues_eq`, `computableInPolyTime_tfheDecisionForestResidues`): zips
   `forest.trees` with `forest.weights`, skips trees with `w % q = 0`, evaluates remaining trees
   via `tfheDecisionTreeLWEResidues`, and delegates aggregation to `lweAffineCombResidues`.

## Scope

Reuses existing TFHE and RLWE residue encodings and introduces `encDecisionTreeStep` and
`encDecisionForestResidues` via `enc_structure`. Only `d` (on all four evaluators) and `ℓ_out` (on
the tree and forest evaluators, required by `circuitBootstrapResidues`) use unary `encUnary`; `q`,
`M`, `P_out`, `b_br`, `b_ks`, `b_pf`, `b_out`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, thresholds, leaves, weights,
bias, keys, and ciphertexts are binary. Exact equivalences state tight zero-collapse guards:
`lweThresholdCmpResidues_eq` is unconditional (including `q = 0` and `M = 0`); the tree theorems
guard `Odd q` on `t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 →`,
and the forest theorem guards `Odd q` on
`(∃ k, (F.weights k : ZMod q) ≠ 0 ∧ (F.trees k).depth ≠ 0) → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 →
b_pf ≠ 0 → q / P_out % q ≠ 0 →`. Noise bounds and security reductions reside in separate modules.

No `CslibFrontierResults/` entry is claimed directly here; downstream phase pipelines in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/ApplicationsEndToEndNative.lean` are registered via
`tfhe-applications-end-to-end-native` (`CslibFrontierResults.Entries.TFHEApplicationsNative`).

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.DecisionTreeStep`, `Cslib.Crypto.RLWE.TFHE.encDecisionTreeStep`,
  `Cslib.Crypto.RLWE.TFHE.thresholdTreeSteps`: postorder decision-tree step record, its
  `enc_structure` binary encoding, and tree serializer.
* `Cslib.Crypto.RLWE.TFHE.DecisionForestResidues`,
  `Cslib.Crypto.RLWE.TFHE.encDecisionForestResidues`,
  `Cslib.Crypto.RLWE.TFHE.decisionForestResidues`: native weighted-forest record, its
  `enc_structure` binary encoding, and forest serializer.
* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmpResidues`: native half-bin-shifted `pbsResidues`
  threshold comparison.
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeLWEResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestResidues`: native postorder RLWE/LWE decision-tree and
  weighted-forest evaluators.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweThresholdCmpResidues_eq`: unconditional semantic equivalence with
  `lweThresholdCmp` (including `q = 0` and `M = 0`).
* `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreeLWEResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestResidues_eq`: exact semantic equivalences under tight
  zero-collapse and `Odd q` guards.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweThresholdCmpResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDecisionTreeResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDecisionTreeLWEResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDecisionForestResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances
  in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Postorder Tree and Forest Records -/

/-- One instruction of a postorder serialized `ThresholdTree`: either push a scaled leaf payload
(`isLeaf = true`) or pop two child ciphertexts and select by feature threshold (`isLeaf = false`).
-/
@[ext] structure DecisionTreeStep where
  /-- `true` for a leaf push, `false` for an internal threshold-comparison node. -/
  isLeaf : Bool
  /-- Integer leaf value (ignored when `isLeaf = false`). -/
  leafVal : ℤ
  /-- Queried feature index (ignored when `isLeaf = true`). -/
  feat : ℕ
  /-- Integer comparison threshold (ignored when `isLeaf = true`). -/
  thresh : ℤ
  deriving DecidableEq

/-- Binary encoding of `DecisionTreeStep` via `enc_structure`. -/
enc_structure encDecisionTreeStep : DecisionTreeStep where
  isLeaf : encBool, leafVal : encIntBin, feat : encNat, thresh : encIntBin

/-- Postorder serialization of a `ThresholdTree` into `List DecisionTreeStep`. -/
@[expose] def thresholdTreeSteps {numFeat : ℕ} : ThresholdTree numFeat → List DecisionTreeStep
  | .leaf val => [⟨true, val, 0, 0⟩]
  | .node query left right =>
      thresholdTreeSteps left ++ thresholdTreeSteps right ++
        [⟨false, 0, query.feat.val, query.thresh⟩]

/-- Native residue-list representation of a weighted `DecisionForest`. -/
@[ext] structure DecisionForestResidues where
  /-- Postorder-serialized decision trees in the ensemble. -/
  trees : List (List DecisionTreeStep)
  /-- Integer weight applied to each tree (paired with `trees` via `List.zip`). -/
  weights : List ℤ
  /-- Additive integer bias term. -/
  bias : ℤ
  deriving DecidableEq

/-- Binary encoding of `DecisionForestResidues` via `enc_structure`. -/
enc_structure encDecisionForestResidues : DecisionForestResidues where
  trees : (encList (encList encDecisionTreeStep)), weights : (encList encIntBin), bias : encIntBin

/-- Canonical postorder serialization of a `DecisionForest` into `DecisionForestResidues`. -/
@[expose] def decisionForestResidues {numFeat numTrees : ℕ}
    (F : DecisionForest numFeat numTrees) : DecisionForestResidues where
  trees := List.ofFn fun k => thresholdTreeSteps (F.trees k)
  weights := List.ofFn F.weights
  bias := F.bias

/-! ### 2. Native Threshold Comparison, Tree, and Forest Evaluators -/

/-- Native half-bin-shifted `pbsResidues` threshold comparison realizing `TFHE.lweThresholdCmp` with
the quarter-modulus LUT `List.replicate d (q / 4)`. -/
@[expose] def lweThresholdCmpResidues (d q M b_br b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (thresh : ℤ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let shift : ℤ := ((q / (4 * M) : ℕ) : ℤ) - thresh * ((q / (2 * M) : ℕ) : ℤ)
  let body := ((((ct.2 : ℤ) + shift) % (q : ℤ)).toNat)
  pbsResidues d q b_br b_ks ℓ_br ℓ_ks bk ksk (List.replicate d (q / 4)) (ct.1, body)

/-- Native postorder RLWE decision-tree evaluator realizing `TFHE.tfheDecisionTree`. Short-circuits
to `(List.replicate d 0, List.replicate d 0)` when `d = 0` or `q / P_out % q = 0`, and skips
threshold comparison and circuit bootstrapping when `b_out = 0`. -/
@[expose] def tfheDecisionTreeResidues (d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (steps : List DecisionTreeStep)
    (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  (steps.foldl (fun st step =>
    if d = 0 || q / P_out % q = 0 then []
    else if step.isLeaf then
      (List.replicate d 0,
        ((step.leafVal * ((q / P_out : ℕ) : ℤ)) % (q : ℤ)).toNat :: List.replicate (d - 1) 0) :: st
    else match st with
      | ctR :: ctL :: rest =>
        if b_out = 0 then ctL :: rest
        else
          let ctBit := lweThresholdCmpResidues d q M b_br b_ks ℓ_br ℓ_ks cbk.1 ksk step.thresh
            (cts.getD step.feat ([], 0))
          let sel := circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk ctBit
          rgswCMuxResidues d q b_out ℓ_out sel ctL ctR :: rest
      | _ => st) []).getD 0 zero

/-- Native sample-extracted LWE decision-tree evaluator realizing `TFHE.tfheDecisionTreeLWE`. -/
@[expose] def tfheDecisionTreeLWEResidues
    (d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (steps : List DecisionTreeStep)
    (cts : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  sampleExtractResidues d q (tfheDecisionTreeResidues d q M P_out b_br b_ks b_pf b_out
    ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk steps cts)

/-- Native weighted random-forest evaluator realizing `TFHE.tfheDecisionForest`. Short-circuits
to `(List.replicate d 0, 0)` when `d = 0` or `q / P_out % q = 0`, skips trees whose weight vanishes
modulo `q`, and delegates aggregation to `lweAffineCombResidues`. -/
@[expose] def tfheDecisionForestResidues
    (d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (forest : DecisionForestResidues)
    (cts : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  if d = 0 || q / P_out % q = 0 then (List.replicate d 0, 0)
  else
    let lweCts := (forest.trees.zip forest.weights).map fun p =>
      if p.2 % (q : ℤ) = 0 then (List.replicate d 0, 0)
      else tfheDecisionTreeLWEResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk p.1 cts
    lweAffineCombResidues d q P_out forest.weights forest.bias lweCts

-- Mirrors the inlined step inside `@[expose] def tfheDecisionTreeResidues` for proof reuse.
private def dtStep (d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (cts : List (List ℕ × ℕ))
    (st : List (List ℕ × List ℕ)) (step : DecisionTreeStep) : List (List ℕ × List ℕ) :=
  if d = 0 || q / P_out % q = 0 then []
  else if step.isLeaf then
    (List.replicate d 0,
      ((step.leafVal * ((q / P_out : ℕ) : ℤ)) % (q : ℤ)).toNat :: List.replicate (d - 1) 0) :: st
  else match st with
    | ctR :: ctL :: rest =>
      if b_out = 0 then ctL :: rest
      else
        let ctBit := lweThresholdCmpResidues d q M b_br b_ks ℓ_br ℓ_ks cbk.1 ksk step.thresh
          (cts.getD step.feat ([], 0))
        let sel := circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk ctBit
        rgswCMuxResidues d q b_out ℓ_out sel ctL ctR :: rest
    | _ => st

/-! ### 3. Exact Semantic Equivalences -/

/-- Unconditional agreement between `lweThresholdCmpResidues` and `TFHE.lweThresholdCmp` on
canonical residue pairs (including `q = 0` and `M = 0`). -/
theorem lweThresholdCmpResidues_eq {d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (M b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (thresh : ℤ) (ct : LWECiphertext n q) :
    lweThresholdCmpResidues d q M b_br b_ks ℓ_br ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        thresh (lweCtResidues ct) =
      lweCtResidues (lweThresholdCmp M b_br b_ks bk ksk thresh ct) := by
  cases q with
  | zero =>
    have hlut0 : constSignLUT d 0 (0 / 4 : ℕ) = fun _ => 0 :=
      funext fun _ => by simp [constSignLUT]
    simp only [lweThresholdCmpResidues, pbsResidues_q_zero, lweCtResidues, polyResidues,
      List.length_ofFn, lweThresholdCmp, materializeLWECt_eq, hlut0, pbs_zero_lut_eq,
      Pi.zero_apply, ZMod.val_zero, List.ofFn_const]
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    have htv : List.replicate d ((q' + 1) / 4) =
        polyResidues (testPoly (constSignLUT d (q' + 1) ((q' + 1) / 4 : ℕ))).coeffs :=
      List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
        have hid : i < d := by simpa using hi
        simp [polyResidues, coeffs_testPoly, constSignLUT, ZMod.val_natCast,
          Nat.mod_eq_of_lt (show i < 2 * d by omega),
          Nat.mod_eq_of_lt (show (q' + 1) / 4 < q' + 1 by omega), hid]
    have hct : ((lweCtResidues ct).1,
        ((((lweCtResidues ct).2 : ℤ) +
          ((((q' + 1) / (4 * M) : ℕ) : ℤ) - thresh * (((q' + 1) / (2 * M) : ℕ) : ℤ))) %
          ((q' + 1 : ℕ) : ℤ)).toNat) =
        lweCtResidues ⟨ct.mask, ct.body +
          ((((q' + 1) / (4 * M) : ℕ) : ZMod (q' + 1)) -
            ((thresh * ((q' + 1) / (2 * M) : ℕ) : ℤ) : ZMod (q' + 1)))⟩ :=
      Prod.ext rfl <| by
        simp only [lweCtResidues, ZMod.toNat_emod_eq_val, Int.cast_add, Int.cast_sub,
          Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [lweThresholdCmpResidues]
    dsimp only
    rw [htv, hct, pbsResidues_eq, lweThresholdCmp, materializeLWECt_eq]

private theorem tfheDecisionTree_eq_zero {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (hqp : q / P_out % q = 0)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (t : ThresholdTree numFeat) (cts : Vector (LWECiphertext n q) numFeat) :
    tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts = 0 := by
  have hz : (((q : ℤ) / (P_out : ℤ) : ℤ) : ZMod q) = 0 := by
    rw [← Int.natCast_ediv, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hqp
  induction t with
  | leaf val =>
    ext i
    · simp [tfheDecisionTree]
    · simp [tfheDecisionTree, hz]
  | node _ _ _ ihL ihR =>
    simp only [tfheDecisionTree, ihL, ihR, materializeCiphertext_eq]
    ext i <;> simp [rgswCMux_eq, rgswExternalProduct_eq]

private theorem decisionTreeFold_eq {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (hqp : q / P_out % q ≠ 0)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) (t : ThresholdTree numFeat)
    (hodd : t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (st : List (List ℕ × List ℕ)) :
    (thresholdTreeSteps t).foldl
      (dtStep d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val])) st =
      ctResidues (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts) :: st := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => hqp (by simp [h])
  have : NeZero q := ⟨hq.ne'⟩
  have hguard : (d = 0 || q / P_out % q = 0) = false := by simp [NeZero.ne d, hqp]
  induction t generalizing st with
  | leaf val =>
    have hbody : ((val * ((q / P_out : ℕ) : ℤ)) % (q : ℤ)).toNat :: List.replicate (d - 1) 0 =
        polyResidues ((((val * (q / P_out : ℕ) : ℤ) : ZMod q) • (1 : Negacyclic (ZMod q) d))).coeffs
        := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
      refine List.ext_getElem (by simp [polyResidues]) fun i _ _ => ?_
      cases i <;> simp [polyResidues, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
        ZMod.toNat_emod_eq_val]
    have hzero : polyResidues (Negacyclic.coeffs (0 : Negacyclic (ZMod q) d)) =
        List.replicate d 0 := polyResidues_zero
    simp only [thresholdTreeSteps, List.foldl_cons, List.foldl_nil, dtStep, hguard,
      Bool.false_eq_true, ↓reduceIte, tfheDecisionTree, ctResidues, hzero, hbody]
  | node query left right ihL ihR =>
    have hodd' (hl : ℓ_out ≠ 0) (hb : b_out ≠ 0) (hlp : ℓ_pf ≠ 0) (hbp : b_pf ≠ 0) :=
      hodd (by simp [Cslib.DecisionTree.depth]) hl hb hlp hbp
    have hget : (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]).getD
        query.feat.val ([], 0) = lweCtResidues cts[query.feat.val] :=
      List.getD_ofFn_of_lt _ query.feat.isLt ([], 0)
    rw [thresholdTreeSteps, List.foldl_append, List.foldl_append,
      ihL (fun _ => hodd'), ihR (fun _ => hodd'), List.foldl_cons, List.foldl_nil]
    simp only [dtStep, hguard, Bool.false_eq_true, ↓reduceIte, tfheDecisionTree,
      materializeCiphertext_eq]
    by_cases hbo : b_out = 0
    · subst hbo
      have hrg : rgswCMux 0 ℓ_out
          (circuitBootstrap b_br b_pf 0 ℓ_out cbk
            (lweThresholdCmp M b_br b_ks cbk.bk ksk query.thresh cts[query.feat.val]))
          (tfheDecisionTree M P_out b_br b_ks b_pf 0 ℓ_out cbk ksk left cts)
          (tfheDecisionTree M P_out b_br b_ks b_pf 0 ℓ_out cbk ksk right cts) =
          tfheDecisionTree M P_out b_br b_ks b_pf 0 ℓ_out cbk ksk left cts := by
        ext i <;> simp [rgswCMux_eq, rgswExternalProduct_eq, show ∀ (a : Negacyclic (ZMod q) d) j,
          polyDecomp 0 ℓ_out a j = 0 from fun _ _ =>
            Negacyclic.ext (funext fun _ => by simp [polyDecomp])]
      simp [hrg]
    · simp only [hbo, ↓reduceIte, hget]
      rw [show (circuitBootKeyResidues cbk).1 = bkResidues cbk.bk from rfl,
        lweThresholdCmpResidues_eq,
        circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out
          (fun hl hlp hbp => hodd' hl hbo hlp hbp), rgswCMuxResidues_eq]

/-- `tfheDecisionTreeResidues` agrees with `TFHE.tfheDecisionTree` on canonical residue lists
whenever `t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q`. -/
theorem tfheDecisionTreeResidues_eq {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (t : ThresholdTree numFeat)
    (hq : t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) :
    tfheDecisionTreeResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (thresholdTreeSteps t)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) =
      ctResidues (tfheDecisionTree M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts) := by
  by_cases hqp : q / P_out % q = 0
  · have hnil : ∀ xs : List DecisionTreeStep,
        xs.foldl (dtStep d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val])) [] = [] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ xs ih =>
        simpa only [List.foldl_cons, dtStep, hqp, decide_true, Bool.or_true, ↓reduceIte] using ih
    rw [show tfheDecisionTreeResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (thresholdTreeSteps t)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) =
        ((thresholdTreeSteps t).foldl (dtStep d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val])) []).getD 0
          (List.replicate d 0, List.replicate d 0) from rfl, hnil]
    simp [tfheDecisionTree_eq_zero _ _ _ _ _ _ _ hqp, ctResidues_zero]
  · rw [show tfheDecisionTreeResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (thresholdTreeSteps t)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) =
        ((thresholdTreeSteps t).foldl (dtStep d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
          (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val])) []).getD 0
          (List.replicate d 0, List.replicate d 0) from rfl,
      decisionTreeFold_eq M P_out b_br b_ks b_pf b_out ℓ_out hqp cbk ksk cts t
        (fun hd hl hb hlp hbp => hq hd hl hb hlp hbp hqp) []]
    rfl

/-- `tfheDecisionTreeLWEResidues` agrees with `TFHE.tfheDecisionTreeLWE` on canonical residue lists
whenever `t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q`. -/
theorem tfheDecisionTreeLWEResidues_eq {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (t : ThresholdTree numFeat)
    (hq : t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) :
    tfheDecisionTreeLWEResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (thresholdTreeSteps t)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) =
      lweCtResidues (tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts) := by
  rw [tfheDecisionTreeLWEResidues, tfheDecisionTreeResidues_eq M P_out b_br b_ks b_pf b_out ℓ_out
    t hq cbk ksk cts]
  cases q with
  | zero =>
    rw [tfheDecisionTreeLWE, tfheDecisionTree_eq_zero M P_out b_br b_ks b_pf b_out ℓ_out (by simp),
      ctResidues_zero]
    have hse0 : sampleExtract (0 : Ciphertext d 0) = ⟨0, 0⟩ := by
      ext i <;> simp [sampleExtract_mask, sampleExtract_body]
    rw [hse0]
    exact Prod.ext
      (List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues, lweCtResidues,
        polyResidues]) fun _ _ _ => by
          simp [sampleExtractResidues, sampleExtractAtResidues, lweCtResidues, polyResidues,
            NeZero.pos d])
      (by simp [sampleExtractResidues, sampleExtractAtResidues, lweCtResidues, NeZero.pos d])
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    exact sampleExtractResidues_eq _

/-- `tfheDecisionForestResidues` agrees with `TFHE.tfheDecisionForest` on canonical residue lists
whenever `(∃ k, (F.weights k : ZMod q) ≠ 0 ∧ (F.trees k).depth ≠ 0) → ℓ_out ≠ 0 → b_out ≠ 0 →
ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q`. -/
theorem tfheDecisionForestResidues_eq {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (F : DecisionForest numFeat numTrees)
    (hq : (∃ k : Fin numTrees, (F.weights k : ZMod q) ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) :
    tfheDecisionForestResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (decisionForestResidues F)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) =
      lweCtResidues (tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts) := by
  by_cases hqp : q / P_out % q = 0
  · have hz : (((q : ℤ) / (P_out : ℤ) : ℤ) : ZMod q) = 0 := by
      rw [← Int.natCast_ediv, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hqp
    have htree0 (k : Fin numTrees) :
        tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk (F.trees k) cts =
          ⟨0, 0⟩ := by
      rw [tfheDecisionTreeLWE, tfheDecisionTree_eq_zero _ _ _ _ _ _ _ hqp]
      ext i <;> simp [sampleExtract_mask, sampleExtract_body]
    have hf0 :
        tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts = ⟨0, 0⟩ := by
      ext i
      · simp [tfheDecisionForest, lweAffineComb_eq_add_lweLinComb, lweLinComb, htree0]
      · simp [tfheDecisionForest, lweAffineComb_eq_add_lweLinComb, lweLinComb, htree0, hz]
    rw [tfheDecisionForestResidues, ite_eq_left (by simp [hqp]), hf0]
    simp [lweCtResidues, polyResidues, List.ofFn_const]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero fun h => hqp (by simp [h])
    let cList : List (List ℕ × ℕ) := List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]
    let fSpec (k : Fin numTrees) : LWECiphertext d q :=
      if (F.weights k : ZMod q) = 0 then ⟨0, 0⟩
      else tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk (F.trees k) cts
    have hmod_iff (w : ℤ) : w % (q : ℤ) = 0 ↔ (w : ZMod q) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    have hmap : ((decisionForestResidues F).trees.zip (decisionForestResidues F).weights).map
        (fun p => if p.2 % (q : ℤ) = 0 then (List.replicate d 0, 0)
          else tfheDecisionTreeLWEResidues d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) (lweKSKResidues ksk) p.1 cList) =
        List.ofFn fun k => lweCtResidues (fSpec k) := by
      rw [decisionForestResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
      refine congrArg List.ofFn <| funext fun k => ?_
      dsimp only [Function.comp_apply, fSpec]
      by_cases hw : (F.weights k : ZMod q) = 0
      · simp [(hmod_iff (F.weights k)).mpr hw, hw, lweCtResidues, polyResidues, List.ofFn_const]
      · simp only [mt (hmod_iff (F.weights k)).mp hw, hw, ↓reduceIte]
        exact tfheDecisionTreeLWEResidues_eq M P_out b_br b_ks b_pf b_out ℓ_out (F.trees k)
          (fun hd => hq ⟨k, hw, hd⟩) cbk ksk cts
    have hspec : lweAffineComb P_out F.weights F.bias fSpec =
        tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts := by
      ext i
      · simp only [tfheDecisionForest, lweAffineComb_eq_add_lweLinComb, lweLinComb, fSpec,
          Finset.sum_apply, Pi.smul_apply]
        congr 1
        funext k
        by_cases hw : (F.weights k : ZMod q) = 0 <;> simp [hw]
      · simp only [tfheDecisionForest, lweAffineComb_eq_add_lweLinComb, lweLinComb, fSpec]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by
          by_cases hw : (F.weights k : ZMod q) = 0 <;> simp [hw]
    rw [tfheDecisionForestResidues, ite_eq_right (by simp [NeZero.ne d, hqp]), hmap,
      decisionForestResidues]
    exact (lweAffineCombResidues_eq P_out F.weights F.bias fSpec (fun _ => hqpos)).trans
      (congrArg lweCtResidues hspec)

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `lweThresholdCmpResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `M`, `b_br`, `b_ks`, `ℓ_br`, `ℓ_ks`, `bk`, `ksk`, `thresh`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_lweThresholdCmpResidues {α : Type} {enc : α ↪ List Bool}
    {d q M b_br b_ks ℓ_br ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {thresh : α → ℤ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat) (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hthr : ComputableInPolyTime thresh enc encIntBin)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => lweThresholdCmpResidues (d x) (q x) (M x) (b_br x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (bk x) (ksk x) (thresh x) (ct x))
      enc encLWECtResidues := by
  unfold lweThresholdCmpResidues
  realize_ppt

open ComputableInPolyTime in
private theorem computableInPolyTime_dtStep {α : Type} {enc : α ↪ List Bool}
    {d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × DecisionTreeStep =>
      dtStep (d p.1.1) (q p.1.1) (M p.1.1) (P_out p.1.1) (b_br p.1.1) (b_ks p.1.1)
        (b_pf p.1.1) (b_out p.1.1) (ℓ_br p.1.1) (ℓ_ks p.1.1) (ℓ_pf p.1.1) (ℓ_out p.1.1)
        (cbk p.1.1) (ksk p.1.1) (cts p.1.1) p.1.2 p.2)
      (encProd (encProd enc (encList encCtResidues)) encDecisionTreeStep)
      (encList encCtResidues) := by
  let encL := encList encCtResidues
  let encS := encProd (encProd enc encL) encDecisionTreeStep
  let pfx := (fst enc encL).comp (fst (encProd enc encL) encDecisionTreeStep)
  let hst := (snd enc encL).comp (fst (encProd enc encL) encDecisionTreeStep)
  have hctR := listHeadDWithInput hst (const (([], []) : List ℕ × List ℕ))
  have hrest1 := (listTail encCtResidues).comp hst
  have hctL := listHeadDWithInput hrest1 (const (([], []) : List ℕ × List ℕ))
  have hrest := (listTail encCtResidues).comp hrest1
  have hfeat := listGetD_binary (encA := encLWECtResidues) ([], 0) (hcts.comp pfx)
    (by realize_ppt : ComputableInPolyTime (fun p => p.2.feat) encS encNat)
  have hcmux : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × DecisionTreeStep =>
      rgswCMuxResidues (d p.1.1) (q p.1.1) (b_out p.1.1) (ℓ_out p.1.1)
        (circuitBootstrapResidues (d p.1.1) (q p.1.1) (b_br p.1.1) (b_pf p.1.1) (b_out p.1.1)
          (ℓ_br p.1.1) (ℓ_pf p.1.1) (ℓ_out p.1.1) (cbk p.1.1)
          (lweThresholdCmpResidues (d p.1.1) (q p.1.1) (M p.1.1) (b_br p.1.1) (b_ks p.1.1)
            (ℓ_br p.1.1) (ℓ_ks p.1.1) (cbk p.1.1).1 (ksk p.1.1) p.2.thresh
            ((cts p.1.1).getD p.2.feat ([], 0))))
        (p.1.2.tail.headD ([], [])) (p.1.2.headD ([], []))) encS encCtResidues := by realize_ppt
  have hnode := (by realize_ppt : ComputableInPolyTime (fun p => decide (2 ≤ p.1.2.length))
      encS encBool).ite' ((cons encCtResidues).comp (((by realize_ppt : ComputableInPolyTime
        (fun p => decide (b_out p.1.1 = 0)) encS encBool).ite' hctL hcmux).prod hrest)) hst
  have hleaf : ComputableInPolyTime (fun p : (α × List (List ℕ × List ℕ)) × DecisionTreeStep =>
      (List.replicate (d p.1.1) 0,
        ((p.2.leafVal * ((q p.1.1 / P_out p.1.1 : ℕ) : ℤ)) % (q p.1.1 : ℤ)).toNat ::
          List.replicate (d p.1.1 - 1) 0) :: p.1.2) encS encL := by realize_ppt
  exact ((by realize_ppt : ComputableInPolyTime (fun p => decide (d p.1.1 = 0) ||
      decide (q p.1.1 / P_out p.1.1 % q p.1.1 = 0)) encS encBool).ite' (const [])
    ((by realize_ppt : ComputableInPolyTime (fun p => p.2.isLeaf) encS encBool).ite'
      hleaf hnode)).of_enc_eq fun p => congrArg encL <| by
    rcases p with ⟨⟨x, st⟩, s⟩
    by_cases h1 : d x = 0 ∨ q x / P_out x % q x = 0
    · rcases h1 with h1 | h1 <;> simp [dtStep, h1]
    · rcases st with _ | ⟨ctR, _ | ⟨ctL, rest⟩⟩ <;>
        by_cases h2 : s.isLeaf = true <;> by_cases h4 : b_out x = 0 <;>
        simp [dtStep, (not_or.mp h1).1, (not_or.mp h1).2, h2, h4, Function.comp_apply]

private theorem dtStep_inv
    (d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (cts : List (List ℕ × ℕ))
    (pre : List DecisionTreeStep) (st : List (List ℕ × List ℕ)) (step : DecisionTreeStep)
    (h : st.length ≤ pre.length ∧ (d = 0 ∨ q / P_out % q = 0 → st = []) ∧
      (d ≠ 0 → 0 < q → ∀ c ∈ st, c.1.length ≤ d ∧ c.2.length ≤ d ∧
        (∀ v ∈ c.1, v < q) ∧ (∀ v ∈ c.2, v < q))) :
    let st' := dtStep d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
      cbk ksk cts st step
    st'.length ≤ (pre ++ [step]).length ∧ (d = 0 ∨ q / P_out % q = 0 → st' = []) ∧
      (d ≠ 0 → 0 < q → ∀ c ∈ st', c.1.length ≤ d ∧ c.2.length ≤ d ∧
        (∀ v ∈ c.1, v < q) ∧ (∀ v ∈ c.2, v < q)) := by
  obtain ⟨hl, _, hbd⟩ := h
  unfold dtStep
  by_cases hg : d = 0 ∨ q / P_out % q = 0
  · rcases hg with h0 | h0 <;> simp [h0]
  have hgf : (d = 0 || q / P_out % q = 0) = false := by simp [(not_or.mp hg).1, (not_or.mp hg).2]
  simp only [hgf, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
  refine ⟨by cases step.isLeaf <;> rcases st with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> split_ifs <;>
      simp only [List.length_cons, List.length_nil] at hl ⊢ <;> omega,
    fun h0 => absurd h0 hg, fun hd0 hq0 c hc => ?_⟩
  cases hlf : step.isLeaf <;> simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hc
  · rcases st with _ | ⟨ctR, _ | ⟨ctL, rest⟩⟩
    · exact hbd hd0 hq0 c hc
    · exact hbd hd0 hq0 c hc
    · split_ifs at hc <;> rcases List.mem_cons.mp hc with rfl | h1
      · exact hbd hd0 hq0 _ (by simp)
      · exact hbd hd0 hq0 _ (by simp [h1])
      · exact ctAddResidues_bounds d q (fun _ => hq0.ne') ctL _
          ⟨(hbd hd0 hq0 ctL (by simp)).1, (hbd hd0 hq0 ctL (by simp)).2.1⟩
      · exact hbd hd0 hq0 _ (by simp [h1])
  · rcases List.mem_cons.mp hc with rfl | h1
    · refine ⟨by simp, ?_, fun _ hv => by simp [List.eq_of_mem_replicate hv, hq0],
        fun _ hv => (List.mem_cons.mp hv).elim (fun h1 => h1 ▸ (Int.toNat_lt
          (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq0.ne'))).mpr
          (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq0)))
          (fun h1 => by simp [List.eq_of_mem_replicate h1, hq0])⟩
      rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
    · exact hbd hd0 hq0 c h1

/-- `tfheDecisionTreeResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out` and
all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheDecisionTreeResidues {α : Type} {enc : α ↪ List Bool}
    {d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {steps : α → List DecisionTreeStep} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hsteps : ComputableInPolyTime steps enc (encList encDecisionTreeStep))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheDecisionTreeResidues (d x) (q x) (M x) (P_out x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (steps x) (cts x))
      enc encCtResidues := by
  have hdn : PolyBounded (fun x => (enc x).length) d := by
    simpa [encUnary_apply] using hd.polyBounded_length
  have hqm := hq.polyBounded_length
  have hsn := hsteps.polyBounded_length.mono fun x => length_le_length_encList _ (steps x)
  have hfold := (ComputableInPolyTime.foldlWith_spec (encA := encDecisionTreeStep)
    (encB := encList encCtResidues) ComputableInPolyTime.id' hsteps (ComputableInPolyTime.const [])
    (computableInPolyTime_dtStep hd hq hM hP hb_br hb_ks hb_pf hb_out
      hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hcts)
    (fun x pre st => st.length ≤ pre.length ∧ (d x = 0 ∨ q x / P_out x % q x = 0 → st = []) ∧
      (d x ≠ 0 → 0 < q x → ∀ c ∈ st, c.1.length ≤ d x ∧ c.2.length ≤ d x ∧
        (∀ v ∈ c.1, v < q x) ∧ (∀ v ∈ c.2, v < q x)))
    (fun _ => ⟨le_rfl, fun _ => rfl, fun _ _ _ hc => nomatch hc⟩)
    (fun x pre st step _ h => dtStep_inv (d x) (q x) (M x) (P_out x) (b_br x) (b_ks x)
      (b_pf x) (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (cts x)
      pre st step h)
    (size := fun x => (steps x).length * (2 * (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) +
      1)) (by growth_poly) (fun x _ st hpre ⟨hl, hnil, hbd⟩ => by
      by_cases hg : d x = 0 ∨ q x / P_out x % q x = 0
      · simp [hnil hg]
      · exact length_encList_le_mul encCtResidues (hl.trans hpre.length_le) fun c hc =>
          encCtResidues_length_le_of_bounds (d x) (q x) c (hbd (not_or.mp hg).1
            (Nat.pos_of_ne_zero fun h => (not_or.mp hg).2 (by simp [h])) c hc))).1
  exact ComputableInPolyTime.listGetD_dyn hfold (ComputableInPolyTime.const 0) (by realize_ppt)

/-- `tfheDecisionTreeLWEResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out`
and all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheDecisionTreeLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {steps : α → List DecisionTreeStep} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hsteps : ComputableInPolyTime steps enc (encList encDecisionTreeStep))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheDecisionTreeLWEResidues (d x) (q x) (M x) (P_out x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (steps x) (cts x))
      enc encLWECtResidues :=
  computableInPolyTime_sampleExtractResidues hd hq
    (computableInPolyTime_tfheDecisionTreeResidues hd hq hM hP hb_br hb_ks hb_pf hb_out
      hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hsteps hcts)

/-- `tfheDecisionForestResidues` is computable in uniform polynomial time with unary `d`, `ℓ_out`
and all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheDecisionForestResidues {α : Type} {enc : α ↪ List Bool}
    {d q M P_out b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {forest : α → DecisionForestResidues} {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat) (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat) (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat) (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hforest : ComputableInPolyTime forest enc encDecisionForestResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheDecisionForestResidues (d x) (q x) (M x) (P_out x) (b_br x) (b_ks x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (forest x) (cts x))
      enc encLWECtResidues := by
  let encP := encProd (encList encDecisionTreeStep) encIntBin
  let fstA := ComputableInPolyTime.fst enc encP
  let sndP := ComputableInPolyTime.snd enc encP
  have hzeroL : ComputableInPolyTime (fun p : α × (List DecisionTreeStep × ℤ) =>
      (List.replicate (d p.1) 0, (0 : ℕ))) (encProd enc encP) encLWECtResidues := by realize_ppt
  have htree := computableInPolyTime_tfheDecisionTreeLWEResidues (hd.comp fstA) (hq.comp fstA)
    (hM.comp fstA) (hP.comp fstA) (hb_br.comp fstA) (hb_ks.comp fstA) (hb_pf.comp fstA)
    (hb_out.comp fstA) (hℓ_br.comp fstA) (hℓ_ks.comp fstA) (hℓ_pf.comp fstA) (hℓ_out.comp fstA)
    (hcbk.comp fstA) (hksk.comp fstA)
    ((ComputableInPolyTime.fst _ _).comp sndP) (hcts.comp fstA)
  have hbody := (show ComputableInPolyTime (fun p : α × (List DecisionTreeStep × ℤ) =>
      decide (p.2.2 % (q p.1 : ℤ) = 0)) (encProd enc encP) encBool by realize_ppt).ite' hzeroL htree
  have hzip : ComputableInPolyTime (fun x => (forest x).trees.zip (forest x).weights)
      enc (encList encP) := by realize_ppt
  have _ := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hzip
  unfold tfheDecisionForestResidues
  realize_ppt

/-! ### 5. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def dtNatPoly (a b c d : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, d]

private def dtNatCBK : CircuitBootKey 1 4 17 1 1 :=
  let a := dtNatPoly 1 2 0 1
  let b := dtNatPoly 3 0 1 2
  { bk := ![⟨![⟨a, b⟩], ![⟨b, a⟩]⟩]
    pfksMask := ⟨![⟨![⟨a, b⟩]⟩, ⟨![⟨b, b⟩]⟩, ⟨![⟨a, a⟩]⟩, ⟨![⟨b, a⟩]⟩], ⟨![⟨b, a⟩]⟩⟩
    pfksBody := ⟨![⟨![⟨b, a⟩]⟩, ⟨![⟨a, a⟩]⟩, ⟨![⟨a, b⟩]⟩, ⟨![⟨b, b⟩]⟩], ⟨![⟨a, b⟩]⟩⟩ }

private def dtNatKSK : LWEKeySwitchKey 4 1 17 1 :=
  ⟨![![⟨![1], 2⟩], ![⟨![3], 4⟩], ![⟨![2], 1⟩], ![⟨![0], 3⟩]]⟩

private def dtNatCts : Vector (LWECiphertext 1 17) 1 := ⟨#[⟨![3], 5⟩], rfl⟩
private def dtNatTree1 : ThresholdTree 1 := .node ⟨0, 1⟩ (.leaf 1) (.leaf 2)
private def dtNatTree2 : ThresholdTree 1 := .node ⟨0, 2⟩ (.leaf (-1)) (.leaf 3)

-- Witness 1: Active depth-1 tree and 2-tree forest (`d = 4, n = 1, q = 17, M = 4, P_out = 4,
-- b_* = 3, ℓ_* = 1`) with nonzero keys/masks/weights/bias, pinning exact computed residue outputs
-- and linking to `*_eq`.
private example :
    let cbkR := circuitBootKeyResidues dtNatCBK
    let kskR := lweKSKResidues dtNatKSK
    let ctsR := List.ofFn fun f : Fin 1 => lweCtResidues dtNatCts[f.val]
    let F : DecisionForest 1 2 := ⟨![dtNatTree1, dtNatTree2], ![2, -1], 1⟩
    lweThresholdCmpResidues 4 17 4 3 3 1 1 cbkR.1 kskR 1 ([3], 5) = ([0], 4) ∧
    lweThresholdCmpResidues 4 17 4 3 3 1 1 cbkR.1 kskR 1 ([3], 5) =
      lweCtResidues (lweThresholdCmp 4 3 3 dtNatCBK.bk dtNatKSK 1 dtNatCts[0]) ∧
    tfheDecisionTreeResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (thresholdTreeSteps dtNatTree1)
        ctsR = ([4, 8, 0, 4], [16, 0, 4, 8]) ∧
    tfheDecisionTreeResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (thresholdTreeSteps dtNatTree1)
        ctsR =
      ctResidues (tfheDecisionTree 4 4 3 3 3 3 1 dtNatCBK dtNatKSK dtNatTree1 dtNatCts) ∧
    tfheDecisionTreeLWEResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (thresholdTreeSteps dtNatTree1)
        ctsR = ([4, 13, 0, 9], 16) ∧
    tfheDecisionTreeLWEResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (thresholdTreeSteps dtNatTree1)
        ctsR =
      lweCtResidues (tfheDecisionTreeLWE 4 4 3 3 3 3 1 dtNatCBK dtNatKSK dtNatTree1 dtNatCts) ∧
    tfheDecisionForestResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (decisionForestResidues F)
        ctsR = ([8, 9, 0, 1], 6) ∧
    tfheDecisionForestResidues 4 17 4 4 3 3 3 3 1 1 1 1 cbkR kskR (decisionForestResidues F)
        ctsR =
      lweCtResidues (tfheDecisionForest 4 4 3 3 3 3 1 dtNatCBK dtNatKSK F dtNatCts) := by
  intro cbkR kskR ctsR F
  exact ⟨by decide +kernel,
    lweThresholdCmpResidues_eq 4 3 3 dtNatCBK.bk dtNatKSK 1 dtNatCts[0],
    by decide +kernel,
    tfheDecisionTreeResidues_eq 4 4 3 3 3 3 1 dtNatTree1 (fun _ _ _ _ _ _ => by decide)
      dtNatCBK dtNatKSK dtNatCts,
    by decide +kernel,
    tfheDecisionTreeLWEResidues_eq 4 4 3 3 3 3 1 dtNatTree1 (fun _ _ _ _ _ _ => by decide)
      dtNatCBK dtNatKSK dtNatCts,
    by decide +kernel,
    tfheDecisionForestResidues_eq 4 4 3 3 3 3 1 F (fun _ _ _ _ _ _ => by decide)
      dtNatCBK dtNatKSK dtNatCts⟩

-- Witness 2: Boundary agreements (`q = 0`, `M = 0`, leaf-only at even `q = 2`, `b_out = 0`,
-- `ℓ_out = 0`, `b_pf = 0`, `ℓ_pf = 0`, `P_out = 0`, `q = 1 < P_out = 4`, `q = 6, P_out = 1`,
-- zero-weight forest at even `q = 2`, and `q ∣ F.weights 0` at `q = 6, P_out = 6`).
private example :
    let cbk0 : CircuitBootKey 1 1 0 0 0 :=
      { bk := ![⟨Fin.elim0, Fin.elim0⟩]
        pfksMask := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ } }
    let ksk0 : LWEKeySwitchKey 1 1 0 0 := ⟨![Fin.elim0]⟩
    let cts0 : Vector (LWECiphertext 1 0) 1 := ⟨#[⟨![1], 2⟩], rfl⟩
    let cbk1 : CircuitBootKey 1 1 1 1 1 :=
      { bk := ![⟨![⟨0, 0⟩], ![⟨0, 0⟩]⟩]
        pfksMask := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ }
        pfksBody := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ } }
    let ksk1 : LWEKeySwitchKey 1 1 1 1 := ⟨![![⟨![0], 0⟩]]⟩
    let cts1 : Vector (LWECiphertext 1 1) 1 := ⟨#[⟨![0], 0⟩], rfl⟩
    let cbk2 : CircuitBootKey 1 1 2 1 1 :=
      { bk := ![⟨![⟨0, 0⟩], ![⟨0, 0⟩]⟩]
        pfksMask := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ }
        pfksBody := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ } }
    let cbk2p : CircuitBootKey 1 1 2 1 0 :=
      { bk := ![⟨![⟨0, 0⟩], ![⟨0, 0⟩]⟩]
        pfksMask := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ } }
    let ksk2 : LWEKeySwitchKey 1 1 2 1 := ⟨![![⟨![0], 0⟩]]⟩
    let cts2 : Vector (LWECiphertext 1 2) 1 := ⟨#[⟨![0], 0⟩], rfl⟩
    let cbk6 : CircuitBootKey 1 1 6 1 1 :=
      { bk := ![⟨![⟨0, 0⟩], ![⟨0, 0⟩]⟩]
        pfksMask := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ }
        pfksBody := { maskKeys := ![⟨![⟨0, 0⟩]⟩], bodyKey := ⟨![⟨0, 0⟩]⟩ } }
    let ksk6 : LWEKeySwitchKey 1 1 6 1 := ⟨![![⟨![0], 0⟩]]⟩
    let cts6 : Vector (LWECiphertext 1 6) 1 := ⟨#[⟨![0], 0⟩], rfl⟩
    let t1 : ThresholdTree 1 := .node ⟨0, 0⟩ (.leaf 0) (.leaf 1)
    let Fz : DecisionForest 1 1 := ⟨![t1], ![0], 1⟩
    let F6 : DecisionForest 1 1 := ⟨![t1], ![6], 1⟩
    lweThresholdCmpResidues 1 0 0 1 1 0 0 (bkResidues cbk0.bk) (lweKSKResidues ksk0) 0 ([1], 2) =
      lweCtResidues (lweThresholdCmp 0 1 1 cbk0.bk ksk0 0 cts0[0]) ∧
    tfheDecisionTreeResidues 1 0 4 4 1 1 1 1 0 0 0 0 (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) (thresholdTreeSteps t1) [([1], 2)] =
      ctResidues (tfheDecisionTree 4 4 1 1 1 1 0 cbk0 ksk0 t1 cts0) ∧
    tfheDecisionTreeResidues 1 2 4 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (thresholdTreeSteps (.leaf 1 : ThresholdTree 1)) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 2 1 1 1 1 1 cbk2 ksk2 (.leaf 1) cts2) ∧
    tfheDecisionTreeResidues 1 2 4 2 1 1 1 0 1 1 1 1 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 2 1 1 1 0 1 cbk2 ksk2 t1 cts2) ∧
    tfheDecisionTreeResidues 1 2 4 2 1 1 1 1 1 1 1 0 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 2 1 1 1 1 0 cbk2 ksk2 t1 cts2) ∧
    tfheDecisionTreeResidues 1 2 4 2 1 1 1 1 1 1 0 1 (circuitBootKeyResidues cbk2p)
        (lweKSKResidues ksk2) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 2 1 1 1 1 1 cbk2p ksk2 t1 cts2) ∧
    tfheDecisionTreeResidues 1 2 4 2 1 1 0 1 1 1 1 1 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 2 1 1 0 1 1 cbk2 ksk2 t1 cts2) ∧
    tfheDecisionTreeResidues 1 2 4 0 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 0 1 1 1 1 1 cbk2 ksk2 t1 cts2) ∧
    tfheDecisionTreeResidues 1 1 4 4 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk1)
        (lweKSKResidues ksk1) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 4 1 1 1 1 1 cbk1 ksk1 t1 cts1) ∧
    tfheDecisionTreeResidues 1 6 4 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk6)
        (lweKSKResidues ksk6) (thresholdTreeSteps t1) [([0], 0)] =
      ctResidues (tfheDecisionTree 4 1 1 1 1 1 1 cbk6 ksk6 t1 cts6) ∧
    tfheDecisionForestResidues 1 2 4 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk2)
        (lweKSKResidues ksk2) (decisionForestResidues Fz) [([0], 0)] =
      lweCtResidues (tfheDecisionForest 4 2 1 1 1 1 1 cbk2 ksk2 Fz cts2) ∧
    tfheDecisionForestResidues 1 6 4 6 1 1 1 1 1 1 1 1 (circuitBootKeyResidues cbk6)
        (lweKSKResidues ksk6) (decisionForestResidues F6) [([0], 0)] =
      lweCtResidues (tfheDecisionForest 4 6 1 1 1 1 1 cbk6 ksk6 F6 cts6) := by
  intro cbk0 ksk0 cts0 cbk1 ksk1 cts1 cbk2 cbk2p ksk2 cts2 cbk6 ksk6 cts6 t1 Fz F6
  refine ⟨lweThresholdCmpResidues_eq 0 1 1 cbk0.bk ksk0 0 cts0[0],
    tfheDecisionTreeResidues_eq 4 4 1 1 1 1 0 t1 (fun _ h => absurd rfl h) cbk0 ksk0 cts0,
    tfheDecisionTreeResidues_eq 4 2 1 1 1 1 1 (.leaf 1) (fun h => absurd rfl h) cbk2 ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 2 1 1 1 0 1 t1 (fun _ _ h => absurd rfl h) cbk2 ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 2 1 1 1 1 0 t1 (fun _ h => absurd rfl h) cbk2 ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 2 1 1 1 1 1 t1 (fun _ _ _ h => absurd rfl h) cbk2p ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 2 1 1 0 1 1 t1 (fun _ _ _ _ h => absurd rfl h) cbk2 ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 0 1 1 1 1 1 t1 (fun _ _ _ _ _ h => absurd rfl h) cbk2 ksk2 cts2,
    tfheDecisionTreeResidues_eq 4 4 1 1 1 1 1 t1 (fun _ _ _ _ _ h => absurd rfl h) cbk1 ksk1 cts1,
    tfheDecisionTreeResidues_eq 4 1 1 1 1 1 1 t1 (fun _ _ _ _ _ h => absurd rfl h) cbk6 ksk6 cts6,
    tfheDecisionForestResidues_eq 4 2 1 1 1 1 1 Fz
      (fun ⟨k, hk, _⟩ => absurd (by
        fin_cases k
        rfl) hk) cbk2 ksk2 cts2,
    tfheDecisionForestResidues_eq 4 6 1 1 1 1 1 F6
      (fun ⟨k, hk, _⟩ => absurd (by
        fin_cases k
        decide) hk) cbk6 ksk6 cts6⟩

-- Witness 3: Concrete `≠` separations for the `Odd q` guard on `tfheDecisionTreeResidues_eq`,
-- `tfheDecisionTreeLWEResidues_eq`, and `tfheDecisionForestResidues_eq` at even `q = 6, P_out = 6`
-- (where `q / P_out = 1 ≠ 0` and all non-parity antecedents hold, while native uses `(q + 1)/2 = 3`
-- vs specification `(2 : ZMod 6)⁻¹ = 1`).
private def dtSepPoly (a : ℕ) : Negacyclic (ZMod 6) 1 := Negacyclic.ofCoeffs ![a]
private def dtSepCBK : CircuitBootKey 1 1 6 1 1 :=
  { bk := ![⟨![⟨dtSepPoly 1, dtSepPoly 2⟩], ![⟨dtSepPoly 2, dtSepPoly 1⟩]⟩]
    pfksMask := ⟨![⟨![⟨dtSepPoly 1, dtSepPoly 1⟩]⟩], ⟨![⟨dtSepPoly 1, dtSepPoly 1⟩]⟩⟩
    pfksBody := ⟨![⟨![⟨dtSepPoly 1, dtSepPoly 1⟩]⟩], ⟨![⟨dtSepPoly 1, dtSepPoly 1⟩]⟩⟩ }
private def dtSepKSK : LWEKeySwitchKey 1 1 6 1 := ⟨![![⟨![1], 1⟩]]⟩
private def dtSepCts : Vector (LWECiphertext 1 6) 1 := ⟨#[⟨![1], 1⟩], rfl⟩
private def dtSepTree : ThresholdTree 1 := .node ⟨0, 0⟩ (.leaf 0) (.leaf 1)
private def dtSepForest : DecisionForest 1 1 := ⟨![dtSepTree], ![1], 0⟩

private theorem dtSep_spec_eq :
    ctResidues (tfheDecisionTree 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepTree dtSepCts) =
      ([2], [2]) := by
  have hinv2 : ((2 : ZMod 6)⁻¹) = 1 := by decide +kernel
  let ctBit := lweThresholdCmp 1 3 3 dtSepCBK.bk dtSepKSK 0 dtSepCts[0]
  have hcmp : lweCtResidues ctBit =
      lweThresholdCmpResidues 1 6 1 3 3 1 1 (bkResidues dtSepCBK.bk) (lweKSKResidues dtSepKSK) 0
        (lweCtResidues dtSepCts[0]) := (lweThresholdCmpResidues_eq ..).symm
  let ct' := lweModSwitch (2 * 1) ctBit
  have hms : (polyResidues ct'.mask, ct'.body.val) =
      lweModSwitchResidues 6 (2 * 1) (lweCtResidues ctBit) := by
    exact lweModSwitchResidues_eq ctBit |>.symm
  let ext := sampleExtract (blindRotate 3 dtSepCBK.bk ct'.mask ct'.body
    (testPoly (constSignLUT 1 6 (1 : ZMod 6))))
  have hext : lweCtResidues ext = sampleExtractResidues 1 6
      (blindRotateResidues 1 6 3 1 (bkResidues dtSepCBK.bk) (polyResidues ct'.mask) ct'.body.val
        [1]) := by
    rw [← sampleExtractResidues_eq, ← blindRotateResidues_eq]
    rw [show polyResidues (testPoly (constSignLUT 1 6 (1 : ZMod 6))).coeffs = [1] from
      List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
        have : i = 0 := by
          simp only [polyResidues, List.length_ofFn] at hi
          omega
        subst this
        simp [polyResidues, coeffs_testPoly, constSignLUT, show (1 : ZMod 6).val = 1 by decide]]
  have hcb : rgswResidues (circuitBootstrap 3 3 3 1 dtSepCBK ctBit) =
      ([privFuncKeySwitchResidues 1 6 3 1 (privFuncKSKResidues dtSepCBK.pfksMask)
          ((lweCtResidues ext).1, ((lweCtResidues ext).2 + 1) % 6)],
       [privFuncKeySwitchResidues 1 6 3 1 (privFuncKSKResidues dtSepCBK.pfksBody)
          ((lweCtResidues ext).1, ((lweCtResidues ext).2 + 1) % 6)]) := by
    have hext1 : ((lweCtResidues ext).1, ((lweCtResidues ext).2 + 1) % 6) =
        lweCtResidues (⟨ext.mask, ext.body + 1⟩ : LWECiphertext 1 6) := by
      simp only [lweCtResidues, ZMod.val_add, show (1 : ZMod 6).val = 1 by decide]
    rw [hext1]
    simp only [circuitBootstrap, rgswResidues, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      zero_mul, pow_zero, hinv2, mul_one]
    exact Prod.ext
      (congrArg (· :: [])
        (privFuncKeySwitchResidues_eq 3 (fun _ _ _ => by decide) dtSepCBK.pfksMask
          ⟨ext.mask, ext.body + 1⟩ |>.symm))
      (congrArg (· :: [])
        (privFuncKeySwitchResidues_eq 3 (fun _ _ _ => by decide) dtSepCBK.pfksBody
          ⟨ext.mask, ext.body + 1⟩ |>.symm))
  rw [dtSepTree, tfheDecisionTree, materializeCiphertext_eq, ← rgswCMuxResidues_eq]
  simp only [Fin.val_zero]
  rw [hcb, hext]
  have hms1 : polyResidues ct'.mask = (lweModSwitchResidues 6 (2 * 1) (lweCtResidues ctBit)).1 :=
    congrArg Prod.fst hms
  have hms2 : ct'.body.val = (lweModSwitchResidues 6 (2 * 1) (lweCtResidues ctBit)).2 :=
    congrArg Prod.snd hms
  rw [hms1, hms2, hcmp]
  decide +kernel

private example :
    tfheDecisionTreeResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
        (lweKSKResidues dtSepKSK) (thresholdTreeSteps dtSepTree) [([1], 1)] ≠
      ctResidues (tfheDecisionTree 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepTree dtSepCts) ∧
    tfheDecisionTreeLWEResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
        (lweKSKResidues dtSepKSK) (thresholdTreeSteps dtSepTree) [([1], 1)] ≠
      lweCtResidues (tfheDecisionTreeLWE 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepTree dtSepCts) ∧
    tfheDecisionForestResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
        (lweKSKResidues dtSepKSK) (decisionForestResidues dtSepForest) [([1], 1)] ≠
      lweCtResidues (tfheDecisionForest 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepForest dtSepCts) := by
  have h1 : tfheDecisionTreeResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
      (lweKSKResidues dtSepKSK) (thresholdTreeSteps dtSepTree) [([1], 1)] = ([0], [0]) := by
    decide +kernel
  have h2 := dtSep_spec_eq
  have h3 : tfheDecisionTreeLWEResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
      (lweKSKResidues dtSepKSK) (thresholdTreeSteps dtSepTree) [([1], 1)] = ([0], 0) := by
    rw [tfheDecisionTreeLWEResidues, h1]
    decide +kernel
  have h4 : lweCtResidues
      (tfheDecisionTreeLWE 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepTree dtSepCts) = ([2], 2) := by
    rw [tfheDecisionTreeLWE, ← sampleExtractResidues_eq, h2]
    decide +kernel
  have h5 : tfheDecisionForestResidues 1 6 1 6 3 3 3 3 1 1 1 1 (circuitBootKeyResidues dtSepCBK)
      (lweKSKResidues dtSepKSK) (decisionForestResidues dtSepForest) [([1], 1)] = ([0], 0) := by
    rw [tfheDecisionForestResidues]
    simp only [dtSepForest, decisionForestResidues, List.ofFn_succ, Fin.isValue,
      Matrix.cons_val_zero, List.ofFn_zero, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, one_ne_zero, h3, decide_false, Nat.ofNat_pos, Nat.div_self,
      List.replicate_one]
    decide +kernel
  have h6 : lweCtResidues
      (tfheDecisionForest 1 6 3 3 3 3 1 dtSepCBK dtSepKSK dtSepForest dtSepCts) = ([2], 2) := by
    rw [tfheDecisionForest,
      ← lweAffineCombResidues_eq (k := 1) (n := 1) (q := 6) 6 dtSepForest.weights dtSepForest.bias
        (fun k => tfheDecisionTreeLWE 1 6 3 3 3 3 1 dtSepCBK dtSepKSK (dtSepForest.trees k)
          dtSepCts)
        (fun _ => by decide)]
    simp only [dtSepForest, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, List.ofFn_zero, h4]
    decide +kernel
  exact ⟨by
      rw [h1, h2]
      decide,
    by
      rw [h3, h4]
      decide,
    by
      rw [h5, h6]
      decide⟩

end Cslib.Crypto.RLWE.TFHE
