/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AffineCombNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.QuantizedNN

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Quantized Neural Network Inference

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the arbitrary-depth
heterogeneous-width quantized MLP inference operations in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/QuantizedNN.lean`, reusing `lweAffineCombResidues`
from `CslibFrontier/Crypto/Computational/RLWE/TFHE/AffineCombNative.lean`, `pbsResidues`,
`pbsResidues_q_zero`, `encLWECtResidues`, `encBKResidues`, and `encLWEKSKResidues` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`, `pbs_zero_lut_eq` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean`, and `Cslib.encIntTable` from
`CslibFrontier/Computability/PolyTime/Int/Table.lean` (background:
[BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiLigierOrfilaTap2021]):

1. **Affine layer (`tfheLinearLayerResidues`)**: zips `ws` with `biases` (truncating to the
   shorter list if lengths differ) and maps `lweAffineCombResidues` across rows. Agreement holds
   under `(∃ i j, layer.weight i j ≠ 0) → 0 < q` (including `q = 0` when all weights are zero).
2. **Activation lookup table (`quantActLUTResidues`)**: tabulates the length-`d` canonical residue
   list of `testPoly (quantActLUT d q negPad posPad act)`. Agreement is unconditional (including
   `d = 0` and `q = 0`).
3. **Bootstrapped quantized layer (`tfheQuantLayerResidues`)**: derives `n := bk.length`, computes
   `tfheLinearLayerResidues`, shifts each body by `(negPad * (q / P_tot) + q / (2 * P_tot)) % q`,
   and applies `pbsResidues` with `quantActLUTResidues`. Agreement is unconditional (including
   `q = 0`, `m_in = 0`, and `m_out = 0`, via `pbs_zero_lut_eq` and `pbsResidues_q_zero`).
4. **Arbitrary-depth MLP (`QuantLayerResidues`, `encQuantLayerResidues`, `quantMLPResidues`,
   `tfheMLPResidues`)**: projects a `QuantMLP` to a list of `QuantLayerResidues` records (encoded
   with `encQuantLayerResidues`) and folds `tfheQuantLayerResidues` across layers. Agreement is
   unconditional (including `q = 0` and `depth = 0`).

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses reusing `encLWECtResidues`, `encBKResidues`, `encLWEKSKResidues`, and `Cslib.encIntTable`,
and defining `encQuantLayerResidues` via `enc_structure` for the 3-field `QuantLayerResidues`
record (`encIntTable` for `weights`, `encList encIntBin` for `biases`, `encList encIntBin` for
`actVals`). `tfheLinearLayerResidues` encodes only `n` in unary `encUnary`; `quantActLUTResidues`,
`tfheQuantLayerResidues`, and `tfheMLPResidues` encode only `d` in unary `encUnary` (deriving
`n := bk.length` from `bk`). All moduli, gadget parameters, padding widths, message counts, weights,
biases, activation tables, keys, and ciphertexts use binary encodings. Noise bounds and security
reductions belong to `CslibFrontier/Crypto/Computational/RLWE/TFHE/QuantizedNN.lean` and separate
modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheLinearLayerResidues`: native affine layer realization.
* `Cslib.Crypto.RLWE.TFHE.quantActLUTResidues`: native half-torus activation lookup table.
* `Cslib.Crypto.RLWE.TFHE.tfheQuantLayerResidues`: native bootstrapped quantized layer.
* `Cslib.Crypto.RLWE.TFHE.QuantLayerResidues`, `Cslib.Crypto.RLWE.TFHE.encQuantLayerResidues`:
  named native layer record and its `enc_structure` binary encoding.
* `Cslib.Crypto.RLWE.TFHE.quantMLPResidues`, `Cslib.Crypto.RLWE.TFHE.tfheMLPResidues`: canonical
  MLP residue projection and native arbitrary-depth MLP evaluator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheLinearLayerResidues_eq`: agreement under
  `(∃ i j, layer.weight i j ≠ 0) → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.quantActLUTResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheQuantLayerResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheMLPResidues_eq`: unconditional agreement on canonical residue
  projections (including `q = 0`, `d = 0`, `m_in = 0`, `m_out = 0`, and `depth = 0`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheLinearLayerResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_quantActLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheQuantLayerResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheMLPResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [L. Bergerat, A. Boudi, Q. Bourgerie, I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap,
  *Parameter Optimization & Larger Precision for
  (T)FHE*][BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], Journal of Cryptology 36, 2023.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  Advances in Cryptology – ASIACRYPT 2021, Part III, LNCS 13092, pp. 670–699, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Quantized MLP Operations -/

/-- Native residue-list realization of `tfheLinearLayer`, zipping `ws` with `biases` (truncating if
`biases` is shorter than `ws`) and mapping `lweAffineCombResidues` across rows. -/
@[expose] def tfheLinearLayerResidues (n q P_tot : ℕ) (ws : List (List ℤ)) (biases : List ℤ)
    (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  (ws.zip biases).map fun (w, b) => lweAffineCombResidues n q P_tot w b cts

/-- Native length-`d` test-polynomial residue list realizing
`polyResidues (testPoly (quantActLUT d q negPad posPad act)).coeffs`. -/
@[expose] def quantActLUTResidues (d q negPad posPad : ℕ) (actVals : List ℤ) : List ℕ :=
  let total := negPad + posPad + 1
  let pTot := 2 * total
  (List.range d).map fun x =>
    (((actVals.getD (x * total / d) 0) * ((q / pTot : ℕ) : ℤ)) % (q : ℤ)).toNat

/-- Native residue-list realization of `tfheQuantLayer`, deriving `n := bk.length` from `bk` and
reusing `pbsResidues` from `TFHE.Native`. -/
@[expose] def tfheQuantLayerResidues (d q negPad posPad b_g b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (ws : List (List ℤ)) (biases : List ℤ) (actVals : List ℤ)
    (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  let n := bk.length
  let pTot := 2 * (negPad + posPad + 1)
  let lut := quantActLUTResidues d q negPad posPad actVals
  let shift := (negPad * (q / pTot) + q / (2 * pTot)) % q
  (tfheLinearLayerResidues n q pTot ws biases cts).map fun cz =>
    pbsResidues d q b_g b_ks ℓ_br ℓ_ks bk ksk lut (cz.1, (cz.2 + shift) % q)

/-- Native residue-list representation of a `QuantLayer`. -/
@[ext] structure QuantLayerResidues where
  /-- Binary-encoded weight matrix rows (`encIntTable`). -/
  weights : List (List ℤ)
  /-- Binary-encoded per-neuron bias vector (`encList encIntBin`). -/
  biases : List ℤ
  /-- Binary-encoded activation table over `0, …, negPad + posPad` (`encList encIntBin`). -/
  actVals : List ℤ
  deriving DecidableEq

/-- Binary encoding of `QuantLayerResidues` via `enc_structure`: `encIntTable` for `weights` and
`encList encIntBin` for `biases` and `actVals`. -/
enc_structure encQuantLayerResidues : QuantLayerResidues where
  weights : encIntTable, biases : (encList encIntBin), actVals : (encList encIntBin)

/-- Canonical residue projection of a `QuantMLP` as a list of `QuantLayerResidues` records
indexed over `0, …, negPad + posPad`. -/
@[expose] def quantMLPResidues (negPad posPad : ℕ) :
    {m_in m_out : ℕ} → QuantMLP m_in m_out → List QuantLayerResidues
  | _, _, .nil => []
  | _, _, .cons layer rest =>
      ⟨List.ofFn fun i => List.ofFn (layer.weight i), List.ofFn layer.bias,
        List.ofFn fun idx : Fin (negPad + posPad + 1) =>
          layer.act ((idx.val : ℤ) - (negPad : ℤ))⟩ ::
        quantMLPResidues negPad posPad rest

/-- Native residue-list realization of `tfheMLP`, folding `tfheQuantLayerResidues` over the
encoded layer list `net`. -/
@[expose] def tfheMLPResidues (d q negPad posPad b_g b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (net : List QuantLayerResidues)
    (cts : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  net.foldl (fun acc layer =>
    tfheQuantLayerResidues d q negPad posPad b_g b_ks ℓ_br ℓ_ks bk ksk
      layer.weights layer.biases layer.actVals acc) cts

/-! ### 2. Exact Semantic Equivalences -/

/-- `tfheLinearLayerResidues` agrees with `tfheLinearLayer` on canonical residue lists whenever
`(∃ i j, layer.weight i j ≠ 0) → 0 < q`. -/
theorem tfheLinearLayerResidues_eq {m_in m_out n q : ℕ} (P_tot : ℕ)
    (layer : QuantLayer m_in m_out) (cts : Vector (LWECiphertext n q) m_in)
    (hq : (∃ i j, layer.weight i j ≠ 0) → 0 < q) :
    tfheLinearLayerResidues n q P_tot
        (List.ofFn fun i => List.ofFn (layer.weight i)) (List.ofFn layer.bias)
        (List.ofFn fun j : Fin m_in => lweCtResidues cts[j.val]) =
      List.ofFn fun i : Fin m_out => lweCtResidues (tfheLinearLayer P_tot layer cts)[i.val] := by
  refine List.ext_getElem (by simp [tfheLinearLayerResidues]) fun i hi _ => ?_
  have him : i < m_out := by simpa [tfheLinearLayerResidues] using hi
  simp only [tfheLinearLayerResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    tfheLinearLayer, tfheLinearNeuron, Vector.getElem_ofFn]
  exact lweAffineCombResidues_eq P_tot (layer.weight ⟨i, him⟩) (layer.bias ⟨i, him⟩)
    (fun j => cts[j.val]) fun ⟨j, hne⟩ => hq ⟨⟨i, him⟩, j, hne⟩

/-- Unconditional agreement between `quantActLUTResidues` and
`polyResidues (testPoly (quantActLUT d q negPad posPad act)).coeffs` (including `d = 0` and
`q = 0`). -/
theorem quantActLUTResidues_eq (d q negPad posPad : ℕ) (act : ℤ → ℤ) :
    quantActLUTResidues d q negPad posPad
        (List.ofFn fun idx : Fin (negPad + posPad + 1) => act ((idx.val : ℤ) - (negPad : ℤ))) =
      polyResidues (testPoly (quantActLUT d q negPad posPad act)).coeffs := by
  refine List.ext_getElem (by simp [quantActLUTResidues, polyResidues]) fun x hx _ => ?_
  have hxd : x < d := by simpa [quantActLUTResidues] using hx
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hxd)
  have hidx_lt : x * (negPad + posPad + 1) / d < negPad + posPad + 1 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hxd (Nat.succ_pos _))
  have hxval : ((x : ZMod (2 * d)).val) = x := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hget : (List.ofFn fun idx : Fin (negPad + posPad + 1) =>
      act ((idx.val : ℤ) - (negPad : ℤ))).getD (x * (negPad + posPad + 1) / d) 0 =
      act ((x * (negPad + posPad + 1) / d : ℕ) - (negPad : ℤ)) :=
    List.getD_ofFn_of_lt _ hidx_lt 0
  simp only [quantActLUTResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, hget, coeffs_testPoly, quantActLUT, halfTorusBucketLUT, hd0, ↓reduceIte,
    hxval, hxd, hidx_lt]
  cases q with
  | zero => simp
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    exact ZMod.toNat_emod_eq_val _

/-- Unconditional agreement between `tfheQuantLayerResidues` and `tfheQuantLayer` on canonical
residue lists (including `q = 0`, `m_in = 0`, and `m_out = 0`). -/
theorem tfheQuantLayerResidues_eq {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad b_g b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (layer : QuantLayer m_in m_out)
    (cts : Vector (LWECiphertext n q) m_in) :
    tfheQuantLayerResidues d q negPad posPad b_g b_ks ℓ_br ℓ_ks
        (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun i => List.ofFn (layer.weight i)) (List.ofFn layer.bias)
        (List.ofFn fun idx : Fin (negPad + posPad + 1) =>
          layer.act ((idx.val : ℤ) - (negPad : ℤ)))
        (List.ofFn fun j : Fin m_in => lweCtResidues cts[j.val]) =
      List.ofFn fun i : Fin m_out =>
        lweCtResidues (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)[i.val] := by
  cases q with
  | zero =>
    have hlut0 : quantActLUT d 0 negPad posPad layer.act = fun _ => 0 :=
      funext fun _ => by simp [quantActLUT, halfTorusBucketLUT]
    refine List.ext_getElem (by simp [tfheQuantLayerResidues, tfheLinearLayerResidues])
      fun i _ _ => ?_
    simp only [tfheQuantLayerResidues, tfheLinearLayerResidues, lweAffineCombResidues,
      List.getElem_map, List.getElem_ofFn, ↓reduceIte,
      pbsResidues_q_zero, List.length_replicate, bkResidues, List.length_ofFn,
      tfheQuantLayer, Vector.getElem_ofFn, materializeLWECt_eq, hlut0, pbs_zero_lut_eq,
      lweCtResidues, polyResidues_zero, ZMod.val_zero]
  | succ q' =>
    have hpos : 0 < q' + 1 := Nat.succ_pos q'
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    rw [tfheQuantLayerResidues, show (bkResidues bk).length = n by simp [bkResidues]]
    dsimp only
    rw [tfheLinearLayerResidues_eq _ layer cts (fun _ => hpos), quantActLUTResidues_eq,
      List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have : i < m_out := by simpa using hi
    simp only [List.getElem_ofFn, Function.comp_apply, tfheQuantLayer, Vector.getElem_ofFn,
      materializeLWECt_eq]
    have hsh : ((lweCtResidues (tfheLinearLayer (2 * (negPad + posPad + 1)) layer cts)[i]).1,
        ((lweCtResidues (tfheLinearLayer (2 * (negPad + posPad + 1)) layer cts)[i]).2 +
          (negPad * ((q' + 1) / (2 * (negPad + posPad + 1))) +
            (q' + 1) / (2 * (2 * (negPad + posPad + 1)))) % (q' + 1)) % (q' + 1)) =
        lweCtResidues ⟨(tfheLinearLayer (2 * (negPad + posPad + 1)) layer cts)[i].mask,
          (tfheLinearLayer (2 * (negPad + posPad + 1)) layer cts)[i].body +
            (((negPad : ℤ) * ((q' + 1) / (2 * (negPad + posPad + 1)) : ℕ) +
              ((q' + 1) / (2 * (2 * (negPad + posPad + 1))) : ℕ) : ℤ) : ZMod (q' + 1))⟩ := by
      refine Prod.ext rfl ?_
      simp only [lweCtResidues, ZMod.val_add]
      congr 2
    rw [hsh, pbsResidues_eq]

/-- Unconditional agreement between `tfheMLPResidues` and `tfheMLP` on canonical residue lists
(including `q = 0` and `net.depth = 0`). -/
theorem tfheMLPResidues_eq {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad b_g b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (net : QuantMLP m_in m_out)
    (cts : Vector (LWECiphertext n q) m_in) :
    tfheMLPResidues d q negPad posPad b_g b_ks ℓ_br ℓ_ks
        (bkResidues bk) (lweKSKResidues ksk) (quantMLPResidues negPad posPad net)
        (List.ofFn fun j : Fin m_in => lweCtResidues cts[j.val]) =
      List.ofFn fun i : Fin m_out =>
        lweCtResidues (tfheMLP negPad posPad b_g b_ks bk ksk net cts)[i.val] := by
  induction net with
  | nil => rfl
  | cons layer rest ih =>
    simp only [tfheMLPResidues, quantMLPResidues, List.foldl_cons, tfheMLP]
    rw [tfheQuantLayerResidues_eq]
    exact ih (tfheQuantLayer negPad posPad b_g b_ks bk ksk layer cts)

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `tfheLinearLayerResidues` is computable in uniform polynomial time with unary `n` and binary
`q`, `P_tot`, `ws`, `biases`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheLinearLayerResidues {α : Type} {enc : α ↪ List Bool}
    {n q P_tot : α → ℕ} {ws : α → List (List ℤ)} {biases : α → List ℤ}
    {cts : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hP : ComputableInPolyTime P_tot enc encNat)
    (hws : ComputableInPolyTime ws enc encIntTable)
    (hbiases : ComputableInPolyTime biases enc (encList encIntBin))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheLinearLayerResidues (n x) (q x) (P_tot x) (ws x) (biases x) (cts x))
      enc (encList encLWECtResidues) := by
  unfold tfheLinearLayerResidues
  realize_ppt

/-- `quantActLUTResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`negPad`, `posPad`, and `actVals`. -/
@[fun_prop]
theorem computableInPolyTime_quantActLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q negPad posPad : α → ℕ} {actVals : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hneg : ComputableInPolyTime negPad enc encNat)
    (hpos : ComputableInPolyTime posPad enc encNat)
    (hact : ComputableInPolyTime actVals enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => quantActLUTResidues (d x) (q x) (negPad x) (posPad x) (actVals x))
      enc (encList encNat) := by
  let encQ := encProd enc encNat
  have hidx : ComputableInPolyTime (fun p : α × ℕ =>
      p.2 * (negPad p.1 + posPad p.1 + 1) / d p.1) encQ encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.snd enc encNat).prod (by realize_ppt)))
      (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => d p.1) encQ encNat)
  have hval : ComputableInPolyTime (fun p : α × ℕ =>
      (actVals p.1).getD (p.2 * (negPad p.1 + posPad p.1 + 1) / d p.1) 0) encQ encIntBin :=
    ComputableInPolyTime.listGetD_binary 0 (hact.comp (ComputableInPolyTime.fst enc encNat)) hidx
  have hentry : ComputableInPolyTime (fun p : α × ℕ =>
      (((actVals p.1).getD (p.2 * (negPad p.1 + posPad p.1 + 1) / d p.1) 0) *
        ((q p.1 / (2 * (negPad p.1 + posPad p.1 + 1)) : ℕ) : ℤ) % (q p.1 : ℤ)).toNat)
      encQ encNat := by
    realize_ppt
  exact (ComputableInPolyTime.mapWith hentry ComputableInPolyTime.id'
    (ComputableInPolyTime.range_binary.comp hd)).of_enc_eq fun x => by
    simp [quantActLUTResidues]

/-- `tfheQuantLayerResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `negPad`, `posPad`, `b_g`, `b_ks`, `ℓ_br`, `ℓ_ks`, `bk`, `ksk`, `ws`, `biases`, `actVals`, and
`cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheQuantLayerResidues {α : Type} {enc : α ↪ List Bool}
    {d q negPad posPad b_g b_ks ℓ_br ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ws : α → List (List ℤ)} {biases actVals : α → List ℤ}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hneg : ComputableInPolyTime negPad enc encNat)
    (hpos : ComputableInPolyTime posPad enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hws : ComputableInPolyTime ws enc encIntTable)
    (hbiases : ComputableInPolyTime biases enc (encList encIntBin))
    (hact : ComputableInPolyTime actVals enc (encList encIntBin))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheQuantLayerResidues (d x) (q x) (negPad x) (posPad x) (b_g x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (bk x) (ksk x) (ws x) (biases x) (actVals x) (cts x))
      enc (encList encLWECtResidues) := by
  have hlut := computableInPolyTime_quantActLUTResidues hd hq hneg hpos hact
  have hlin := computableInPolyTime_tfheLinearLayerResidues
    (by realize_ppt : ComputableInPolyTime (fun x => (bk x).length) enc encUnary)
    hq (by realize_ppt : ComputableInPolyTime (fun x => 2 * (negPad x + posPad x + 1)) enc encNat)
    hws hbiases hcts
  unfold tfheQuantLayerResidues
  realize_ppt

private theorem encLWECtList_len_le {n q : ℕ} {acc : List (List ℕ × ℕ)}
    (h : ∀ ct ∈ acc, ct.1.length ≤ n ∧ (∀ v ∈ ct.1, v ≤ q) ∧ ct.2 ≤ q) :
    (encList encLWECtResidues acc).length ≤
      acc.length * (2 * (2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length) + 1) := by
  refine length_encList_le_mul encLWECtResidues le_rfl fun ct hct => ?_
  obtain ⟨hl, hm, hb⟩ := h ct hct
  have h1 := length_encList_le_mul encNat hl fun _ hv => length_encNat_mono (hm _ hv)
  have h2 := length_encNat_mono hb
  enc_len [encLWECtResidues]

/-- `tfheMLPResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`negPad`, `posPad`, `b_g`, `b_ks`, `ℓ_br`, `ℓ_ks`, `bk`, `ksk`, `net`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_tfheMLPResidues {α : Type} {enc : α ↪ List Bool}
    {d q negPad posPad b_g b_ks ℓ_br ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {net : α → List QuantLayerResidues}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hneg : ComputableInPolyTime negPad enc encNat)
    (hpos : ComputableInPolyTime posPad enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hnet : ComputableInPolyTime net enc (encList encQuantLayerResidues))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => tfheMLPResidues (d x) (q x) (negPad x) (posPad x) (b_g x) (b_ks x)
        (ℓ_br x) (ℓ_ks x) (bk x) (ksk x) (net x) (cts x))
      enc (encList encLWECtResidues) := by
  have hnB : PolyBounded (fun x => (enc x).length) (fun x => (bk x).length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => (bk x).length) enc encUnary
        ).polyBounded_length
  have hC : PolyBounded (fun x => (enc x).length)
      (fun x => 2 * (2 * ((bk x).length * (2 * (encNat (q x)).length + 1)) + 1 +
        (encNat (q x)).length) + 1) := by growth_poly [hq.polyBounded_length]
  refine ComputableInPolyTime.foldlWith_inv (encB := encList encLWECtResidues)
    (encA := encQuantLayerResidues)
    (encP := encProd (encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
      (encProd (encProd encNat encNat) (encProd encNat encNat)))
      (encProd encBKResidues encLWEKSKResidues))
    (par := fun x => ((((d x, q x), (negPad x, posPad x)),
      ((b_g x, b_ks x), (ℓ_br x, ℓ_ks x))), (bk x, ksk x)))
    (list := net) (init := cts) (step := fun p acc layer =>
      let (((d', q'), (np, pp)), ((bg, bks), (lbr, lks))) := p.1
      let (bk', ksk') := p.2
      tfheQuantLayerResidues d' q' np pp bg bks lbr lks bk' ksk' layer.weights layer.biases
        layer.actVals acc)
    ((((hd.prod hq).prod (hneg.prod hpos)).prod ((hb_g.prod hb_ks).prod
      (hℓ_br.prod hℓ_ks))).prod (hbk.prod hksk)) hnet hcts (by realize_ppt)
    (fun x acc => acc = cts x ∨ (acc.length ≤ (encList encQuantLayerResidues (net x)).length ∧
      ∀ ct ∈ acc, ct.1.length ≤ (bk x).length ∧ (∀ v ∈ ct.1, v ≤ q x) ∧ ct.2 ≤ q x))
    (fun _ => Or.inl rfl)
    (fun x _ layer hmem _ => Or.inr ⟨by
      have h2 : (encIntTable layer.weights).length ≤ (encQuantLayerResidues layer).length := by
        rw [show encQuantLayerResidues layer =
          encProd encIntTable (encProd (encList encIntBin) (encList encIntBin))
            (layer.weights, layer.biases, layer.actVals) from rfl, length_encProd]
        dsimp only
        omega
      simpa only [tfheQuantLayerResidues, tfheLinearLayerResidues, List.length_map,
        List.length_zip] using ((Nat.min_le_left _ _).trans
          ((length_le_length_encList (encList encIntBin) layer.weights).trans h2)).trans
          (length_le_encList_of_mem _ hmem),
      fun ct hct => by
      obtain ⟨cz, hcz, rfl⟩ := List.mem_map.mp hct
      have hcz_len : cz.1.length ≤ (bk x).length := by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcz
        dsimp only [lweAffineCombResidues]
        split_ifs <;> simp [lweLinCombResidues]
      cases hqx : q x with
      | zero =>
        rw [pbsResidues_q_zero]
        exact ⟨by simpa only [List.length_replicate] using hcz_len,
          fun _ hv => by simp [List.eq_of_mem_replicate hv], by simp⟩
      | succ q' =>
        have hpos : (0 : ℤ) < ((q' + 1 : ℕ) : ℤ) := by omega
        refine ⟨by simpa only [pbsResidues, lweKeySwitchResidues, List.length_map,
            List.length_range] using hcz_len, fun _ hv => ?_, by
          unfold pbsResidues lweKeySwitchResidues
          exact ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr
            (Int.emod_lt_of_pos _ hpos)).le⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by
          simpa only [pbsResidues, lweKeySwitchResidues] using hv)
        exact (Nat.mod_lt _ (Nat.succ_pos q')).le⟩)
    (hcts.polyBounded_length.add (hnet.polyBounded_length.mul hC))
    (fun _ _ hinv => hinv.elim (fun h => h ▸ Nat.le_add_right _ _) fun ⟨hl, hb⟩ =>
      (encLWECtList_len_le hb).trans <| (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_left _ _))

/-! ### 4. Concrete Active, Boundary, and Separation Witnesses -/

-- Active 2-layer MLP witness (`d = 4`, `n = 2`, `q = 17`, `negPad = 1`, `posPad = 1`, `b_g = 2`,
-- `b_ks = 2`, `ℓ_br = 1`, `ℓ_ks = 1`, nonzero weights/biases, ReLU-style and threshold
-- activations) pinning computed outputs and exact agreement for all four native operations.
private example :
    let r4 (a b c e : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, e]
    let r2 (a b : ℕ) : Fin 2 → ZMod 17 := ![a, b]
    let rg (p0 p1 p2 p3 : Negacyclic (ZMod 17) 4) : RGSWCiphertext 4 17 1 :=
      ⟨![⟨p0, p1⟩], ![⟨p2, p3⟩]⟩
    let bk : Fin 2 → RGSWCiphertext 4 17 1 :=
      ![rg (r4 1 0 2 1) (r4 0 1 1 3) (r4 2 1 0 1) (r4 1 0 3 2),
        rg (r4 0 2 1 0) (r4 1 1 0 2) (r4 1 2 1 0) (r4 0 2 1 1)]
    let ksk : LWEKeySwitchKey 4 2 17 1 :=
      ⟨![![⟨r2 1 0, 2⟩], ![⟨r2 0 1, 3⟩], ![⟨r2 1 2, 1⟩], ![⟨r2 2 1, 4⟩]]⟩
    let cts : Vector (LWECiphertext 2 17) 2 := Vector.ofFn ![⟨r2 3 5, 7⟩, ⟨r2 2 4, 9⟩]
    let L1 : QuantLayer 2 2 := ⟨![![1, -1], ![2, 1]], ![1, -1], fun z => max 0 (z + 1)⟩
    let L2 : QuantLayer 2 1 := ⟨![![-1, 2]], ![0], fun z => if 1 ≤ z then 1 else 0⟩
    let net : QuantMLP 2 1 := .cons L1 (.cons L2 .nil)
    let bkL := [([([1, 0, 2, 1], [0, 1, 1, 3])], [([2, 1, 0, 1], [1, 0, 3, 2])]),
      ([([0, 2, 1, 0], [1, 1, 0, 2])], [([1, 2, 1, 0], [0, 2, 1, 1])])]
    let kskL := [[([1, 0], 2)], [([0, 1], 3)], [([1, 2], 1)], [([2, 1], 4)]]
    let ws1 : List (List ℤ) := [[1, -1], [2, 1]]
    let b1 : List ℤ := [1, -1]
    let act1 : List ℤ := [0, 1, 2]
    let ws2 : List (List ℤ) := [[-1, 2]]
    let b2 : List ℤ := [0]
    let act2 : List ℤ := [0, 0, 1]
    let ctsL : List (List ℕ × ℕ) := [([3, 5], 7), ([2, 4], 9)]
    tfheLinearLayerResidues 2 17 6 ws1 b1 ctsL = [([1, 1], 0), ([8, 14], 4)] ∧
    quantActLUTResidues 4 17 1 1 act1 = [0, 0, 2, 4] ∧
    tfheQuantLayerResidues 4 17 1 1 2 2 1 1 bkL kskL ws1 b1 act1 ctsL =
      [([0, 0], 0), ([10, 9], 10)] ∧
    tfheMLPResidues 4 17 1 1 2 2 1 1 bkL kskL [⟨ws1, b1, act1⟩, ⟨ws2, b2, act2⟩] ctsL =
      [([10, 7], 1)] ∧
    tfheLinearLayerResidues 2 17 6 ws1 b1 ctsL =
      List.ofFn (fun i : Fin 2 => lweCtResidues (tfheLinearLayer 6 L1 cts)[i.val]) ∧
    quantActLUTResidues 4 17 1 1 act1 =
      polyResidues (testPoly (quantActLUT 4 17 1 1 L1.act)).coeffs ∧
    tfheQuantLayerResidues 4 17 1 1 2 2 1 1 bkL kskL ws1 b1 act1 ctsL =
      List.ofFn (fun i : Fin 2 =>
        lweCtResidues (tfheQuantLayer 1 1 2 2 bk ksk L1 cts)[i.val]) ∧
    tfheMLPResidues 4 17 1 1 2 2 1 1 bkL kskL [⟨ws1, b1, act1⟩, ⟨ws2, b2, act2⟩] ctsL =
      List.ofFn (fun i : Fin 1 => lweCtResidues (tfheMLP 1 1 2 2 bk ksk net cts)[i.val]) := by
  intro r4 r2 rg bk ksk cts L1 L2 net bkL kskL ws1 b1 act1 ws2 b2 act2 ctsL
  have hbk : bkResidues bk = bkL := by decide +kernel
  have hksk : lweKSKResidues ksk = kskL := by decide +kernel
  have hcts : (List.ofFn fun j : Fin 2 => lweCtResidues cts[j.val]) = ctsL := by decide +kernel
  have hnet : quantMLPResidues 1 1 net = [⟨ws1, b1, act1⟩, ⟨ws2, b2, act2⟩] := by
    decide +kernel
  have h2 := tfheLinearLayerResidues_eq 6 L1 cts (fun _ => by decide)
  have h3 := quantActLUTResidues_eq 4 17 1 1 L1.act
  have h4 := tfheQuantLayerResidues_eq 1 1 2 2 bk ksk L1 cts
  have h5 := tfheMLPResidues_eq 1 1 2 2 bk ksk net cts
  rw [hcts, show (List.ofFn fun i => List.ofFn (L1.weight i)) = ws1 by decide,
    show List.ofFn L1.bias = b1 by decide] at h2
  have hact1 : (List.ofFn fun idx : Fin (1 + 1 + 1) => L1.act ((idx.val : ℤ) - ((1 : ℕ) : ℤ))) =
      act1 := by decide
  rw [hact1] at h3
  rw [hbk, hksk, hcts, show (List.ofFn fun i => List.ofFn (L1.weight i)) = ws1 by decide,
    show List.ofFn L1.bias = b1 by decide, hact1] at h4
  rw [hbk, hksk, hnet, hcts] at h5
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    h2, h3, h4, h5⟩

-- Boundary witnesses (`q = 0` on `tfheQuantLayer`, `tfheMLP`, `quantActLUT`, zero-weight linear
-- layer with nonzero bias; `depth = 0`, `d = 0`, `m_out = 0`, `m_in = 0`) and concrete `≠`
-- separation for the `0 < q` guard on `tfheLinearLayerResidues_eq`.
private example :
    let bk0 : Fin 1 → RGSWCiphertext 1 0 0 := fun _ => ⟨Fin.elim0, Fin.elim0⟩
    let ksk0 : LWEKeySwitchKey 1 1 0 0 := ⟨fun _ => Fin.elim0⟩
    let ct1 : LWECiphertext 1 0 := ⟨0, 1⟩
    let cts1 : Vector (LWECiphertext 1 0) 1 := Vector.ofFn ![ct1]
    let zL : QuantLayer 1 1 := ⟨![![0]], ![5], fun z => z + 3⟩
    let nzL : QuantLayer 1 1 := ⟨![![-1]], ![0], fun z => z + 3⟩
    let m0Out : QuantLayer 1 0 := ⟨Fin.elim0, Fin.elim0, fun z => z⟩
    let m0In : QuantLayer 0 1 := ⟨fun _ => Fin.elim0, ![5], fun z => z⟩
    let net0 : QuantMLP 1 1 := .cons nzL (.cons nzL .nil)
    tfheLinearLayerResidues 1 0 6 [[0]] [5] [([0], 1)] =
      List.ofFn (fun i : Fin 1 => lweCtResidues (tfheLinearLayer 6 zL cts1)[i.val]) ∧
    quantActLUTResidues 0 0 1 1 [2, 3, 4] =
      polyResidues (testPoly (quantActLUT 0 0 1 1 zL.act)).coeffs ∧
    quantActLUTResidues 2 0 1 1 [2, 3, 4] =
      polyResidues (testPoly (quantActLUT 2 0 1 1 zL.act)).coeffs ∧
    tfheQuantLayerResidues 1 0 1 1 0 0 0 0 [([], [])] [[]] [[-1]] [0] [2, 3, 4] [([0], 1)] =
      List.ofFn (fun i : Fin 1 =>
        lweCtResidues (tfheQuantLayer 1 1 0 0 bk0 ksk0 nzL cts1)[i.val]) ∧
    tfheQuantLayerResidues 1 0 1 1 0 0 0 0 [([], [])] [[]] [] [] [-1, 0, 1] [([0], 1)] =
      List.ofFn (fun i : Fin 0 =>
        lweCtResidues (tfheQuantLayer 1 1 0 0 bk0 ksk0 m0Out cts1)[i.val]) ∧
    tfheQuantLayerResidues 1 0 1 1 0 0 0 0 [([], [])] [[]] [[]] [5] [-1, 0, 1] [] =
      List.ofFn (fun i : Fin 1 =>
        lweCtResidues (tfheQuantLayer 1 1 0 0 bk0 ksk0 m0In (Vector.ofFn Fin.elim0))[i.val]) ∧
    tfheMLPResidues 1 0 1 1 0 0 0 0 [([], [])] [[]] [] [([0], 1)] =
      List.ofFn (fun i : Fin 1 => lweCtResidues (tfheMLP 1 1 0 0 bk0 ksk0 .nil cts1)[i.val]) ∧
    tfheMLPResidues 1 0 1 1 0 0 0 0 [([], [])] [[]]
      (quantMLPResidues 1 1 net0) [([0], 1)] =
      List.ofFn (fun i : Fin 1 => lweCtResidues (tfheMLP 1 1 0 0 bk0 ksk0 net0 cts1)[i.val]) ∧
    tfheLinearLayerResidues 1 0 6 [[-1]] [0] [([0], 1)] ≠
      List.ofFn (fun i : Fin 1 => lweCtResidues (tfheLinearLayer 6 nzL cts1)[i.val]) := by
  intro bk0 ksk0 ct1 cts1 zL nzL m0Out m0In net0
  have hct1 : lweCtResidues cts1[0] = ([0], 1) := by decide
  have hbk0 : bkResidues bk0 = [([], [])] := by decide
  have hksk0 : lweKSKResidues ksk0 = [[]] := by decide
  have hsep : (lweCtResidues (tfheLinearNeuron 6 ![-1] 0 cts1)).2 = 1 := by
    simp only [tfheLinearNeuron, lweAffineComb_eq_add_lweLinComb, lweLinComb, lweCtResidues,
      Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Nat.zero_div, Nat.cast_zero, mul_zero, cts1, Vector.getElem_ofFn, ct1]
    decide
  refine ⟨by
      simpa [hct1, zL] using tfheLinearLayerResidues_eq 6 zL cts1 (by simp [zL]),
    by simpa [zL] using quantActLUTResidues_eq 0 0 1 1 zL.act,
    by simpa [zL] using quantActLUTResidues_eq 2 0 1 1 zL.act,
    by
      simpa [hbk0, hksk0, hct1, nzL] using tfheQuantLayerResidues_eq 1 1 0 0 bk0 ksk0 nzL cts1,
    by
      simpa [hbk0, hksk0, hct1, m0Out] using tfheQuantLayerResidues_eq 1 1 0 0 bk0 ksk0 m0Out cts1,
    by
      simpa [hbk0, hksk0, m0In] using
        tfheQuantLayerResidues_eq 1 1 0 0 bk0 ksk0 m0In (Vector.ofFn Fin.elim0),
    by
      simpa [hbk0, hksk0, hct1, quantMLPResidues] using
        tfheMLPResidues_eq 1 1 0 0 bk0 ksk0 .nil cts1,
    by
      simpa [hbk0, hksk0, hct1] using tfheMLPResidues_eq 1 1 0 0 bk0 ksk0 net0 cts1,
    fun h => by
      have hb := congrArg (fun l => (l.getD 0 ([], 0)).2) h
      have hr : (tfheLinearLayerResidues 1 0 6 [[-1]] [0] [([0], 1)]).getD 0 ([], 0) = ([0], 0) :=
        by decide
      rw [hr, List.getD_ofFn_of_lt _ zero_lt_one] at hb
      simp only [tfheLinearLayer, Vector.getElem_ofFn, nzL] at hb
      exact absurd (hsep.symm.trans hb.symm) (by decide)⟩

end Cslib.Crypto.RLWE.TFHE
