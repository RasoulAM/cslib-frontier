/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Basic
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Succinct.GKP13.NandCircuit

import CslibFrontier.Computability.Circuit.Boolean.BalancedCode
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.AppendFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Homomorphic FHE evaluation and tagged BGG+14 policy circuits for GKP+13 succinct FE

Builds the two De Morgan circuit-compilation layers needed by the GKP+13 succinct public-key
functional encryption construction:

1. **Homomorphic FHE evaluation circuit (`singleOutCircuit`, `fheEvalOut`, `fheEvalCircuit`,
   `fheEvalCode`):** compiles any single output `o` of a multi-output De Morgan circuit
   `C : MultiBoolCircuit` via `Layered.compile` and replaces each layered NAND node by
   `GKP13.nandCircuit`, yielding a De Morgan circuit of depth
   `≤ 2 * C.circuit.depth * nandDepthBound kF pF` with exact raw-code agreement and uniform
   polynomial-time synthesis.
2. **Tagged BGG+14 KP-ABE policy circuits (`tagWidth`, `tagBits`, `attrLen`, `fheAttrPrefix`,
   `attrBits`, `policyMaxDepth`, `policyCircuit`, `policyCode`):** appends a logarithmic-width tag
   `(o, j, b)` of length `bitWidth outLen + bitWidth cW + 1` to the serialized `PrimeGSW`
   ciphertext attribute vector so a single BGG+14 master key pair supports all `outLen` garbled
   decryption circuits while isolating every inactive garbled-label encryption from every issued
   ABE key.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.singleOutCircuit`, `.fheEvalOut`:
  single-output projection of a `MultiBoolCircuit` and its homomorphic `PrimeGSW` evaluation.
* `Cslib.Crypto.Obfuscation.FE.GKP13.fheEvalCircuit`, `.fheEvalCode`: De Morgan Boolean circuit
  computing `fheEvalOut` and its uniform polynomial-time raw code generator.
* `Cslib.Crypto.Obfuscation.FE.GKP13.tagWidth`, `.tagBits`, `.attrLen`, `.fheAttrPrefix`,
  `.attrBits`, `.policyMaxDepth`, `.policyCircuit`, `.policyCode`: BGG+14 attribute layout and
  tagged policy-circuit family.

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.eval_fheEvalCircuit`, `.depth_fheEvalCircuit_le`,
  `.fheEvalCode_eq_code`, `.computableInPolyTime_fheEvalCode`, `.computableInPolyTime_fheEvalOut`:
  correctness, depth bound, code agreement, and polynomial-time synthesis of `fheEvalCircuit`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.eval_policyCircuit`, `.eval_policyCircuit_active`,
  `.eval_policyCircuit_inactive`, `.depth_policyCircuit_le`, `.policyCode_eq_code`,
  `.computableInPolyTime_policyCircuit`: correctness, active/inactive isolation, depth bound, and
  polynomial-time synthesis of `policyCircuit`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan, and
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* S. Goldwasser, Y. T. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (background; exact section locators are
  not audited here).
* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, base commit `fbc2742de5115cfc533e4e3d2b611c7b81d6e93e`):
  `CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/NandCircuit.lean`,
  `CslibFrontier/Crypto/Computational/Obfuscation/FE/CompactFE.lean`,
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/Basic.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/Layered/Compile/Correctness.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/Layered/Compile/PolyTime.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/BalancedCode.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/EncodingSize.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/WordConstant.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/WordConstant/PolyTime.lean`,
  `CslibFrontier/Computability/Circuit/Encoding/AppendFamily.lean`, and
  `CslibFrontier/Foundations/Data/List/Blocks.lean` (Samuel Schlesinger);
  with supporting imports from
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/List/Range.lean`
  (Erik Demaine, Samuel Schlesinger, Olivia Daniels),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`
  (Samuel Schlesinger, Erik Demaine), and
  `CslibFrontier/Foundations/Data/List/Lookup.lean` (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.Crypto.Homomorphic PrimeGSW
open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

/-! ### 1. Multi-output circuit projection and homomorphic FHE evaluation circuit -/

/-- Project output `o` of a `MultiBoolCircuit` to a single-output De Morgan circuit (falling back
to `falseWordCircuit` when `o ≥ C.numOutputs`). -/
def singleOutCircuit (C : MultiBoolCircuit) (o : ℕ) : Circuit signature C.numInputs 1 :=
  if ho : o < C.numOutputs then
    C.circuit.comapOutputs (fun _ : Fin 1 => ⟨o, ho⟩)
  else
    falseWordCircuit C.numInputs 1

private def singleOutCode (n m : ℕ) (code : Code) (o : ℕ) : Code :=
  if o < m then (code.1, [code.2.getD o 0]) else falseWordCode n 1

private theorem singleOutCode_eq_code (C : MultiBoolCircuit) (o : ℕ) :
    singleOutCode C.numInputs C.numOutputs C.circuit.code o = (singleOutCircuit C o).code := by
  unfold singleOutCode singleOutCircuit
  split_ifs with ho
  · refine Prod.ext rfl ?_
    simp only [Circuit.code, Circuit.comapOutputs, Function.comp_apply, List.ofFn_succ,
      List.ofFn_zero, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ho, ↓reduceDIte,
      Option.getD_some]
  · exact falseWordCode_eq_code C.numInputs 1

/-- Evaluating `singleOutCircuit C o` for `o < C.numOutputs` agrees with output `o` of `C`. -/
theorem eval_singleOutCircuit {C : MultiBoolCircuit} {o : ℕ} (ho : o < C.numOutputs)
    (x : BitString C.numInputs) :
    (singleOutCircuit C o).eval interpretation x 0 =
      C.circuit.eval interpretation x ⟨o, ho⟩ := by
  simp [singleOutCircuit, ho]

/-- Depth of `singleOutCircuit C o` is at most `C.circuit.depth` for every valid output index. -/
theorem depth_singleOutCircuit_le {C : MultiBoolCircuit} {o : ℕ} (ho : o < C.numOutputs) :
    (singleOutCircuit C o).depth ≤ C.circuit.depth := by
  have h1 : (C.circuit.comapOutputs (fun _ : Fin 1 => ⟨o, ho⟩)).depth =
      C.circuit.outputDepths ⟨o, ho⟩ := by
    unfold Circuit.depth
    simp [Fin.foldl_succ, Circuit.outputDepths, Circuit.comapOutputs]
  rw [singleOutCircuit, dite_eq_left ho, h1]
  exact C.circuit.outputDepths_le_depth ⟨o, ho⟩

/-- Homomorphic `PrimeGSW` evaluation of output `o` of `C` on serialized input ciphertexts. -/
@[expose] def fheEvalOut (k p : ℕ) (C : MultiBoolCircuit) (o : ℕ)
    (inputs : List (List Bool)) : List Bool :=
  PrimeGSW.evaluateCircuit k p ⟨C.numInputs, singleOutCircuit C o⟩ inputs

private theorem slotWire_lt {w cW : ℕ} {i : ℕ} (hi : i < w) (b : Fin cW) :
    i * cW + b.val < w * cW := by
  have h1 : (i + 1) * cW ≤ w * cW := Nat.mul_le_mul_right cW hi
  nlinarith [b.isLt]

private def selectSlotCircuit (k p w idx : ℕ) :
    Circuit signature (w * ciphertextWidth k p) (ciphertextWidth k p) :=
  if h : idx < w then
    Circuit.wiring signature fun b : Fin (ciphertextWidth k p) =>
      ⟨idx * ciphertextWidth k p + b.val, slotWire_lt h b⟩
  else
    falseWordCircuit (w * ciphertextWidth k p) (ciphertextWidth k p)

private def selectSlotCode (k p w idx : ℕ) : Code :=
  let cW := ciphertextWidth k p
  if idx < w then ([], (List.range cW).map fun b => idx * cW + b)
  else falseWordCode (w * cW) cW

private theorem selectSlotCode_eq_code (k p w idx : ℕ) :
    selectSlotCode k p w idx = (selectSlotCircuit k p w idx).code := by
  unfold selectSlotCode selectSlotCircuit
  split_ifs with h
  · refine Prod.ext rfl ?_
    simp [Circuit.code, Circuit.wiring, List.map_range_eq_ofFn]
  · exact falseWordCode_eq_code _ _

private theorem depth_selectSlotCircuit_of_lt {k p w idx : ℕ} (h : idx < w) :
    (selectSlotCircuit k p w idx).depth = 0 := by
  simp [selectSlotCircuit, h]

private theorem size_selectSlotCircuit_le (k p w idx : ℕ) :
    (selectSlotCircuit k p w idx).size ≤ 1 := by
  unfold selectSlotCircuit
  split_ifs <;> simp

private theorem eval_selectSlotCircuit {k p w idx : ℕ} (h : idx < w)
    {ws : List (List Bool)} (hlen : ws.length = w)
    (heach : ∀ v ∈ ws, v.length = ciphertextWidth k p) :
    List.ofFn ((selectSlotCircuit k p w idx).eval interpretation
        (ofList (w * ciphertextWidth k p) ws.flatten)) = ws.getD idx [] := by
  have hiLen : (ws.getD idx []).length = ciphertextWidth k p := by
    have hidx : idx < ws.length := hlen.symm ▸ h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact heach _ (List.getElem_mem hidx)
  refine List.ext_getElem (by rw [List.length_ofFn, hiLen]) fun b hb _ => ?_
  have hb' : b < ciphertextWidth k p := by simpa using hb
  simp only [selectSlotCircuit, h, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply,
    List.getElem_ofFn, ofList]
  rw [Cslib.ForMathlib.List.flatten_getD_of_length_eq ws (ciphertextWidth k p) heach idx b hb'
      false,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hiLen.symm ▸ hb'), Option.getD_some]

private def evalNodeCircuit (k p w : ℕ) :
    Layered.Node → Circuit signature (w * ciphertextWidth k p) (ciphertextWidth k p)
  | .const μ =>
    wordConstCircuit (w * ciphertextWidth k p)
      (ofList (ciphertextWidth k p) (constSerialized k p μ))
  | .copy i => selectSlotCircuit k p w i
  | .nand i j =>
    if h : i < w ∧ j < w then
      (nandCircuit k p).comp
        (Circuit.wiring signature (Fin.addCases
          (fun b : Fin (ciphertextWidth k p) =>
            ⟨i * ciphertextWidth k p + b.val, slotWire_lt h.1 b⟩)
          (fun b : Fin (ciphertextWidth k p) =>
            ⟨j * ciphertextWidth k p + b.val, slotWire_lt h.2 b⟩)))
    else
      falseWordCircuit (w * ciphertextWidth k p) (ciphertextWidth k p)

private def evalNodeCode (k p w : ℕ) : Layered.Node → Code
  | .const μ => wordConstBitsCode (w * ciphertextWidth k p) (constSerialized k p μ)
  | .copy i => selectSlotCode k p w i
  | .nand i j =>
    let cW := ciphertextWidth k p
    if i < w ∧ j < w then
      compCode (w * cW) (nandCode k p)
        ([], (List.range cW).map (fun b => i * cW + b) ++
          (List.range cW).map (fun b => j * cW + b))
    else
      falseWordCode (w * cW) cW

private theorem evalNodeCode_eq_code (k p w : ℕ) (node : Layered.Node) :
    evalNodeCode k p w node = (evalNodeCircuit k p w node).code := by
  cases node with
  | const μ =>
    exact wordConstBitsCode_eq_code _ (length_constSerialized k p μ)
  | copy i =>
    exact selectSlotCode_eq_code k p w i
  | nand i j =>
    simp only [evalNodeCode, evalNodeCircuit]
    split_ifs with h
    · have hwir : ([],
          (List.range (ciphertextWidth k p)).map (fun b => i * ciphertextWidth k p + b) ++
          (List.range (ciphertextWidth k p)).map (fun b => j * ciphertextWidth k p + b)) =
          (Circuit.wiring signature (Fin.addCases
            (fun b : Fin (ciphertextWidth k p) =>
              ⟨i * ciphertextWidth k p + b.val, slotWire_lt h.1 b⟩)
            (fun b : Fin (ciphertextWidth k p) =>
              ⟨j * ciphertextWidth k p + b.val, slotWire_lt h.2 b⟩))).code := by
        refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun t ht _ => ?_)
        simp only [Circuit.code, Circuit.wiring, List.getElem_ofFn, Function.comp_apply,
          Wire.toNat_input]
        have ht' : t < ciphertextWidth k p + ciphertextWidth k p := by
          simpa using ht
        by_cases hlt : t < ciphertextWidth k p
        · rw [List.getElem_append_left (by simpa using hlt)]
          simp only [List.getElem_map, List.getElem_range]
          have hcast : (⟨t, ht'⟩ :
              Fin (ciphertextWidth k p + ciphertextWidth k p)) =
              Fin.castAdd (ciphertextWidth k p) ⟨t, hlt⟩ := rfl
          rw [hcast, Fin.addCases_left]
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
          simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
          have hcast : (⟨t, ht'⟩ :
              Fin (ciphertextWidth k p + ciphertextWidth k p)) =
              Fin.natAdd (ciphertextWidth k p) ⟨t - ciphertextWidth k p, by omega⟩ :=
            Fin.ext (by
              simp
              omega)
          rw [hcast, Fin.addCases_right]
      rw [nandCode_eq_code, hwir, compCode_code]
    · exact falseWordCode_eq_code _ _

private theorem depth_evalNodeCircuit_le (k p w : ℕ) (node : Layered.Node) :
    (evalNodeCircuit k p w node).depth ≤ nandDepthBound k p := by
  cases node with
  | const μ =>
    simp only [evalNodeCircuit]
    have := depth_wordConstCircuit_le (w * ciphertextWidth k p)
      (ofList (ciphertextWidth k p) (constSerialized k p μ))
    unfold nandDepthBound
    omega
  | copy i =>
    simp only [evalNodeCircuit, selectSlotCircuit]
    split_ifs
    · simp
    · have := depth_falseWordCircuit_le (w * ciphertextWidth k p) (ciphertextWidth k p)
      unfold nandDepthBound
      omega
  | nand i j =>
    simp only [evalNodeCircuit]
    split_ifs with h
    · have hc := Circuit.depth_comp_le (nandCircuit k p)
        (Circuit.wiring signature (Fin.addCases
          (fun b : Fin (ciphertextWidth k p) =>
            ⟨i * ciphertextWidth k p + b.val, slotWire_lt h.1 b⟩)
          (fun b : Fin (ciphertextWidth k p) =>
            ⟨j * ciphertextWidth k p + b.val, slotWire_lt h.2 b⟩)))
      have hn := depth_nandCircuit_le k p
      simp only [Circuit.depth_wiring] at hc
      omega
    · have := depth_falseWordCircuit_le (w * ciphertextWidth k p) (ciphertextWidth k p)
      unfold nandDepthBound
      omega

private theorem size_evalNodeCircuit_le (k p w : ℕ) (node : Layered.Node) :
    (evalNodeCircuit k p w node).size ≤ max 2 (nandCircuit k p).size := by
  cases node with
  | const μ => simp [evalNodeCircuit, wordConstCircuit]
  | copy i => exact (size_selectSlotCircuit_le k p w i).trans (by omega)
  | nand i j =>
    simp only [evalNodeCircuit]
    split_ifs <;> simp [Circuit.size_comp, Circuit.size_wiring]

private theorem eval_evalNodeCircuit {k p w : ℕ} {node : Layered.Node} (hvalid : node.Valid w)
    {ws : List (List Bool)} (hlen : ws.length = w)
    (heach : ∀ v ∈ ws, v.length = ciphertextWidth k p) :
    List.ofFn ((evalNodeCircuit k p w node).eval interpretation
        (ofList (w * ciphertextWidth k p) ws.flatten)) =
      PrimeGSW.evaluateNode k p ws node := by
  cases node with
  | const μ =>
    simp [evalNodeCircuit, eval_wordConstCircuit, PrimeGSW.evaluateNode,
      ofFn_ofList (length_constSerialized k p μ)]
  | copy i =>
    have hiLen : (ws.getD i []).length = ciphertextWidth k p := by
      have hi : i < ws.length := hlen.symm ▸ hvalid
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact heach _ (List.getElem_mem hi)
    rw [evalNodeCircuit, eval_selectSlotCircuit hvalid hlen heach, PrimeGSW.evaluateNode,
      List.take_of_length_le hiLen.le]
  | nand i j =>
    have hl : (ws.getD i []).length = ciphertextWidth k p := by
      have hi : i < ws.length := hlen.symm ▸ hvalid.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact heach _ (List.getElem_mem hi)
    have hr : (ws.getD j []).length = ciphertextWidth k p := by
      have hj : j < ws.length := hlen.symm ▸ hvalid.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact heach _ (List.getElem_mem hj)
    have hpair : (ofList (w * ciphertextWidth k p) ws.flatten ∘ Fin.addCases
        (fun b : Fin (ciphertextWidth k p) =>
          ⟨i * ciphertextWidth k p + b.val, slotWire_lt hvalid.1 b⟩)
        (fun b : Fin (ciphertextWidth k p) =>
          ⟨j * ciphertextWidth k p + b.val, slotWire_lt hvalid.2 b⟩)) =
        ofList (ciphertextWidth k p + ciphertextWidth k p) (ws.getD i [] ++ ws.getD j []) := by
      rw [ofList_append hl hr]
      funext idx
      refine Fin.addCases (fun b => ?_) (fun b => ?_) idx
      · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, ofList]
        exact Cslib.ForMathlib.List.flatten_getD_of_length_eq ws (ciphertextWidth k p) heach i
          b.val b.isLt false
      · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, ofList]
        exact Cslib.ForMathlib.List.flatten_getD_of_length_eq ws (ciphertextWidth k p) heach j
          b.val b.isLt false
    simp only [evalNodeCircuit, PrimeGSW.evaluateNode]
    rw [dite_eq_left (show i < w ∧ j < w from hvalid), Circuit.eval_comp, Circuit.eval_wiring,
      hpair, eval_nandCircuit k p _ _ hl hr]

private def evalLayerCircuit (k p w : ℕ) (layer : List Layered.Node) :
    Circuit signature (w * ciphertextWidth k p) (layer.length * ciphertextWidth k p) :=
  Circuit.appendFamily fun j : Fin layer.length => evalNodeCircuit k p w layer[j]

private def evalLayerCode (k p w : ℕ) (layer : List Layered.Node) : Code :=
  appendCodes (w * ciphertextWidth k p) (layer.map (evalNodeCode k p w))

private theorem evalLayerCode_eq_code (k p w : ℕ) (layer : List Layered.Node) :
    evalLayerCode k p w layer = (evalLayerCircuit k p w layer).code := by
  rw [evalLayerCircuit, Circuit.code_appendFamily, evalLayerCode]
  refine congrArg (appendCodes _) (List.ext_getElem (by simp) fun j hj _ => ?_)
  have hj' : j < layer.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_ofFn]
  exact evalNodeCode_eq_code k p w layer[j]

private theorem depth_evalLayerCircuit_le (k p w : ℕ) (layer : List Layered.Node) :
    (evalLayerCircuit k p w layer).depth ≤ nandDepthBound k p :=
  Circuit.depth_appendFamily_le _ fun j => depth_evalNodeCircuit_le k p w layer[j]

private theorem size_evalLayerCircuit_le (k p w : ℕ) (layer : List Layered.Node) :
    (evalLayerCircuit k p w layer).size ≤ layer.length * max 2 (nandCircuit k p).size := by
  rw [evalLayerCircuit, Circuit.size_appendFamily]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    size_evalNodeCircuit_le k p w layer[j]).trans_eq (by simp)

private theorem eval_evalLayerCircuit {k p w : ℕ} {layer : List Layered.Node}
    (hvalid : ∀ node ∈ layer, node.Valid w) {ws : List (List Bool)} (hlen : ws.length = w)
    (heach : ∀ v ∈ ws, v.length = ciphertextWidth k p) :
    List.ofFn ((evalLayerCircuit k p w layer).eval interpretation
        (ofList (w * ciphertextWidth k p) ws.flatten)) =
      (PrimeGSW.evaluateLayer k p ws layer).flatten := by
  rw [evalLayerCircuit, Circuit.ofFn_eval_appendFamily, PrimeGSW.evaluateLayer]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun j hj _ => ?_)
  simp only [List.getElem_ofFn, List.getElem_map]
  exact eval_evalNodeCircuit (hvalid _ (List.getElem_mem (by simpa using hj))) hlen heach

private theorem length_evaluateNode_eq {k p w : ℕ} {node : Layered.Node} (hvalid : node.Valid w)
    {ws : List (List Bool)} (hlen : ws.length = w)
    (heach : ∀ v ∈ ws, v.length = ciphertextWidth k p) :
    (PrimeGSW.evaluateNode k p ws node).length = ciphertextWidth k p := by
  rw [← eval_evalNodeCircuit hvalid hlen heach, List.length_ofFn]

private def evalLayersCircuitAux (k p n : ℕ) :
    (w : ℕ) → Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p) →
    (layers : List (List Layered.Node)) →
    Circuit signature (n * ciphertextWidth k p)
      (Layered.outputWidth w layers * ciphertextWidth k p)
  | _, acc, [] => acc
  | w, acc, layer :: rest =>
    evalLayersCircuitAux k p n layer.length ((evalLayerCircuit k p w layer).comp acc) rest

private def evalLayersCodeStep (k p n : ℕ) (state : ℕ × Code) (layer : List Layered.Node) :
    ℕ × Code :=
  (layer.length, compCode (n * ciphertextWidth k p) (evalLayerCode k p state.1 layer) state.2)

private def evalLayersCode (k p n : ℕ) (layers : List (List Layered.Node)) : ℕ × Code :=
  layers.foldl (evalLayersCodeStep k p n) (n, ([], List.range (n * ciphertextWidth k p)))

private theorem code_evalLayersCircuitAux_append (k p n w : ℕ)
    (acc : Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p))
    (ls : List (List Layered.Node)) (layer : List Layered.Node) :
    (evalLayersCircuitAux k p n w acc (ls ++ [layer])).code =
      compCode (n * ciphertextWidth k p)
        (evalLayerCode k p (Layered.outputWidth w ls) layer)
        (evalLayersCircuitAux k p n w acc ls).code := by
  induction ls generalizing w acc with
  | nil =>
    simp [evalLayersCircuitAux, Layered.outputWidth, evalLayerCode_eq_code, Circuit.code_comp]
  | cons l rest ih =>
    exact ih l.length ((evalLayerCircuit k p w l).comp acc)

private theorem evalLayersCode_eq_aux (k p n : ℕ) (layers : List (List Layered.Node)) :
    evalLayersCode k p n layers =
      (Layered.outputWidth n layers,
        (evalLayersCircuitAux k p n n (Circuit.wiring signature id) layers).code) := by
  have hgen : ∀ (w : ℕ)
      (acc : Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p))
      (ls : List (List Layered.Node)),
      ls.foldl (evalLayersCodeStep k p n) (w, acc.code) =
        (Layered.outputWidth w ls, (evalLayersCircuitAux k p n w acc ls).code) := by
    intro w acc ls
    induction ls generalizing w acc with
    | nil => rfl
    | cons l rest ih =>
      simp only [List.foldl_cons, evalLayersCodeStep, evalLayersCircuitAux, Layered.outputWidth]
      rw [evalLayerCode_eq_code, compCode_code]
      exact ih l.length ((evalLayerCircuit k p w l).comp acc)
  simpa [evalLayersCode, Circuit.code_wiring_id] using
    hgen n (Circuit.wiring signature id) layers

private theorem depth_evalLayersCircuitAux_le (k p n w : ℕ)
    (acc : Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p))
    (layers : List (List Layered.Node)) :
    (evalLayersCircuitAux k p n w acc layers).depth ≤
      acc.depth + layers.length * nandDepthBound k p := by
  induction layers generalizing w acc with
  | nil => simp [evalLayersCircuitAux]
  | cons l rest ih =>
    have h1 := ih l.length ((evalLayerCircuit k p w l).comp acc)
    have h2 := Circuit.depth_comp_le (evalLayerCircuit k p w l) acc
    have h3 := depth_evalLayerCircuit_le k p w l
    change (evalLayersCircuitAux k p n l.length ((evalLayerCircuit k p w l).comp acc) rest).depth ≤
      acc.depth + (rest.length + 1) * nandDepthBound k p
    rw [Nat.succ_mul]
    omega

private theorem size_evalLayersCircuitAux_le (k p n w : ℕ)
    (acc : Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p))
    (layers : List (List Layered.Node)) :
    (evalLayersCircuitAux k p n w acc layers).size ≤
      acc.size + (layers.map List.length).sum * max 2 (nandCircuit k p).size := by
  induction layers generalizing w acc with
  | nil => simp [evalLayersCircuitAux]
  | cons l rest ih =>
    have h1 := ih l.length ((evalLayerCircuit k p w l).comp acc)
    have h2 := size_evalLayerCircuit_le k p w l
    simp only [evalLayersCircuitAux, Circuit.size_comp, List.map_cons, List.sum_cons,
      Nat.add_mul] at h1 ⊢
    omega

private theorem eval_evalLayersCircuitAux {k p n w : ℕ}
    (acc : Circuit signature (n * ciphertextWidth k p) (w * ciphertextWidth k p))
    (x : BitString (n * ciphertextWidth k p)) {ws : List (List Bool)}
    (hlen : ws.length = w) (heach : ∀ v ∈ ws, v.length = ciphertextWidth k p)
    (hacc : List.ofFn (acc.eval interpretation x) = ws.flatten)
    {layers : List (List Layered.Node)} (hwf : Layered.WellFormed w layers) :
    List.ofFn ((evalLayersCircuitAux k p n w acc layers).eval interpretation x) =
      (PrimeGSW.evaluateLayers k p ws layers).flatten ∧
    (PrimeGSW.evaluateLayers k p ws layers).length = Layered.outputWidth w layers ∧
    ∀ v ∈ PrimeGSW.evaluateLayers k p ws layers, v.length = ciphertextWidth k p := by
  induction layers generalizing w acc ws with
  | nil => exact ⟨hacc, hlen, heach⟩
  | cons l rest ih =>
    have hacc' : List.ofFn (((evalLayerCircuit k p w l).comp acc).eval interpretation x) =
        (PrimeGSW.evaluateLayer k p ws l).flatten := by
      have hflat : acc.eval interpretation x = ofList (w * ciphertextWidth k p) ws.flatten := by
        rw [← hacc, ofList_ofFn]
      rw [Circuit.eval_comp, hflat]
      exact eval_evalLayerCircuit hwf.1 hlen heach
    have hlen' : (PrimeGSW.evaluateLayer k p ws l).length = l.length := by
      simp [PrimeGSW.evaluateLayer]
    have heach' : ∀ v ∈ PrimeGSW.evaluateLayer k p ws l, v.length = ciphertextWidth k p := by
      intro v hv
      obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp hv
      exact length_evaluateNode_eq (hwf.1 node hnode) hlen heach
    simpa [evalLayersCircuitAux, PrimeGSW.evaluateLayers, Layered.outputWidth] using
      ih ((evalLayerCircuit k p w l).comp acc) hlen' heach' hacc' hwf.2

/-- Explicit De Morgan Boolean circuit computing `fheEvalOut k p C o` on `C.numInputs` serialized
`PrimeGSW` ciphertexts. -/
def fheEvalCircuit (k p : ℕ) (C : MultiBoolCircuit) (o : ℕ) :
    Circuit signature (C.numInputs * ciphertextWidth k p) (ciphertextWidth k p) :=
  let compiled := Layered.compile C.numInputs (singleOutCircuit C o).code
  let layersC := evalLayersCircuitAux k p C.numInputs C.numInputs
    (Circuit.wiring signature id) compiled.1
  (selectSlotCircuit k p (Layered.outputWidth C.numInputs compiled.1) (compiled.2.headD 0)).comp
    layersC

/-- Raw code generator for `fheEvalCircuit`. -/
def fheEvalCode (k p : ℕ) (C : MultiBoolCircuit) (o : ℕ) : Code :=
  let compiled := Layered.compile C.numInputs
    (singleOutCode C.numInputs C.numOutputs C.circuit.code o)
  let layersRes := evalLayersCode k p C.numInputs compiled.1
  compCode (C.numInputs * ciphertextWidth k p)
    (selectSlotCode k p layersRes.1 (compiled.2.headD 0)) layersRes.2

/-- Exact raw-code agreement between `fheEvalCode` and `(fheEvalCircuit ...).code`. -/
theorem fheEvalCode_eq_code (k p : ℕ) (C : MultiBoolCircuit) (o : ℕ) :
    fheEvalCode k p C o = (fheEvalCircuit k p C o).code := by
  unfold fheEvalCode fheEvalCircuit
  dsimp only
  rw [singleOutCode_eq_code, evalLayersCode_eq_aux, selectSlotCode_eq_code, compCode_code]

/-- Exact bitwise agreement between `fheEvalCircuit k p C o` and `fheEvalOut k p C o` on all
well-sized serialized input ciphertexts. -/
theorem eval_fheEvalCircuit (k p : ℕ) (C : MultiBoolCircuit) (o : ℕ)
    {inputs : List (List Bool)} (hlen : inputs.length = C.numInputs)
    (heach : ∀ ct ∈ inputs, ct.length = ciphertextWidth k p) :
    List.ofFn ((fheEvalCircuit k p C o).eval interpretation
        (ofList (C.numInputs * ciphertextWidth k p) inputs.flatten)) =
      fheEvalOut k p C o inputs := by
  unfold fheEvalCircuit fheEvalOut PrimeGSW.evaluateCircuit
  dsimp only
  set c := singleOutCircuit C o
  set compiled := Layered.compile C.numInputs c.code
  have hwf : Layered.WellFormed C.numInputs compiled.1 := Layered.wellFormed_compile c
  have hflat : inputs.flatten.length = C.numInputs * ciphertextWidth k p := by
    simp [List.length_flatten, List.map_eq_replicate_iff.mpr heach, hlen]
  have hacc0 : List.ofFn ((Circuit.wiring signature (id : Fin (C.numInputs * ciphertextWidth k p) →
      Fin (C.numInputs * ciphertextWidth k p))).eval interpretation
        (ofList (C.numInputs * ciphertextWidth k p) inputs.flatten)) = inputs.flatten := by
    simp [ofFn_ofList hflat]
  have ⟨hev, hlenOut, heachOut⟩ := eval_evalLayersCircuitAux
    (Circuit.wiring signature id) (ofList (C.numInputs * ciphertextWidth k p) inputs.flatten)
    hlen heach hacc0 hwf
  have houtValid : compiled.2.headD 0 < Layered.outputWidth C.numInputs compiled.1 := by
    have hmem : compiled.2.headD 0 ∈ compiled.2 := by
      have hlen1 : compiled.2.length = 1 := by simp [compiled, Circuit.code]
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
      rw [hw]
      simp
    exact Layered.outputs_valid_compile c _ hmem
  have hmid : (evalLayersCircuitAux k p C.numInputs C.numInputs (Circuit.wiring signature id)
      compiled.1).eval interpretation (ofList (C.numInputs * ciphertextWidth k p) inputs.flatten) =
      ofList (Layered.outputWidth C.numInputs compiled.1 * ciphertextWidth k p)
        (PrimeGSW.evaluateLayers k p inputs compiled.1).flatten := by
    rw [← hev, ofList_ofFn]
  rw [Circuit.eval_comp, hmid]
  exact eval_selectSlotCircuit houtValid hlenOut heachOut

/-- Explicit depth bound for `fheEvalCircuit k p C o`: at most
`2 * C.circuit.depth * nandDepthBound k p` for every valid output index `o < C.numOutputs`. -/
theorem depth_fheEvalCircuit_le (k p : ℕ) (C : MultiBoolCircuit) {o : ℕ} (ho : o < C.numOutputs) :
    (fheEvalCircuit k p C o).depth ≤ 2 * C.circuit.depth * nandDepthBound k p := by
  unfold fheEvalCircuit
  dsimp only
  set c := singleOutCircuit C o
  set compiled := Layered.compile C.numInputs c.code
  have houtValid : compiled.2.headD 0 < Layered.outputWidth C.numInputs compiled.1 := by
    have hmem : compiled.2.headD 0 ∈ compiled.2 := by
      have hlen1 : compiled.2.length = 1 := by simp [compiled, Circuit.code]
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
      rw [hw]
      simp
    exact Layered.outputs_valid_compile c _ hmem
  have hcomp := Circuit.depth_comp_le
    (selectSlotCircuit k p (Layered.outputWidth C.numInputs compiled.1) (compiled.2.headD 0))
    (evalLayersCircuitAux k p C.numInputs C.numInputs (Circuit.wiring signature id) compiled.1)
  have hsel := depth_selectSlotCircuit_of_lt (k := k) (p := p) houtValid
  have hlay := depth_evalLayersCircuitAux_le k p C.numInputs C.numInputs
    (Circuit.wiring signature id) compiled.1
  have hlen : compiled.1.length = 2 * c.depth := Layered.length_compile c
  have hd : c.depth ≤ C.circuit.depth := depth_singleOutCircuit_le ho
  have hmul : compiled.1.length * nandDepthBound k p ≤
      2 * C.circuit.depth * nandDepthBound k p := by
    rw [hlen]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Circuit.depth_wiring, Nat.zero_add] at hlay
  omega

/-! ### 2. Tagged BGG+14 KP-ABE attribute layout and policy circuits -/

/-- Bit width of the logarithmic `(o, j, b)` tag appended to the BGG+14 attribute vector. -/
@[expose] def tagWidth (outLen cW : ℕ) : ℕ :=
  bitWidth outLen + bitWidth cW + 1

/-- Canonical fixed-width bit encoding of `(o, j, b)` of length `tagWidth outLen cW`. -/
@[expose] def tagBits (outLen cW o j : ℕ) (b : Bool) : List Bool :=
  lowBits (bitWidth outLen) o ++ lowBits (bitWidth cW) j ++ [b]

/-- `tagBits` always has length `tagWidth outLen cW`. -/
@[simp] theorem length_tagBits (outLen cW o j : ℕ) (b : Bool) :
    (tagBits outLen cW o j b).length = tagWidth outLen cW := by
  simp [tagBits, tagWidth, length_lowBits, Nat.add_assoc]

/-- `tagBits` is injective on triples `(o, j, b)` with `o < outLen` and `j < cW`. -/
theorem tagBits_eq_iff {outLen cW o₁ o₂ j₁ j₂ : ℕ} {b₁ b₂ : Bool}
    (ho₁ : o₁ < outLen) (ho₂ : o₂ < outLen) (hj₁ : j₁ < cW) (hj₂ : j₂ < cW) :
    tagBits outLen cW o₁ j₁ b₁ = tagBits outLen cW o₂ j₂ b₂ ↔
      o₁ = o₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h1 := List.append_inj h (by simp [length_lowBits])
    have h2 := List.append_inj h1.1 (by simp [length_lowBits])
    have hb : b₁ = b₂ := by simpa using h1.2
    have hnat : ∀ (N x y : ℕ), x < N → y < N → lowBits (bitWidth N) x = lowBits (bitWidth N) y →
        x = y := fun N x y hx hy heq => by
      apply Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < bitWidth N
      · have hget := congrArg (fun l => l.getD t false) heq
        simpa [lowBits_eq_ofFn, List.getD_eq_getElem?_getD, ht] using hget
      · have hx' : x < 2 ^ t := lt_of_lt_of_le (lt_trans hx (lt_pow_bitWidth N))
          (Nat.pow_le_pow_right (by decide) (by omega))
        have hy' : y < 2 ^ t := lt_of_lt_of_le (lt_trans hy (lt_pow_bitWidth N))
          (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hx', Nat.testBit_lt_two_pow hy']
    exact ⟨hnat outLen o₁ o₂ ho₁ ho₂ h2.1, hnat cW j₁ j₂ hj₁ hj₂ h2.2, hb⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Total BGG+14 attribute bit length: `msgLen` serialized `PrimeGSW` ciphertexts plus the
logarithmic `(o, j, b)` tag. -/
abbrev attrLen (kF pF msgLen outLen : ℕ) : ℕ :=
  msgLen * ciphertextWidth kF pF + tagWidth outLen (ciphertextWidth kF pF)

/-- Fixed-length serialized FHE ciphertext block of length `msgLen * ciphertextWidth kF pF`. -/
@[expose] def fheAttrPrefix (kF pF msgLen : ℕ) (fheCts : List (List Bool)) : List Bool :=
  let cW := ciphertextWidth kF pF
  ((List.range msgLen).map fun i =>
    (fheCts.getD i []).take cW ++ List.replicate (cW - (fheCts.getD i []).length) false).flatten

/-- `fheAttrPrefix` always has length `msgLen * ciphertextWidth kF pF`. -/
@[simp] theorem length_fheAttrPrefix (kF pF msgLen : ℕ) (fheCts : List (List Bool)) :
    (fheAttrPrefix kF pF msgLen fheCts).length = msgLen * ciphertextWidth kF pF := by
  have heach : ∀ v ∈ ((List.range msgLen).map fun i =>
      (fheCts.getD i []).take (ciphertextWidth kF pF) ++
        List.replicate (ciphertextWidth kF pF - (fheCts.getD i []).length) false),
      v.length = ciphertextWidth kF pF := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp only [List.length_append, List.length_take, List.length_replicate]
    omega
  rw [fheAttrPrefix, List.length_flatten, List.map_eq_replicate_iff.mpr heach]
  simp

/-- On well-sized input ciphertexts, `fheAttrPrefix` equals `fheCts.flatten`. -/
theorem fheAttrPrefix_eq_flatten {kF pF msgLen : ℕ} {fheCts : List (List Bool)}
    (hlen : fheCts.length = msgLen) (heach : ∀ ct ∈ fheCts, ct.length = ciphertextWidth kF pF) :
    fheAttrPrefix kF pF msgLen fheCts = fheCts.flatten := by
  unfold fheAttrPrefix
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
  have hi' : i < fheCts.length := by
    simp at hi
    omega
  have hct : fheCts[i].length = ciphertextWidth kF pF := heach _ (List.getElem_mem hi')
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some, hct, Nat.sub_self, List.replicate_zero,
    List.append_nil]
  exact List.take_of_length_le hct.le

/-- Full BGG+14 attribute bit vector for `fheCts` and tag `(o, j, b)`. -/
@[expose] def attrBits (kF pF msgLen outLen : ℕ) (fheCts : List (List Bool))
    (o j : ℕ) (b : Bool) : List Bool :=
  fheAttrPrefix kF pF msgLen fheCts ++ tagBits outLen (ciphertextWidth kF pF) o j b

/-- `attrBits` always has length `attrLen kF pF msgLen outLen`. -/
@[simp] theorem length_attrBits (kF pF msgLen outLen : ℕ) (fheCts : List (List Bool))
    (o j : ℕ) (b : Bool) :
    (attrBits kF pF msgLen outLen fheCts o j b).length = attrLen kF pF msgLen outLen := by
  simp [attrBits, attrLen]

private def andGate2 : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate Op.and ![0, 1]

private def andGate2Code : Code :=
  ([(.and, [0, 1])], [2])

private theorem andGate2Code_eq_code : andGate2Code = andGate2.code := rfl

private theorem eval_andGate2 (a b : BitString 1) :
    andGate2.eval interpretation (Fin.append a b) 0 = (a 0 && b 0) := by
  rw [andGate2]
  simp only [Circuit.eval_oneGate, interpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]

private def trueWord1 (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (Op.const true) Fin.elim0

private def trueWord1Code (n : ℕ) : Code :=
  ([(.const true, [])], [n])

private theorem eval_balanced_andGate2 {n : ℕ} (leaves : List (Circuit signature n 1))
    (x : BitString n) :
    (Circuit.balanced andGate2 (trueWord1 n) leaves).eval interpretation x 0 = true ↔
      ∀ C ∈ leaves, C.eval interpretation x 0 = true := by
  rw [Circuit.eval_balanced]
  exact List.balancedFold_induction
    (op := fun u v => andGate2.eval interpretation (Fin.append u v))
    (e := (trueWord1 n).eval interpretation x)
    (f := fun C => C.eval interpretation x)
    (p := fun l (v : BitString 1) => v 0 = true ↔ ∀ C ∈ l, C.eval interpretation x 0 = true)
    (by simp [trueWord1, interpretation])
    (fun C => by simp)
    (fun l₁ l₂ u v _ _ ih₁ ih₂ => by
      rw [eval_andGate2, Bool.and_eq_true, ih₁, ih₂]
      simp [or_imp, forall_and]) leaves

private def tagLitCircuit (fheLen tW : ℕ) (target : List Bool) (idx : Fin tW) :
    Circuit signature (fheLen + tW) 1 :=
  if target.getD idx.val false then
    Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd fheLen idx
  else
    Circuit.oneGate Op.not ![Fin.natAdd fheLen idx]

private def tagMatchCircuit (fheLen tW : ℕ) (target : List Bool) :
    Circuit signature (fheLen + tW) 1 :=
  Circuit.balanced andGate2 (trueWord1 (fheLen + tW))
    (List.ofFn fun idx : Fin tW => tagLitCircuit fheLen tW target idx)

private def tagMatchCode (fheLen tW : ℕ) (target : List Bool) : Code :=
  balancedCode (fheLen + tW) andGate2Code (trueWord1Code (fheLen + tW))
    ((List.range tW).map fun idx =>
      if target.getD idx false then ([], [fheLen + idx])
      else ([(.not, [fheLen + idx])], [fheLen + tW]))

private theorem tagMatchCode_eq_code (fheLen tW : ℕ) (target : List Bool) :
    tagMatchCode fheLen tW target = (tagMatchCircuit fheLen tW target).code := by
  have hmap : ((List.range tW).map fun idx =>
      if target.getD idx false then ([], [fheLen + idx])
      else ([(.not, [fheLen + idx])], [fheLen + tW])) =
      (List.ofFn fun idx : Fin tW => tagLitCircuit fheLen tW target idx).map Circuit.code := by
    rw [List.map_ofFn, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun idx => ?_)
    simp only [Function.comp_apply, tagLitCircuit]
    split_ifs <;> rfl
  unfold tagMatchCode tagMatchCircuit
  rw [andGate2Code_eq_code, show trueWord1Code (fheLen + tW) = (trueWord1 (fheLen + tW)).code
    from rfl, hmap, balancedCode_eq_code]

private theorem eval_tagMatchCircuit {fheLen tW : ℕ} (target : List Bool)
    (htLen : target.length = tW) (pre tag : List Bool)
    (hpre : pre.length = fheLen) (htag : tag.length = tW) :
    (tagMatchCircuit fheLen tW target).eval interpretation
        (ofList (fheLen + tW) (pre ++ tag)) 0 = decide (tag = target) := by
  rw [ofList_append hpre htag]
  apply Bool.eq_iff_iff.mpr
  rw [tagMatchCircuit, eval_balanced_andGate2, decide_eq_true_iff]
  constructor
  · intro hall
    refine List.ext_getElem (htag.trans htLen.symm) fun i hi _ => ?_
    have hi' : i < tW := htag ▸ hi
    have hC := hall _ (List.mem_ofFn.mpr ⟨⟨i, hi'⟩, rfl⟩)
    unfold tagLitCircuit at hC
    have hti : target.getD i false = target[i]'(htLen.symm ▸ hi') := by
      simp [List.getD_eq_getElem?_getD, htLen.symm ▸ hi']
    have hgi : (Fin.append (ofList fheLen pre) (ofList tW tag)) (Fin.natAdd fheLen ⟨i, hi'⟩) =
        tag[i]'hi := by
      rw [Fin.append_right]
      simp [ofList, hi]
    cases hb : target.getD i false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate, interpretation,
        Matrix.cons_val_zero, hgi, Bool.not_eq_true'] at hC
      rw [← hti, hb, hC]
    · simp only [hb, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply, hgi] at hC
      rw [← hti, hb, hC]
  · rintro rfl C hC
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hC
    unfold tagLitCircuit
    have hgi : (Fin.append (ofList fheLen pre) (ofList tW tag)) (Fin.natAdd fheLen idx) =
        tag.getD idx.val false := by
      rw [Fin.append_right]
      rfl
    cases hb : tag.getD idx.val false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate, interpretation,
        Matrix.cons_val_zero, hgi, Bool.not_false]
    · simp only [hb, ↓reduceIte, Circuit.eval_wiring, Function.comp_apply, hgi]

private theorem depth_tagMatchCircuit_le (fheLen tW : ℕ) (target : List Bool) :
    (tagMatchCircuit fheLen tW target).depth ≤ 1 + Nat.clog 2 tW := by
  have h := Circuit.depth_balanced_le_max andGate2 (trueWord1 (fheLen + tW))
    (l := List.ofFn fun idx : Fin tW => tagLitCircuit fheLen tW target idx) (D := 1) (by
      intro C hC
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hC
      unfold tagLitCircuit
      split_ifs <;> simp)
  have hand : andGate2.depth ≤ 1 := by simp [andGate2]
  have hunit : (trueWord1 (fheLen + tW)).depth ≤ 1 := by simp [trueWord1]
  simp only [List.length_ofFn] at h
  have hmul : andGate2.depth * Nat.clog 2 tW ≤ Nat.clog 2 tW := by
    simpa using Nat.mul_le_mul_right (Nat.clog 2 tW) hand
  unfold tagMatchCircuit
  omega

private def fheBitStageCircuit (kF pF outLen : ℕ) (C : MultiBoolCircuit) (o j : ℕ) (b : Bool) :
    Circuit signature (attrLen kF pF C.numInputs outLen) 1 :=
  let cW := ciphertextWidth kF pF
  let fheLen := C.numInputs * cW
  let tW := tagWidth outLen cW
  let proj : Circuit signature (fheLen + tW) fheLen :=
    Circuit.wiring signature fun idx : Fin fheLen => Fin.castAdd tW idx
  if hj : j < cW then
    let sel : Circuit signature cW 1 :=
      if b then Circuit.wiring signature fun _ : Fin 1 => ⟨j, hj⟩
      else Circuit.oneGate Op.not ![⟨j, hj⟩]
    sel.comp ((fheEvalCircuit kF pF C o).comp proj)
  else
    falseWordCircuit (fheLen + tW) 1

private def fheBitStageCode (kF pF outLen : ℕ) (C : MultiBoolCircuit) (o j : ℕ) (b : Bool) :
    Code :=
  let cW := ciphertextWidth kF pF
  let fheLen := C.numInputs * cW
  let aLen := fheLen + tagWidth outLen cW
  if j < cW then
    let selCode : Code := if b then ([], [j]) else ([(.not, [j])], [cW])
    compCode aLen selCode (compCode aLen (fheEvalCode kF pF C o) ([], List.range fheLen))
  else
    falseWordCode aLen 1

private theorem fheBitStageCode_eq_code (kF pF outLen : ℕ) (C : MultiBoolCircuit)
    (o j : ℕ) (b : Bool) :
    fheBitStageCode kF pF outLen C o j b = (fheBitStageCircuit kF pF outLen C o j b).code := by
  unfold fheBitStageCode fheBitStageCircuit
  dsimp only
  by_cases hj : j < ciphertextWidth kF pF
  · rw [ite_eq_left hj, dite_eq_left hj]
    have hproj : ([], List.range (C.numInputs * ciphertextWidth kF pF)) =
        (Circuit.wiring signature fun idx : Fin (C.numInputs * ciphertextWidth kF pF) =>
          Fin.castAdd (tagWidth outLen (ciphertextWidth kF pF)) idx).code := by
      refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun t ht _ => ?_)
      simp [Circuit.code, Circuit.wiring]
    have hsel : (if b then ([], [j]) else ([(.not, [j])], [ciphertextWidth kF pF])) =
        (if b then Circuit.wiring signature fun _ : Fin 1 => (⟨j, hj⟩ : Fin (ciphertextWidth kF pF))
          else Circuit.oneGate Op.not ![(⟨j, hj⟩ : Fin (ciphertextWidth kF pF))]).code := by
      cases b <;> rfl
    rw [fheEvalCode_eq_code, hproj, hsel, compCode_code, compCode_code]
  · rw [ite_eq_right hj, dite_eq_right hj]
    exact falseWordCode_eq_code _ _

/-- Explicit depth bound for `policyCircuit kF pF outLen C o j b` for circuits of depth at most
`maxDepth`. -/
@[expose] def policyMaxDepth (kF pF outLen maxDepth : ℕ) : ℕ :=
  max (2 * maxDepth * nandDepthBound kF pF + 1)
    (1 + Nat.clog 2 (tagWidth outLen (ciphertextWidth kF pF))) + 1

/-- Tagged BGG+14 KP-ABE policy circuit for output `o`, ciphertext bit `j`, and target bit `b`:
evaluates to `true` iff the attribute tag matches `(o, j, b)` and bit `j` of the homomorphically
evaluated ciphertext `fheEvalOut kF pF C o` equals `b`. -/
def policyCircuit (kF pF outLen : ℕ) (C : MultiBoolCircuit) (o j : ℕ) (b : Bool) :
    Circuit signature (attrLen kF pF C.numInputs outLen) 1 :=
  let cW := ciphertextWidth kF pF
  let fheLen := C.numInputs * cW
  let tW := tagWidth outLen cW
  andGate2.comp ((fheBitStageCircuit kF pF outLen C o j b).append
    (tagMatchCircuit fheLen tW (tagBits outLen cW o j b)))

/-- Raw code generator for `policyCircuit`. -/
def policyCode (kF pF outLen : ℕ) (C : MultiBoolCircuit) (o j : ℕ) (b : Bool) : Code :=
  let cW := ciphertextWidth kF pF
  let fheLen := C.numInputs * cW
  let tW := tagWidth outLen cW
  let aLen := fheLen + tW
  compCode aLen andGate2Code
    (appendCode aLen (fheBitStageCode kF pF outLen C o j b)
      (tagMatchCode fheLen tW (tagBits outLen cW o j b)))

/-- Exact raw-code agreement between `policyCode` and `(policyCircuit ...).code`. -/
theorem policyCode_eq_code (kF pF outLen : ℕ) (C : MultiBoolCircuit) (o j : ℕ) (b : Bool) :
    policyCode kF pF outLen C o j b = (policyCircuit kF pF outLen C o j b).code := by
  unfold policyCode policyCircuit
  dsimp only
  rw [andGate2Code_eq_code, fheBitStageCode_eq_code, tagMatchCode_eq_code]
  change compCode (attrLen kF pF C.numInputs outLen) andGate2.code
    (appendCode (attrLen kF pF C.numInputs outLen)
      (fheBitStageCircuit kF pF outLen C o j b).code
      (tagMatchCircuit (C.numInputs * ciphertextWidth kF pF)
        (tagWidth outLen (ciphertextWidth kF pF))
        (tagBits outLen (ciphertextWidth kF pF) o j b)).code) = _
  rw [appendCode_code, compCode_code]

private theorem eval_policyCircuit_raw {kF pF outLen : ℕ} (C : MultiBoolCircuit)
    (o j o' j' : ℕ) (b b' : Bool) {fheCts : List (List Bool)}
    (hlen : fheCts.length = C.numInputs)
    (heach : ∀ ct ∈ fheCts, ct.length = ciphertextWidth kF pF) :
    (policyCircuit kF pF outLen C o j b).eval interpretation
        (ofList (attrLen kF pF C.numInputs outLen)
          (attrBits kF pF C.numInputs outLen fheCts o' j' b')) 0 =
      ((if j < ciphertextWidth kF pF then
          ((fheEvalOut kF pF C o fheCts).getD j false == b)
        else false) &&
        decide (tagBits outLen (ciphertextWidth kF pF) o' j' b' =
          tagBits outLen (ciphertextWidth kF pF) o j b)) := by
  set cW := ciphertextWidth kF pF
  set fheLen := C.numInputs * cW
  set tW := tagWidth outLen cW
  have hpre : (fheAttrPrefix kF pF C.numInputs fheCts).length = fheLen := length_fheAttrPrefix ..
  have htag : (tagBits outLen cW o' j' b').length = tW := length_tagBits ..
  have htagT : (tagBits outLen cW o j b).length = tW := length_tagBits ..
  have hproj : (ofList (fheLen + tW) (attrBits kF pF C.numInputs outLen fheCts o' j' b') ∘
      fun idx : Fin fheLen => Fin.castAdd tW idx) = ofList fheLen fheCts.flatten := by
    rw [attrBits, ofList_append hpre htag, fheAttrPrefix_eq_flatten hlen heach]
    funext idx
    simp [Fin.append_left]
  have hfhe : (fheBitStageCircuit kF pF outLen C o j b).eval interpretation
      (ofList (fheLen + tW) (attrBits kF pF C.numInputs outLen fheCts o' j' b')) 0 =
      if j < cW then ((fheEvalOut kF pF C o fheCts).getD j false == b) else false := by
    unfold fheBitStageCircuit
    dsimp only
    by_cases hj : j < cW
    · have hev := eval_fheEvalCircuit kF pF C o hlen heach
      have hbit : (fheEvalCircuit kF pF C o).eval interpretation
          (ofList fheLen fheCts.flatten) ⟨j, hj⟩ =
          (fheEvalOut kF pF C o fheCts).getD j false := by
        have hget := congrArg (fun l => l.getD j false) hev
        simpa [fheLen, cW, List.getD_eq_getElem?_getD, hj] using hget
      rw [dite_eq_left hj, ite_eq_left hj, Circuit.eval_comp, Circuit.eval_comp,
        Circuit.eval_wiring, hproj]
      cases b <;> simp [Circuit.eval_oneGate, Circuit.eval_wiring, interpretation, hbit]
    · rw [dite_eq_right hj, ite_eq_right hj, eval_falseWordCircuit]
  have hmatch : (tagMatchCircuit fheLen tW (tagBits outLen cW o j b)).eval interpretation
      (ofList (fheLen + tW) (attrBits kF pF C.numInputs outLen fheCts o' j' b')) 0 =
      decide (tagBits outLen cW o' j' b' = tagBits outLen cW o j b) := by
    rw [attrBits, eval_tagMatchCircuit _ htagT _ _ hpre htag]
  unfold policyCircuit
  dsimp only
  change (andGate2.comp ((fheBitStageCircuit kF pF outLen C o j b).append
    (tagMatchCircuit fheLen tW (tagBits outLen cW o j b)))).eval interpretation
    (ofList (fheLen + tW) (attrBits kF pF C.numInputs outLen fheCts o' j' b')) 0 = _
  rw [Circuit.eval_comp, Circuit.eval_append, eval_andGate2, hfhe, hmatch]

/-- Exact evaluation of `policyCircuit` on any well-sized FHE ciphertext list and tag
`(o', j', b')`. -/
theorem eval_policyCircuit {kF pF outLen : ℕ} (C : MultiBoolCircuit) {o j o' j' : ℕ}
    (ho : o < outLen) (ho' : o' < outLen) (hj : j < ciphertextWidth kF pF)
    (hj' : j' < ciphertextWidth kF pF) (b b' : Bool) {fheCts : List (List Bool)}
    (hlen : fheCts.length = C.numInputs)
    (heach : ∀ ct ∈ fheCts, ct.length = ciphertextWidth kF pF) :
    (policyCircuit kF pF outLen C o j b).eval interpretation
        (ofList (attrLen kF pF C.numInputs outLen)
          (attrBits kF pF C.numInputs outLen fheCts o' j' b')) 0 =
      (((fheEvalOut kF pF C o fheCts).getD j false == b) &&
        decide (o' = o ∧ j' = j ∧ b' = b)) := by
  rw [eval_policyCircuit_raw C o j o' j' b b' hlen heach, ite_eq_left hj,
    decide_eq_decide.mpr (tagBits_eq_iff ho' ho hj' hj)]

/-- Active policy acceptance: when `b` matches bit `j` of `fheEvalOut kF pF C o fheCts`, the
policy circuit evaluates to `true` on the matching `(o, j, b)` attribute. -/
theorem eval_policyCircuit_active {kF pF outLen : ℕ} (C : MultiBoolCircuit) {o j : ℕ}
    (hj : j < ciphertextWidth kF pF) {fheCts : List (List Bool)}
    (hlen : fheCts.length = C.numInputs)
    (heach : ∀ ct ∈ fheCts, ct.length = ciphertextWidth kF pF) :
    let b := (fheEvalOut kF pF C o fheCts).getD j false
    (policyCircuit kF pF outLen C o j b).eval interpretation
      (ofList (attrLen kF pF C.numInputs outLen) (attrBits kF pF C.numInputs outLen fheCts o j b))
      0 = true := by
  intro b
  rw [eval_policyCircuit_raw C o j o j b b hlen heach, ite_eq_left hj]
  simp [b]

/-- Inactive policy rejection: for EVERY policy key `(o, j, b)` and EVERY inactive attribute
`(o', j', !bit_{o', j'})`, `policyCircuit kF pF outLen C o j b` evaluates to `false`. -/
theorem eval_policyCircuit_inactive {kF pF outLen : ℕ} (C : MultiBoolCircuit) {o j o' j' : ℕ}
    (ho : o < outLen) (ho' : o' < outLen)
    (hj' : j' < ciphertextWidth kF pF) (b : Bool) {fheCts : List (List Bool)}
    (hlen : fheCts.length = C.numInputs)
    (heach : ∀ ct ∈ fheCts, ct.length = ciphertextWidth kF pF) :
    let bInact := !((fheEvalOut kF pF C o' fheCts).getD j' false)
    (policyCircuit kF pF outLen C o j b).eval interpretation
      (ofList (attrLen kF pF C.numInputs outLen)
        (attrBits kF pF C.numInputs outLen fheCts o' j' bInact)) 0 = false := by
  intro bInact
  by_cases hj : j < ciphertextWidth kF pF
  · rw [eval_policyCircuit C ho ho' hj hj' b bInact hlen heach]
    by_cases heq : o' = o ∧ j' = j ∧ bInact = b
    · rcases heq with ⟨rfl, rfl, rfl⟩
      have hne : ((fheEvalOut kF pF C o' fheCts).getD j' false ==
          !(fheEvalOut kF pF C o' fheCts).getD j' false) = false := by
        cases (fheEvalOut kF pF C o' fheCts).getD j' false <;> rfl
      rw [show bInact = !(fheEvalOut kF pF C o' fheCts).getD j' false from rfl, hne,
        Bool.false_and]
    · rw [decide_eq_false heq, Bool.and_false]
  · rw [eval_policyCircuit_raw C o j o' j' b bInact hlen heach, ite_eq_right hj, Bool.false_and]

/-- Explicit depth bound for `policyCircuit`: at most `policyMaxDepth kF pF outLen C.circuit.depth`
for every valid output index `o < C.numOutputs`. -/
theorem depth_policyCircuit_le (kF pF outLen : ℕ) (C : MultiBoolCircuit) {o : ℕ}
    (ho : o < C.numOutputs) (j : ℕ) (b : Bool) :
    (policyCircuit kF pF outLen C o j b).depth ≤ policyMaxDepth kF pF outLen C.circuit.depth := by
  have hfhe : (fheBitStageCircuit kF pF outLen C o j b).depth ≤
      2 * C.circuit.depth * nandDepthBound kF pF + 1 := by
    unfold fheBitStageCircuit
    dsimp only
    by_cases hj : j < ciphertextWidth kF pF
    · rw [dite_eq_left hj]
      have hc1 := Circuit.depth_comp_le
        (if b then Circuit.wiring signature fun _ : Fin 1 => (⟨j, hj⟩ : Fin (ciphertextWidth kF pF))
          else Circuit.oneGate Op.not ![(⟨j, hj⟩ : Fin (ciphertextWidth kF pF))])
        ((fheEvalCircuit kF pF C o).comp
          (Circuit.wiring signature fun idx : Fin (C.numInputs * ciphertextWidth kF pF) =>
            Fin.castAdd (tagWidth outLen (ciphertextWidth kF pF)) idx))
      have hc2 := Circuit.depth_comp_le (fheEvalCircuit kF pF C o)
        (Circuit.wiring signature fun idx : Fin (C.numInputs * ciphertextWidth kF pF) =>
          Fin.castAdd (tagWidth outLen (ciphertextWidth kF pF)) idx)
      have hsel : (if b then Circuit.wiring signature fun _ : Fin 1 =>
            (⟨j, hj⟩ : Fin (ciphertextWidth kF pF))
          else Circuit.oneGate Op.not ![(⟨j, hj⟩ : Fin (ciphertextWidth kF pF))]).depth ≤ 1 := by
        cases b <;> simp
      have hev := depth_fheEvalCircuit_le kF pF C ho
      simp only [Circuit.depth_wiring] at hc2
      omega
    · rw [dite_eq_right hj]
      have := depth_falseWordCircuit_le (C.numInputs * ciphertextWidth kF pF +
        tagWidth outLen (ciphertextWidth kF pF)) 1
      omega
  have htag := depth_tagMatchCircuit_le (C.numInputs * ciphertextWidth kF pF)
    (tagWidth outLen (ciphertextWidth kF pF)) (tagBits outLen (ciphertextWidth kF pF) o j b)
  unfold policyCircuit policyMaxDepth
  dsimp only
  have hcomp := Circuit.depth_comp_le andGate2
    ((fheBitStageCircuit kF pF outLen C o j b).append
      (tagMatchCircuit (C.numInputs * ciphertextWidth kF pF)
        (tagWidth outLen (ciphertextWidth kF pF)) (tagBits outLen (ciphertextWidth kF pF) o j b)))
  have happ := Circuit.depth_append_le (fheBitStageCircuit kF pF outLen C o j b)
    (tagMatchCircuit (C.numInputs * ciphertextWidth kF pF)
      (tagWidth outLen (ciphertextWidth kF pF)) (tagBits outLen (ciphertextWidth kF pF) o j b))
  have hand : andGate2.depth ≤ 1 := by simp [andGate2]
  omega

/-! ### 3. Uniform polynomial-time certificates -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_multiBoolCircuit_unpack {C : α → MultiBoolCircuit}
    (hC : ComputableInPolyTime C enc encMultiBoolCircuit) :
    ComputableInPolyTime (fun a => (C a).numOutputs) enc encUnary ∧
    ComputableInPolyTime (fun a => (C a).numInputs) enc encUnary ∧
    ComputableInPolyTime (fun a => (C a).circuit.code) enc encCode := by
  have hpair : ComputableInPolyTime
      (fun a => ((C a).numOutputs, ((C a).numInputs, (C a).circuit.code)))
      enc (encProd encUnary (encProd encUnary encCode)) :=
    hC.of_enc_eq fun a => by
      simp only [encMultiBoolCircuit, Function.Embedding.coeFn_mk, encProd_apply, encBits_apply,
        Boolean.encCircuit_apply]
  exact ⟨hpair.fst', hpair.snd'.fst', hpair.snd'.snd'⟩

@[local fun_prop]
private theorem computableInPolyTime_singleOutCode {n m o : α → ℕ} {code : α → Code}
    (hn : ComputableInPolyTime n enc encNat) (hm : ComputableInPolyTime m enc encNat)
    (hcode : ComputableInPolyTime code enc encCode) (ho : ComputableInPolyTime o enc encNat) :
    ComputableInPolyTime (fun a => singleOutCode (n a) (m a) (code a) (o a)) enc encCode := by
  have hget : ComputableInPolyTime (fun a => (code a).2.getD (o a) 0) enc encNat :=
    listGetD_binary 0 hcode.snd' ho
  polytime [singleOutCode]

@[local fun_prop]
private theorem computableInPolyTime_selectSlotCode {k p w idx : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hw : ComputableInPolyTime w enc encNat) (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun a => selectSlotCode (k a) (p a) (w a) (idx a)) enc encCode := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [selectSlotCode]

@[local fun_prop]
private theorem computableInPolyTime_evalNodeCode {k p w : α → ℕ} {node : α → Layered.Node}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hnode : ComputableInPolyTime node enc Layered.encNode) :
    ComputableInPolyTime (fun a => evalNodeCode (k a) (p a) (w a) (node a)) enc encCode := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have hcode : ComputableInPolyTime (fun a => (node a).code) enc
      (encProd (encProd encBool encBool) (encProd encNat encNat)) :=
    hnode.of_enc_eq fun _ => rfl
  have htag1 : ComputableInPolyTime (fun a => (node a).code.1.1) enc encBool := hcode.fst'.fst'
  have htag2 : ComputableInPolyTime (fun a => (node a).code.1.2) enc encBool := hcode.fst'.snd'
  have hi : ComputableInPolyTime (fun a => (node a).code.2.1) enc encNat := hcode.snd'.fst'
  have hj : ComputableInPolyTime (fun a => (node a).code.2.2) enc encNat := hcode.snd'.snd'
  have hconst : ComputableInPolyTime
      (fun a => wordConstBitsCode (w a * ciphertextWidth (k a) (p a))
        (constSerialized (k a) (p a) (node a).code.1.2)) enc encCode := by
    polytime
  have hcopy : ComputableInPolyTime
      (fun a => selectSlotCode (k a) (p a) (w a) (node a).code.2.1) enc encCode := by
    polytime
  have hnand : ComputableInPolyTime
      (fun a =>
        let cW := ciphertextWidth (k a) (p a)
        if (node a).code.2.1 < w a ∧ (node a).code.2.2 < w a then
          compCode (w a * cW) (nandCode (k a) (p a))
            ([], (List.range cW).map (fun b => (node a).code.2.1 * cW + b) ++
              (List.range cW).map (fun b => (node a).code.2.2 * cW + b))
        else falseWordCode (w a * cW) cW) enc encCode := by
    polytime
  exact (ComputableInPolyTime.ite htag1
    (ComputableInPolyTime.ite htag2 hnand hcopy) hconst).of_enc_eq fun a => by
    cases node a <;> rfl

@[local fun_prop]
private theorem computableInPolyTime_evalLayerCode {k p w : α → ℕ}
    {layer : α → List Layered.Node}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hw : ComputableInPolyTime w enc encNat)
    (hlayer : ComputableInPolyTime layer enc (encList Layered.encNode)) :
    ComputableInPolyTime (fun a => evalLayerCode (k a) (p a) (w a) (layer a)) enc encCode := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [evalLayerCode]

private theorem sum_length_le_length_encList_layers (ls : List (List Layered.Node)) :
    (ls.map List.length).sum ≤ (encList (encList Layered.encNode) ls).length := by
  induction ls with
  | nil => simp
  | cons l rest ih =>
    have hl : l.length ≤ (encList Layered.encNode l).length := length_le_length_encList _ l
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append,
      Cslib.Encoding.length_delimit]
    omega

private theorem outputWidth_le_add_sum (n : ℕ) (ls : List (List Layered.Node)) :
    Layered.outputWidth n ls ≤ n + (ls.map List.length).sum := by
  induction ls generalizing n with
  | nil => simp [Layered.outputWidth]
  | cons l rest ih =>
    have := ih l.length
    simp only [Layered.outputWidth, List.map_cons, List.sum_cons]
    omega

private theorem polyBounded_evalLayers_acc {k p n : α → ℕ}
    {layers : α → List (List Layered.Node)}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hlayers : ComputableInPolyTime layers enc (encList (encList Layered.encNode))) :
    let M := fun a => (encList (encList Layered.encNode) (layers a)).length
    let N := fun a => n a * ciphertextWidth (k a) (p a)
    let W := fun a => (n a + M a) * ciphertextWidth (k a) (p a)
    let S := fun a => M a * (2 + (nandCircuit (k a) (p a)).size)
    PolyBounded (fun a => (enc a).length) fun a =>
      (2 * (n a + M a) + 1) +
        ((2 * S a * (23 + 8 * (N a + S a)) + 1) + W a * (2 * (N a + S a) + 1)) := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have hS0 : PolyBounded (fun a => (enc a).length) (fun a => (nandCircuit (k a) (p a)).size) :=
    (computableInPolyTime_nandCode hk hp).polyBounded_length.mono fun a => by
      have h1 : (nandCircuit (k a) (p a)).size = (nandCode (k a) (p a)).1.length := by
        rw [nandCode_eq_code]
        exact (Program.length_code _).symm
      have h2 := length_le_length_encList encGate (nandCode (k a) (p a)).1
      have h3 : (encList encGate (nandCode (k a) (p a)).1).length ≤
          (encCode (nandCode (k a) (p a))).length :=
        length_le_encProd_left (encList encGate) (encList encNat) _
      omega
  growth_poly

private theorem computableInPolyTime_evalLayersCodeStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × (ℕ × Code)) × List Layered.Node =>
        evalLayersCodeStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary (encProd encNat encUnary)) (encProd encNat encCode))
        (encList Layered.encNode))
      (encProd encNat encCode) := by
  let encP := encProd encUnary (encProd encNat encUnary)
  let encSt := encProd encNat encCode
  let encL := encList Layered.encNode
  have hpar' := (fst encP encSt).comp (fst (encProd encP encSt) encL)
  have hst' := (snd encP encSt).comp (fst (encProd encP encSt) encL)
  have hl' := snd (encProd encP encSt) encL
  have hlen' := unary_to_binary.comp ((ComputableInPolyTime.length_list Layered.encNode).comp hl')
  have hlayer' := computableInPolyTime_evalLayerCode hpar'.fst' hpar'.snd'.fst' hst'.fst' hl'
  have hwid' := binary_mul' (unary_to_binary.comp hpar'.snd'.snd')
    (unary_to_binary.comp (computableInPolyTime_ciphertextWidth hpar'.fst' hpar'.snd'.fst'))
  exact hlen'.prod (computableInPolyTime_compCode hwid' hlayer' hst'.snd')

private theorem length_encProd_evalLayers_acc {k p n : ℕ}
    {layers consumed : List (List Layered.Node)} {st : ℕ × Code} (hpre : consumed <+: layers)
    (hw : st.1 = Layered.outputWidth n consumed)
    (hcode : st.2 = (evalLayersCircuitAux k p n n (Circuit.wiring signature id) consumed).code) :
    let M := (encList (encList Layered.encNode) layers).length
    let N := n * ciphertextWidth k p
    let W := (n + M) * ciphertextWidth k p
    let S := M * (2 + (nandCircuit k p).size)
    (encProd encNat encCode st).length ≤
      (2 * (n + M) + 1) + ((2 * S * (23 + 8 * (N + S)) + 1) + W * (2 * (N + S) + 1)) := by
  intro M N W S
  obtain ⟨suf, hsuf⟩ := hpre
  have hsum : (consumed.map List.length).sum ≤ M :=
    (show (consumed.map List.length).sum ≤ (layers.map List.length).sum by
      rw [← hsuf, List.map_append, List.sum_append]
      omega).trans
      (sum_length_le_length_encList_layers layers)
  have hwLe : st.1 ≤ n + M :=
    hw ▸ (outputWidth_le_add_sum n consumed).trans (Nat.add_le_add_left hsum _)
  set C := evalLayersCircuitAux k p n n (Circuit.wiring signature id) consumed
  have hCsize : C.size ≤ S := by
    have h1 := size_evalLayersCircuitAux_le k p n n (Circuit.wiring signature id) consumed
    simp only [Circuit.size_wiring, Nat.zero_add] at h1
    exact h1.trans (Nat.mul_le_mul hsum (by omega))
  have h1 := Boolean.length_encCode_le C
  have hmul1 : 2 * C.size * (23 + 8 * (n * ciphertextWidth k p + C.size)) ≤
      2 * S * (23 + 8 * (N + S)) := by gcongr
  have hWle : Layered.outputWidth n consumed * ciphertextWidth k p ≤ W :=
    Nat.mul_le_mul_right _ (hw ▸ hwLe)
  have hmul2 : Layered.outputWidth n consumed * ciphertextWidth k p *
      (2 * (n * ciphertextWidth k p + C.size) + 1) ≤ W * (2 * (N + S) + 1) := by gcongr
  have hst1 := length_encNat_le_self st.1
  rw [length_encProd, hcode]
  change 2 * (encNat st.1).length + 1 + (encCode C.code).length ≤ _
  omega

private theorem computableInPolyTime_evalLayersCode {k p n : α → ℕ}
    {layers : α → List (List Layered.Node)}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hlayers : ComputableInPolyTime layers enc (encList (encList Layered.encNode))) :
    ComputableInPolyTime (fun a => evalLayersCode (k a) (p a) (n a) (layers a)) enc
      (encProd encNat encCode) := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have hpar : ComputableInPolyTime (fun a => (k a, (p a, n a))) enc
      (encProd encUnary (encProd encNat encUnary)) := hk.prod (hp.prod hn)
  have hinit : ComputableInPolyTime
      (fun a => (n a, ([], List.range (n a * ciphertextWidth (k a) (p a))))) enc
      (encProd encNat encCode) := by
    have _ : ComputableInPolyTime (fun a => List.range (n a * ciphertextWidth (k a) (p a)))
        enc (encList encNat) := range_binary.comp (by polytime)
    polytime
  have hres :=
    foldlWith_spec (encA := encList Layered.encNode) (encB := encProd encNat encCode)
      (encL := encList (encList Layered.encNode))
      (encP := encProd encUnary (encProd encNat encUnary))
      (step := fun (par : ℕ × ℕ × ℕ) (st : ℕ × Code) (layer : List Layered.Node) =>
        evalLayersCodeStep par.1 par.2.1 par.2.2 st layer)
      hpar hlayers hinit computableInPolyTime_evalLayersCodeStep
      (fun a consumed st =>
        st.1 = Layered.outputWidth (n a) consumed ∧
        st.2 = (evalLayersCircuitAux (k a) (p a) (n a) (n a) (Circuit.wiring signature id)
          consumed).code)
      (fun a => ⟨rfl, (Circuit.code_wiring_id (σ := signature)).symm⟩)
      (fun a consumed st layer _ ⟨hw, hcode⟩ =>
        ⟨by simp [evalLayersCodeStep, Layered.outputWidth_append], by
          simp only [evalLayersCodeStep]
          rw [hw, hcode, code_evalLayersCircuitAux_append]⟩)
      (polyBounded_evalLayers_acc hk hp hn hlayers)
      (fun a consumed st hpre ⟨hw, hcode⟩ => length_encProd_evalLayers_acc hpre hw hcode)
  exact hres.1

/-- `fheEvalCode` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_fheEvalCode {k p o : α → ℕ} {C : α → MultiBoolCircuit}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hC : ComputableInPolyTime C enc encMultiBoolCircuit)
    (ho : ComputableInPolyTime o enc encNat) :
    ComputableInPolyTime (fun a => fheEvalCode (k a) (p a) (C a) (o a)) enc encCode := by
  have ⟨hm, hn, hcode⟩ := computableInPolyTime_multiBoolCircuit_unpack hC
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have hcomp : ComputableInPolyTime
      (fun a => Layered.compile (C a).numInputs
        (singleOutCode (C a).numInputs (C a).numOutputs (C a).circuit.code (o a)))
      enc Layered.encCompiled := by
    have hsingle : ComputableInPolyTime
        (fun a => singleOutCode (C a).numInputs (C a).numOutputs (C a).circuit.code (o a))
        enc encCode :=
      computableInPolyTime_singleOutCode (unary_to_binary.comp hn) (unary_to_binary.comp hm)
        hcode ho
    exact Layered.computableInPolyTime_compile hn hsingle
  have hlayers : ComputableInPolyTime
      (fun a => evalLayersCode (k a) (p a) (C a).numInputs
        (Layered.compile (C a).numInputs
          (singleOutCode (C a).numInputs (C a).numOutputs (C a).circuit.code (o a))).1)
      enc (encProd encNat encCode) :=
    computableInPolyTime_evalLayersCode hk hp hn hcomp.fst'
  polytime [fheEvalCode]

/-- `tagWidth` is computable in unary polynomial time from binary `outLen` and binary `cW`. -/
@[fun_prop]
theorem computableInPolyTime_tagWidth {outLen cW : α → ℕ}
    (hout : ComputableInPolyTime outLen enc encNat) (hcW : ComputableInPolyTime cW enc encNat) :
    ComputableInPolyTime (fun a => tagWidth (outLen a) (cW a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hout
  have _ := computableInPolyTime_bitWidth hcW
  polytime [tagWidth]

/-- `tagBits` is computable in polynomial time from binary `outLen`, binary `cW`, binary `o`,
binary `j`, and `b`. -/
@[fun_prop]
theorem computableInPolyTime_tagBits {outLen cW o j : α → ℕ} {b : α → Bool}
    (hout : ComputableInPolyTime outLen enc encNat) (hcW : ComputableInPolyTime cW enc encNat)
    (ho : ComputableInPolyTime o enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => tagBits (outLen a) (cW a) (o a) (j a) (b a)) enc encBits := by
  have _ := computableInPolyTime_bitWidth hout
  have _ := computableInPolyTime_bitWidth hcW
  realize_ppt [tagBits]

/-- `attrLen` is computable in unary polynomial time from unary `kF`, binary `pF`, unary `msgLen`,
and binary `outLen`. -/
@[fun_prop]
theorem computableInPolyTime_attrLen {kF pF msgLen outLen : α → ℕ}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hmsg : ComputableInPolyTime msgLen enc encUnary)
    (hout : ComputableInPolyTime outLen enc encNat) :
    ComputableInPolyTime (fun a => attrLen (kF a) (pF a) (msgLen a) (outLen a)) enc encUnary := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have _ := computableInPolyTime_tagWidth hout
    (unary_to_binary.comp (computableInPolyTime_ciphertextWidth hk hp))
  polytime [attrLen]

/-- `fheAttrPrefix` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_fheAttrPrefix {kF pF msgLen : α → ℕ}
    {fheCts : α → List (List Bool)}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hmsg : ComputableInPolyTime msgLen enc encUnary)
    (hfhe : ComputableInPolyTime fheCts enc (encList encBits)) :
    ComputableInPolyTime (fun a => fheAttrPrefix (kF a) (pF a) (msgLen a) (fheCts a))
      enc encBits := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  realize_ppt [fheAttrPrefix]

/-- `attrBits` is computable in polynomial time, taking `outLen` and `o` in binary (`encNat`) so
per-output encryption remains logarithmic in `outLen`. -/
@[fun_prop]
theorem computableInPolyTime_attrBits {kF pF msgLen outLen o j : α → ℕ}
    {fheCts : α → List (List Bool)} {b : α → Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hmsg : ComputableInPolyTime msgLen enc encUnary)
    (hout : ComputableInPolyTime outLen enc encNat)
    (hfhe : ComputableInPolyTime fheCts enc (encList encBits))
    (ho : ComputableInPolyTime o enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime
      (fun a => attrBits (kF a) (pF a) (msgLen a) (outLen a) (fheCts a) (o a) (j a) (b a))
      enc encBits := by
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have _ := computableInPolyTime_tagBits hout
    (unary_to_binary.comp (computableInPolyTime_ciphertextWidth hk hp)) ho hj hb
  realize_ppt [attrBits]

/-- `policyCode` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_policyCode {kF pF outLen o j : α → ℕ} {C : α → MultiBoolCircuit}
    {b : α → Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hout : ComputableInPolyTime outLen enc encNat)
    (hC : ComputableInPolyTime C enc encMultiBoolCircuit)
    (ho : ComputableInPolyTime o enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => policyCode (kF a) (pF a) (outLen a) (C a) (o a) (j a) (b a))
      enc encCode := by
  have ⟨_, hn, _⟩ := computableInPolyTime_multiBoolCircuit_unpack hC
  have _ := computableInPolyTime_ciphertextWidth hk hp
  have _ := computableInPolyTime_tagWidth hout
    (unary_to_binary.comp (computableInPolyTime_ciphertextWidth hk hp))
  have _ := computableInPolyTime_tagBits hout
    (unary_to_binary.comp (computableInPolyTime_ciphertextWidth hk hp)) ho hj hb
  have _ : ComputableInPolyTime
      (fun a => List.range ((C a).numInputs * ciphertextWidth (kF a) (pF a)))
      enc (encList encNat) := range_binary.comp (by polytime)
  have _ : ComputableInPolyTime
      (fun a => tagBits (outLen a) (ciphertextWidth (kF a) (pF a)) (o a) (j a) (b a))
      enc (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (by fun_prop)
  polytime [policyCode, fheBitStageCode, tagMatchCode, andGate2Code, trueWord1Code]

/-- The bundled single-output BGG+14 policy circuit is computable in uniform polynomial time into
`encCircuit 1`. -/
@[fun_prop]
theorem computableInPolyTime_policyCircuit {kF pF outLen o j : α → ℕ} {C : α → MultiBoolCircuit}
    {b : α → Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hout : ComputableInPolyTime outLen enc encNat)
    (hC : ComputableInPolyTime C enc encMultiBoolCircuit)
    (ho : ComputableInPolyTime o enc encNat) (hj : ComputableInPolyTime j enc encNat)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime
      (fun a => (⟨attrLen (kF a) (pF a) (C a).numInputs (outLen a),
        policyCircuit (kF a) (pF a) (outLen a) (C a) (o a) (j a) (b a)⟩ :
          Σ n, Circuit signature n 1))
      enc (encCircuit 1) := by
  have ⟨_, hn, _⟩ := computableInPolyTime_multiBoolCircuit_unpack hC
  exact ((computableInPolyTime_attrLen hk hp hn hout).prod
    (computableInPolyTime_policyCode hk hp hout hC ho hj hb)).of_enc_eq fun a => by
      simp only [Boolean.encCircuit_apply, policyCode_eq_code]

/-- `fheEvalOut` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_fheEvalOut {kF pF o : α → ℕ} {C : α → MultiBoolCircuit}
    {inputs : α → List (List Bool)}
    (hk : ComputableInPolyTime kF enc encUnary) (hp : ComputableInPolyTime pF enc encNat)
    (hC : ComputableInPolyTime C enc encMultiBoolCircuit)
    (ho : ComputableInPolyTime o enc encNat)
    (hin : ComputableInPolyTime inputs enc (encList encBits)) :
    ComputableInPolyTime (fun a => fheEvalOut (kF a) (pF a) (C a) (o a) (inputs a))
      enc encBits := by
  have ⟨hm, hn, hcode⟩ := computableInPolyTime_multiBoolCircuit_unpack hC
  have hsingle : ComputableInPolyTime
      (fun a => (⟨(C a).numInputs, singleOutCircuit (C a) (o a)⟩ : Σ n, Circuit signature n 1))
      enc (encCircuit 1) :=
    (hn.prod (computableInPolyTime_singleOutCode (unary_to_binary.comp hn)
      (unary_to_binary.comp hm) hcode ho)).of_enc_eq fun a => by
      simp only [Boolean.encCircuit_apply, Function.comp_apply, singleOutCode_eq_code]
  exact computableInPolyTime_evaluateCircuit hk hp hsingle hin

end PolyTime

end Cslib.Crypto.Obfuscation.FE.GKP13
