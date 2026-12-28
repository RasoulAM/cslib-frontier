/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct
public import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract
public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.CircuitEvaluation
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Modular.Subtract.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealizePPT

/-!
# Decryption circuits, bootstrappability, and fully homomorphic encryption from GSW

This module constructs the selected-row raw-input GSW decryption circuit family
(`DecryptionCircuit`), proves its logarithmic depth and polynomial size fit
`DepthParameters.depthBudget` (including its two-copy NAND augmentation), certifies uniform
native polynomial-time generation of the circuits, packages GSW at `DepthParameters` as a
bootstrappable homomorphic `Scheme`, and instantiates Gentry's generic bootstrapping
constructions to obtain leveled FHE and fully homomorphic encryption.

The security premise is decision LWE for exactly this family: secret dimension `λ + 1`,
centered-binomial noise of width `λ + 1`, and the quasi-polynomial modulus `2 ^ (16384 * t ^ 2)`
with `t = 1 + ⌈log₂ (λ + 2)⌉`.

* **Leveled FHE.** One uniformly generated polynomial-size decryption circuit family, one natively
  computable decryption algorithm and fixed polynomial widths are chosen first. Then every
  polynomially bounded depth family is covered by an actual scheme with that decryption algorithm,
  assuming only decision LWE [Gentry2009, Definition 3 and Theorem 3]. Security is proved both
  asymptotically (`exists_leveled_of_decisionLWE`) and with a concrete-security reduction matching
  Gentry's Theorem 4 up to a constant factor (`advantage_leveled_eq` and `advantage_leveled_le`,
  [Gentry2009, Section 2, Theorem 4, p. 171], with asymptotic `IsPPT` rather than a multiplicative
  runtime bound relative to the adversary). Native certificates are uniform for each depth family;
  key generation reads only the unary security parameter.
* **Fully homomorphic encryption.** The one-key self-loop construction evaluates every circuit,
  assuming decision LWE for this family *and* the separate one-key circular-security assumption
  `Encryption.CircularSecure` for the base scheme [Gentry2009, Section 2, the self-loop
  construction]. This is a one-key specialization of the KDM security Gentry assumes there.
  Circular security is not derived from LWE.

Neither theorem asserts lattice hardness, a worst-case reduction, or circuit privacy.

## Main definitions

* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.inputWidth`, `.circuit`, `.code`: raw-input
  selected-row GSW decryption circuits (kept opaque, with boundary composition equations
  `circuit_zero` and `exists_circuit_of_pos`) and their native code generator.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.secretWidth`, `.ciphertextWidth`, `.scheme`,
  `.decryptionCircuits`: GSW packaged as a homomorphic bit-encryption `Scheme`.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.correct`, `.depth_circuit_le`,
  `.size_circuit_le`, `.layers_le_depthBudget`, `.layers_augment_le_depthBudget`,
  `.code_eq_code`, `.computableInPolyTime_code`, `.computableInPolyTime_circuit`,
  `.computableInPolyTime_layeredAugment`: correctness, depth fit, and native generation of
  GSW decryption circuits.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.correct`, `.fixedWidth`, `.bootstrappable`,
  `.isPPTOn_keyGen`, `.isPPTOn_encrypt`, `.computableInPolyTime_decrypt`, `.isPPTOn_evaluate`,
  `.computableInPolyTime_decryptionCircuits`, `.indCPA_scheme`: base scheme properties.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.computableInPolyTime_secretWidth`,
  `.isPPT_leveledAdversary`, `.advantage_leveled_eq`, `.advantage_scheme_le`,
  `.advantage_leveled_le`, `.exists_leveled_decrypt_circuits`: concrete security and leveled
  decryption-circuit generation.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.exists_leveled_of_decisionLWE`: leveled FHE.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.fullyHomomorphic_of_decisionLWE_of_circularSecure`:
  FHE under the additional circular-security assumption.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2, Definitions 1–5,
  Theorems 3 and 4 and the self-loop construction][Gentry2009]
* [C. Gentry, A. Sahai and B. Waters, Sections 3.1–3.4][GentrySahaiWaters2013]
-/

/-! ### Selected-row decryption circuits -/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open scoped BigOperators

variable {n w : ℕ}

/-- Secret bits precede all square-matrix ciphertext bits. -/
abbrev inputWidth (n w : ℕ) : ℕ := n * w + ((n + 1) * w) * ((n + 1) * w)

/-- Interpret the raw first block with the same total decoder as the serialized scheme. -/
private def inputSecret (x : BitString (inputWidth n w)) : Fin n → ZMod (2 ^ w) :=
  LWE.decodeSecret n w (List.ofFn (fstBits x))

/-- Interpret every raw ciphertext bit, including ciphertexts outside encryption support. -/
private def inputCiphertext (x : BitString (inputWidth n w)) : Ciphertext n w :=
  decodeCiphertext n w (List.ofFn (sndBits x))

private theorem inputSecret_apply (x : BitString (inputWidth n w)) (j : Fin n) :
    inputSecret x j = ((BitString.equivFin w (block (fstBits x) j) : ℕ) : ZMod (2 ^ w)) := by
  simp only [inputSecret, LWE.decodeSecret, Cslib.Matrix.ofBinary_apply,
    Cslib.Matrix.binaryEntry, Fin.val_zero, zero_mul, zero_add,
    listRow_eq_ofFn w j, ofList_ofFn, Nat.foldr_bit_ofFn, BitString.val_equivFin_eq_sum]

/-- Recompose any row's binary word by the same place values as the circuit word convention. -/
private theorem rowWord_cast (C : Ciphertext n w) (row : Fin (n + 1) × Fin w) (j : Fin (n + 1)) :
    ((BitString.equivFin w (fun l => C row (j, l)) : ℕ) : ZMod (2 ^ w)) =
      recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C.matrix) row j := by
  simp only [BitString.val_equivFin_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, recomposeMatrix, bitCompose, bitMatrix_apply]

private theorem inputCiphertext_apply (x : BitString (inputWidth n w))
    (i j : Fin (n + 1)) (k l : Fin w) :
    inputCiphertext x (i, k) (j, l) = x (Fin.natAdd (n * w)
      (finProdFinEquiv (finProdFinEquiv (i, k), finProdFinEquiv (j, l)))) := by
  rw [inputCiphertext, decodeCiphertext_apply]
  let p := finProdFinEquiv (finProdFinEquiv (i, k), finProdFinEquiv (j, l))
  have hp : (i.val * w + k.val) * ((n + 1) * w) + j.val * w + l.val = p.val := by
    simp only [p, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  rw [hp, List.getD_ofFn, sndBits_apply]

/-- The selected row is the last binary digit of the leading expanded-secret coordinate. -/
private def selectedRow (n w : ℕ) (hw : 0 < w) : Fin (n + 1) × Fin w :=
  (0, ⟨w - 1, by omega⟩)

/-- Wire one selected-row word directly out of the complete ciphertext input. -/
private def rowInputs (n w : ℕ) (hw : 0 < w) (j : Fin (n + 1)) :
    Fin w → Fin (inputWidth n w) :=
  fun l => Fin.natAdd (n * w)
    (finProdFinEquiv (finProdFinEquiv (selectedRow n w hw), finProdFinEquiv (j, l)))

private theorem eval_rowInputs (x : BitString (inputWidth n w)) (hw : 0 < w) (j : Fin (n + 1)) :
    (Circuit.wiring signature (rowInputs n w hw j)).eval interpretation x =
      fun l => inputCiphertext x (selectedRow n w hw) (j, l) := by
  funext l
  rw [Circuit.eval_wiring]
  exact (inputCiphertext_apply x 0 j ⟨w - 1, by omega⟩ l).symm

/-- Consecutive selected-row words paired with the unexpanded secret, omitting column zero. -/
private def rowTail (x : BitString (inputWidth n w)) (hw : 0 < w) : BitString (n * w) :=
  fun i => inputCiphertext x (selectedRow n w hw)
    ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2)

private theorem block_rowTail (x : BitString (inputWidth n w)) (hw : 0 < w) (j : Fin n) :
    block (rowTail x hw) j = fun l => inputCiphertext x (selectedRow n w hw) (j.succ, l) := by
  funext l
  simp only [rowTail, block, Equiv.symm_apply_apply]

/-- Feed the complete secret and the non-leading selected-row words to the inner product. -/
private def productInputs (n w : ℕ) (hw : 0 < w) : Fin (n * w + n * w) → Fin (inputWidth n w) :=
  Fin.append (m := n * w) (n := n * w)
    (Fin.castAdd (((n + 1) * w) * ((n + 1) * w)))
    (fun i => rowInputs n w hw (finProdFinEquiv.symm i).1.succ (finProdFinEquiv.symm i).2)

private theorem append_comp_productInputs (x : BitString (inputWidth n w)) (hw : 0 < w) :
    x ∘ productInputs n w hw = Fin.append (fstBits x) (rowTail x hw) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, productInputs, Fin.append_left, fstBits_apply]
  · simp only [Function.comp_apply, productInputs, Fin.append_right, rowTail]
    exact (inputCiphertext_apply x 0 (finProdFinEquiv.symm j).1.succ
      ⟨w - 1, by omega⟩ (finProdFinEquiv.symm j).2).symm

/-- The actual selected-row modular inner product, reading directly from raw inputs. -/
private def productSum (n w : ℕ) (hw : 0 < w) : Circuit signature (inputWidth n w) w :=
  (Modular.innerProduct n w).comp (Circuit.wiring signature (productInputs n w hw))

private theorem productSum_cast (x : BitString (inputWidth n w)) (hw : 0 < w) :
    ((BitString.equivFin w ((productSum n w hw).eval interpretation x) : ℕ) : ZMod (2 ^ w)) =
      ∑ j : Fin n, recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) (inputCiphertext x).matrix)
        (selectedRow n w hw) j.succ * inputSecret x j := by
  rw [productSum, Circuit.eval_comp, Circuit.eval_wiring, append_comp_productInputs,
    Modular.val_eval_innerProduct, ZMod.natCast_mod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [Nat.cast_mul, ← inputSecret_apply, block_rowTail, rowWord_cast, mul_comm]

/-- Subtract the selected row's inner product from its leading word, modulo `2 ^ w`. -/
private def phase (n w : ℕ) (hw : 0 < w) : Circuit signature (inputWidth n w) w :=
  (Modular.subtract w).comp
    ((Circuit.wiring signature (rowInputs n w hw 0)).append (productSum n w hw))

/-- The raw circuit phase is exactly the original selected-row residue on every input. -/
private theorem phase_cast (x : BitString (inputWidth n w)) (hw : 0 < w) :
    ((BitString.equivFin w ((phase n w hw).eval interpretation x) : ℕ) : ZMod (2 ^ w)) =
      decryptionPhase (inputSecret x) (inputCiphertext x) (selectedRow n w hw) := by
  let a := (Circuit.wiring signature (rowInputs n w hw 0)).eval interpretation x
  let b := (productSum n w hw).eval interpretation x
  have hv : (BitString.equivFin w ((phase n w hw).eval interpretation x) : ℕ) =
      (2 ^ w - (BitString.equivFin w b : ℕ) + (BitString.equivFin w a : ℕ)) % 2 ^ w := by
    simpa only [phase, Circuit.eval_comp, Circuit.eval_append] using Modular.val_eval_subtract a b
  rw [hv, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_sub (Nat.le_of_lt (BitString.equivFin w b).isLt), ZMod.natCast_self]
  simp only [a, b, eval_rowInputs, rowWord_cast, productSum_cast x hw, decryptionPhase,
    sub_eq_add_neg, add_comm, zero_add]

/-- Implement the actual width-zero, width-one and top-two-bit decoder cases. -/
private def decodeWord (w : ℕ) : Circuit signature w 1 :=
  if h₀ : w = 0 then Circuit.oneGate (.const false) Fin.elim0
  else if h₁ : w = 1 then Circuit.wiring signature (fun _ => ⟨0, by omega⟩)
  else ((Formula.input ⟨w - 1, by omega⟩).xor (.input ⟨w - 2, by omega⟩)).toCircuit

/-- The scalar decoder is computed on every modular word, including both quarter ties. -/
private theorem eval_decodeWord (x : BitString w) :
    (decodeWord w).eval interpretation x 0 =
      LWE.decode w ((BitString.equivFin w x : ℕ) : ZMod (2 ^ w)) := by
  have hv : ((BitString.equivFin w x : ℕ) : ZMod (2 ^ w)).val = BitString.equivFin w x := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (BitString.equivFin w x).isLt]
  rcases w with _ | _ | w
  · simp [decodeWord, interpretation]
  · simpa [decodeWord, LWE.decode_one, hv] using (BitString.testBit_equivFin x 0).symm
  · rw [LWE.decode_eq_xor_highBits (by omega), hv,
      BitString.testBit_equivFin x ⟨w + 1 + 1 - 1, by omega⟩,
      BitString.testBit_equivFin x ⟨w + 1 + 1 - 2, by omega⟩]
    simp [circuit_simps, decodeWord]

@[circuit_bound]
private theorem depth_decodeWord_le (w : ℕ) : (decodeWord w).depth ≤ 3 := by
  circuit_bound [decodeWord]

private theorem size_decodeWord_le (w : ℕ) : (decodeWord w).size ≤ 5 := by
  unfold decodeWord
  split_ifs <;> simp

/-- The actual total GSW decryptor, with all raw secret and ciphertext bits as inputs. -/
def circuit (n w : ℕ) : Circuit signature (inputWidth n w) 1 :=
  private_decl% (if hw : 0 < w then (decodeWord w).comp (phase n w hw)
  else Circuit.oneGate (σ := signature) (.const false) Fin.elim0)

/-- Width-zero fallback equation for `circuit`. -/
theorem circuit_zero (n : ℕ) :
    circuit n 0 = Circuit.oneGate (σ := signature) (.const false) Fin.elim0 := by
  simp [circuit]

/-- Positive-width structural decomposition of `circuit n w`: for `0 < w`, `circuit n w` composes
the scalar decoder, modular subtraction, a selected-row leading-word wire map, and the modular
inner product on a flat secret-and-row-tail wire map. -/
theorem exists_circuit_of_pos (n w : ℕ) (hw : 0 < w) :
    ∃ (rowWires : Fin w → Fin (inputWidth n w))
      (prodWires : Fin (n * w + n * w) → Fin (inputWidth n w)),
      (∀ i : Fin w, (rowWires i).val = n * w + (w - 1) * ((n + 1) * w) + i.val) ∧
      (∀ i : Fin (n * w), (prodWires (Fin.castAdd (n * w) i)).val = i.val) ∧
      (∀ i : Fin (n * w),
        (prodWires (Fin.natAdd (n * w) i)).val =
          n * w + (w - 1) * ((n + 1) * w) + (w + i.val)) ∧
      circuit n w =
        (if _ : w = 1 then Circuit.wiring signature (fun _ : Fin 1 => ⟨0, hw⟩)
         else ((Formula.input ⟨w - 1, by omega⟩).xor (.input ⟨w - 2, by omega⟩)).toCircuit).comp
          ((Modular.subtract w).comp
            ((Circuit.wiring signature rowWires).append
              ((Modular.innerProduct n w).comp
                (Circuit.wiring signature prodWires)))) := by
  refine ⟨rowInputs n w hw 0, productInputs n w hw, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [rowInputs, selectedRow, finProdFinEquiv, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  · intro i
    simp [productInputs]
  · intro i
    have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at he
    simp only [productInputs, Fin.append_right, rowInputs, selectedRow, Fin.val_natAdd,
      finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_succ]
    rw [← he]
    ring
  · simp only [circuit, dite_eq_left hw, decodeWord, show w ≠ 0 by omega, ↓reduceDIte, phase,
      productSum]

/-- All raw inputs agree with typed GSW decryption, without generation or noise hypotheses. -/
private theorem eval_circuit (x : BitString (inputWidth n w)) :
    (circuit n w).eval interpretation x 0 = decrypt (inputSecret x) (inputCiphertext x) := by
  by_cases hw : 0 < w
  · rw [circuit, dite_eq_left hw, Circuit.eval_comp, eval_decodeWord, phase_cast x hw,
      decrypt_eq_decode_decryptionPhase hw]
    rfl
  · obtain rfl : w = 0 := by omega
    simp [circuit, interpretation]

/-- The selected-row construction has logarithmic depth in both parameter dimensions. -/
@[circuit_bound]
theorem depth_circuit_le (n w : ℕ) :
    (circuit n w).depth ≤ 28 + 18 * Nat.clog 2 (w + 1) + 12 * Nat.clog 2 n := by
  circuit_bound [circuit, phase, productSum]

/-- Polynomial gate count includes all unused fallback gates in the balanced construction. -/
theorem size_circuit_le (n w : ℕ) :
    (circuit n w).size ≤ 131 * (n + 1) * (w + 1) ^ 2 := by
  unfold circuit
  split_ifs with hw
  · simp only [circuit_simps, phase, productSum]
    nlinarith [size_decodeWord_le w, Modular.size_subtract_le w, Modular.size_innerProduct_le n w,
      Nat.zero_le (n * w), Nat.zero_le (n * w ^ 2)]
  · simp only [Circuit.size_oneGate]
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * w ^ 2)]

/-- The serialized contract required by generic refresh: every well-sized raw pair is covered. -/
theorem correct (n w : ℕ) (secret ciphertext : List Bool)
    (hs : secret.length = n * w)
    (hc : ciphertext.length = ((n + 1) * w) * ((n + 1) * w)) :
    (circuit n w).eval interpretation (ofList (inputWidth n w) (secret ++ ciphertext)) 0 =
      decryptSerialized n w secret ciphertext := by
  change (circuit n w).eval interpretation
    (ofList (n * w + ((n + 1) * w) * ((n + 1) * w)) (secret ++ ciphertext)) 0 = _
  rw [ofList_append hs hc, eval_circuit, decryptSerialized_eq]
  simp only [inputSecret, inputCiphertext, fstBits_append, sndBits_append,
    ofFn_ofList hs, ofFn_ofList hc]

end Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

end

/-! ### Concrete depth fit for GSW decryption -/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

open Circuits Circuits.Boolean

private theorem clog_width_le (security : ℕ) :
    Nat.clog 2 (DepthParameters.width security + 1) ≤
      15 + 2 * DepthParameters.logSize security := by
  dsimp only [DepthParameters.width]
  nat_log

private theorem clog_dimension_le (security : ℕ) :
    Nat.clog 2 (Parameters.dimension security) ≤ DepthParameters.logSize security := by
  dsimp only [Parameters.dimension, DepthParameters.logSize]
  nat_log

/-- Two microlevels per De Morgan level of the complete raw decryptor fit the budget. -/
theorem layers_le_depthBudget (security : ℕ) :
    (Layered.compile (inputWidth (Parameters.dimension security) (DepthParameters.width security))
      (circuit (Parameters.dimension security) (DepthParameters.width security)).code).1.length ≤
      DepthParameters.depthBudget security := by
  rw [Layered.length_compile, DepthParameters.depthBudget]
  have hd := depth_circuit_le (Parameters.dimension security) (DepthParameters.width security)
  have hw := clog_width_le security
  have hn := clog_dimension_le security
  have ht := DepthParameters.two_le_logSize security
  omega

/-- The NAND extension adds at most two De Morgan levels to the complete raw decryptor. -/
theorem depth_augment_le (n w : ℕ) :
    (augmentNand (circuit n w)).depth ≤
      30 + 18 * Nat.clog 2 (w + 1) + 12 * Nat.clog 2 n := by
  have hn : nandCircuit.depth ≤ 2 := by decide
  circuit_bound [augmentNand, Circuit.parallel]

/-- Two microlevels per De Morgan level, including the actual NAND augmentation, fit the budget. -/
theorem layers_augment_le_depthBudget (security : ℕ) :
    (Layered.compile
      (inputWidth (Parameters.dimension security) (DepthParameters.width security) +
        inputWidth (Parameters.dimension security) (DepthParameters.width security))
      (augmentNand
      (circuit (Parameters.dimension security) (DepthParameters.width security))).code).1.length ≤
      DepthParameters.depthBudget security := by
  rw [Layered.length_compile, DepthParameters.depthBudget]
  have hd := depth_augment_le (Parameters.dimension security) (DepthParameters.width security)
  have hw := clog_width_le security
  have hn := clog_dimension_le security
  have ht := DepthParameters.two_le_logSize security
  omega

end Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

end

/-! ### Native generation of GSW decryption circuits -/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

open Circuits Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private def rowCode (n w : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([], (List.range w).map fun i => n * w + (w - 1) * ((n + 1) * w) + i)

private def productInputsCode (n w : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([], List.range (n * w) ++ (List.range (n * w)).map
    (fun i => n * w + (w - 1) * ((n + 1) * w) + (w + i)))

private theorem productInputsCode_eq (n w : ℕ)
    (prodWires : Fin (n * w + n * w) → Fin (inputWidth n w))
    (hL : ∀ i : Fin (n * w), (prodWires (Fin.castAdd (n * w) i)).val = i.val)
    (hR : ∀ i : Fin (n * w),
      (prodWires (Fin.natAdd (n * w) i)).val = n * w + (w - 1) * ((n + 1) * w) + (w + i.val)) :
    productInputsCode n w = (Circuit.wiring signature prodWires).code := by
  refine Prod.ext rfl ?_
  change List.range (n * w) ++ _ = List.ofFn (fun i => (prodWires i).val)
  rw [List.ofFn_add]
  change _ ++ _ = List.ofFn (fun i : Fin (n * w) =>
      (prodWires (Fin.castAdd (n * w) i)).val) ++ _
  congr 1
  · refine List.ext_getElem (by simp) fun i _ hi' => ?_
    simpa only [List.getElem_range, List.getElem_ofFn] using (hL ⟨i, by simpa using hi'⟩).symm
  · refine List.ext_getElem (by simp) fun i _ hi' => ?_
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using
      (hR ⟨i, by simpa using hi'⟩).symm

private def decoderCode (w : ℕ) : List (Op × List ℕ) × List ℕ :=
  if w = 0 then ([(.const false, [])], [w])
  else if w = 1 then ([], [0])
  else formulaCode w ((Formula.input (n := 2) 0).xor (.input 1)) ![w - 1, w - 2]

private theorem decoderCode_eq_of_pos : ∀ (w : ℕ) (hw : 0 < w),
    decoderCode w =
      (if _ : w = 1 then Circuit.wiring signature (fun _ : Fin 1 => ⟨0, hw⟩)
       else ((Formula.input ⟨w - 1, by omega⟩).xor (.input ⟨w - 2, by omega⟩)).toCircuit).code
  | 0, hw => (Nat.lt_irrefl 0 hw).elim
  | 1, _ => rfl
  | w + 2, _ => by
    let wires : Fin 2 → Fin (w + 2) := ![⟨w + 1, by omega⟩, ⟨w, by omega⟩]
    have he : (fun i => (wires i).val) = ![w + 1, w] := funext fun i => by fin_cases i <;> rfl
    have ht := formulaCode_eq_code ((Formula.input (n := 2) 0).xor (.input 1)) wires
    rw [he] at ht
    have hf : (((Formula.input (n := 2) 0).xor (.input 1)).rename wires) =
        (Formula.input ⟨w + 1, by omega⟩).xor (.input ⟨w, by omega⟩) := by
      simp only [Formula.rename, Formula.xor, Formula.and, Formula.or, Formula.not,
        Formula.gate_bind]
      refine congrArg (Formula.gate _) (funext fun i => ?_)
      fin_cases i <;> refine congrArg (Formula.gate _) (funext fun j => ?_) <;> fin_cases j
      · rfl
      · exact congrArg (Formula.gate _) (funext (Fin.cases rfl fun k => k.elim0))
      · exact congrArg (Formula.gate _) (funext (Fin.cases rfl fun k => k.elim0))
      · rfl
    rw [hf] at ht
    simpa [decoderCode] using ht

/-- Generate the full selected-row GSW decryptor, including width-zero fallback behavior. -/
def code (n w : ℕ) : List (Op × List ℕ) × List ℕ :=
  private_decl% (if w = 0 then ([(.const false, [])], [inputWidth n w])
  else compCode (inputWidth n w) (decoderCode w)
    (compCode (inputWidth n w) (Modular.subtract w).code
      (appendCode (inputWidth n w) (rowCode n w)
        (compCode (inputWidth n w) (Modular.innerProduct n w).code
          (productInputsCode n w)))))

/-- The native constructor returns every gate and designated output of the actual circuit. -/
theorem code_eq_code (n w : ℕ) : code n w = (circuit n w).code := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [circuit_zero]
    rfl
  · have hw' : 0 < w := Nat.pos_of_ne_zero hw
    obtain ⟨rowWires, prodWires, hrow, hL, hR, hcirc⟩ := exists_circuit_of_pos n w hw'
    have hrowCode : rowCode n w = (Circuit.wiring signature rowWires).code := by
      symm
      exact Circuit.code_wiring_eq_map hrow
    change (if w = 0 then _ else _) = _
    rw [ite_eq_right hw, hcirc, decoderCode_eq_of_pos w hw', hrowCode,
      productInputsCode_eq n w prodWires hL hR,
      compCode_code, appendCode_code, compCode_code, compCode_code]

/-- One native polynomial-time algorithm generates the full decryptor from unary parameters. -/
theorem computableInPolyTime_code :
    ComputableInPolyTime (fun p : ℕ × ℕ => code p.1 p.2)
      (encProd encUnary encUnary) encCode := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => rowCode p.1 p.2)
      (encProd encUnary encUnary) encCode := by realize_ppt [rowCode]
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => productInputsCode p.1 p.2)
      (encProd encUnary encUnary) encCode := by
    have _ := range_binary.comp (g := fun p : ℕ × ℕ => p.1 * p.2) (by realize_ppt)
    realize_ppt [productInputsCode]
  have _ : ComputableInPolyTime decoderCode encUnary encCode := by
    have _ : ComputableInPolyTime (fun w : ℕ =>
        formulaCode w ((Formula.input (n := 2) 0).xor (.input 1)) ![w - 1, w - 2])
        encUnary encCode := by
      refine computableInPolyTime_formulaCode _ unary_to_binary fun i => ?_
      fin_cases i
      · exact unary_to_binary.comp (g := fun w => w - 1) (by realize_ppt)
      · exact unary_to_binary.comp (g := fun w => w - 2) (by realize_ppt)
    realize_ppt [decoderCode]
  realize_ppt [code]

/-- Generate the actual circuit together with its unary input arity in native polynomial time. -/
theorem computableInPolyTime_circuit :
    ComputableInPolyTime (fun p : ℕ × ℕ =>
      (⟨inputWidth p.1 p.2, circuit p.1 p.2⟩ : Σ m, Circuit signature m 1))
      (encProd encUnary encUnary) (encCircuit 1) :=
  ((by realize_ppt : ComputableInPolyTime (fun p : ℕ × ℕ => inputWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary).prod computableInPolyTime_code).of_enc_eq fun p => by
    simp only [encCircuit_apply, code_eq_code]

/-- Generate the complete layered NAND augmentation, including its schedule and selectors. -/
theorem computableInPolyTime_layeredAugment :
    ComputableInPolyTime (fun p : ℕ × ℕ =>
      Layered.compile (inputWidth p.1 p.2 + inputWidth p.1 p.2)
        (augmentNand (circuit p.1 p.2)).code)
      (encProd encUnary encUnary) Layered.encCompiled := by
  have hv := (Boolean.computableInPolyTime_arity_code 1).comp
    (computableInPolyTime_augmentNand.comp computableInPolyTime_circuit)
  exact Layered.computableInPolyTime_compile hv.fst' hv.snd'

end Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

end

/-! ### Base bootstrappable GSW scheme -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW.DepthParameters

open Circuits Circuits.Boolean Probability Turing.MultiTapeTM
open Parameters (dimension noise)

/-- Secret words hold `dimension` residues of `width` bits. -/
def secretWidth (security : ℕ) : ℕ := dimension security * width security

/-- Ciphertext words hold a square bit matrix with `rows` rows and columns. -/
def ciphertextWidth (security : ℕ) : ℕ := rows security * rows security

/-- GSW at the logarithmic-depth family. Evaluation is the deterministic layered evaluator and
reads no key. The permitted circuits are those of depth at most `depthBudget / 2`, the depth
whose compiled NAND schedule the noise margin covers. -/
noncomputable def scheme : Scheme where
  keyGen security := LWE.keyGenSerialized (dimension security) (samples security) (width security)
    (noise security)
  encrypt security := encryptSerialized (dimension security) (samples security) (width security)
  decrypt security := decryptSerialized (dimension security) (width security)
  evaluate security _ C inputs :=
    pure (evaluateCircuit (dimension security) (width security) C inputs)
  permitted security C := 2 * C.2.depth ≤ depthBudget security

private theorem samples_pos (security : ℕ) : 0 < samples security :=
  Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (width_pos security)) _

/-- Encryption and evaluation of every permitted circuit are perfectly correct. -/
theorem correct : scheme.Correct where
  decrypt_encrypt security keys hkeys μ ciphertext hciphertext := by
    simp only [scheme] at hkeys hciphertext ⊢
    exact keyGenSerialized_encrypt_correct
      (show 0 < dimension security from Nat.succ_pos security) (samples_pos security)
      (width_pos security)
      (by simpa only [Nat.mul_assoc, modulus] using fresh_margin security) hkeys μ hciphertext
  decrypt_evaluate security keys hkeys C hC bits inputs hbits hinputs ciphertext hciphertext := by
    simp only [scheme, Scheme.FreshInputs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at *
    subst hciphertext
    exact (evaluateCircuit_correct
      (show 0 < dimension security from Nat.succ_pos security) (samples_pos security)
      (width_pos security) hkeys C (noise_margin_of_le hC) hbits hinputs).2

/-- Secret keys, fresh ciphertexts and evaluation outputs have fixed widths. -/
theorem fixedWidth : scheme.FixedWidth secretWidth ciphertextWidth where
  secret_length security keys hkeys := by
    simp only [scheme, LWE.eval_keyGenSerialized, PMF.mem_support_map_iff] at hkeys
    obtain ⟨typedKeys, _, rfl⟩ := hkeys
    exact LWE.length_serializeSecret _
  encrypt_length security keys hkeys μ ciphertext hciphertext := by
    simp only [scheme] at hkeys hciphertext
    exact (boundedError_encryptSerialized
      (show 0 < dimension security from Nat.succ_pos security) (samples_pos security)
      hkeys μ hciphertext).1.trans (pow_two _)
  evaluate_length security keys hkeys C _ bits inputs hbits hinputs ciphertext hciphertext := by
    simp only [scheme, Scheme.FreshInputs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at *
    subst hciphertext
    exact (boundedError_evaluateCircuit C hbits
      (hinputs.imp fun μ c hc =>
        boundedError_encryptSerialized
          (show 0 < dimension security from Nat.succ_pos security) (samples_pos security)
          hkeys μ hc)).1.trans (pow_two _)

/-- The actual raw-input GSW decryption circuits, secret bits first. -/
def decryptionCircuits : DecryptionCircuits scheme secretWidth ciphertextWidth where
  circuit security := DecryptionCircuit.circuit (dimension security) (width security)
  correct _ secret ciphertext hsecret hciphertext :=
    DecryptionCircuit.correct _ _ secret ciphertext hsecret hciphertext

/-- The decryption circuit and its NAND augmentation are permitted at every security parameter,
so GSW is bootstrappable for the identity and NAND gates [Gentry2009, Definition 5]. -/
theorem bootstrappable : Scheme.Bootstrappable decryptionCircuits where
  decrypt_mem security := by
    have h := DecryptionCircuit.layers_le_depthBudget security
    rwa [Layered.length_compile] at h
  nand_mem security := by
    have h := DecryptionCircuit.layers_augment_le_depthBudget security
    rwa [Layered.length_compile] at h

/-- Key generation is strict PPT in the unary security parameter. -/
theorem isPPTOn_keyGen : IsPPTOn encUnary (encProd encBits encBits) scheme.keyGen :=
  LWE.isPPTOn_keyGenSerialized Parameters.computableInPolyTime_dimension
    computableInPolyTime_samples computableInPolyTime_width
    Parameters.computableInPolyTime_noise

/-- Encryption is strict PPT on every public word and message. -/
theorem isPPTOn_encrypt : IsPPTOn (encKeyedInput encBool) encBits
    (fun (n, pk, bit) => scheme.encrypt n pk bit) := by
  realize_ppt [scheme]

/-- Decryption runs in native polynomial time on every raw secret and ciphertext word. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) => scheme.decrypt n sk c)
      (encKeyedInput encBits) encBool :=
  computableInPolyTime_decryptSerialized (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

/-- Evaluation is strict PPT on every security parameter, public word, circuit and input list;
it samples no coins. -/
theorem isPPTOn_evaluate :
    IsPPTOn (encProd encUnary (encProd encBits (encProd (encCircuit 1) (encList encBits))))
      encBits (fun (n, pk, C, cts) => scheme.evaluate n pk C cts) := by
  realize_ppt [scheme]

/-- The decryption circuits, with their unary input arity, have a native generator. -/
theorem computableInPolyTime_decryptionCircuits :
    ComputableInPolyTime
      (fun security => (⟨_, decryptionCircuits.circuit security⟩ : Σ k, Circuit signature k 1))
      encUnary (encCircuit 1) :=
  DecryptionCircuit.computableInPolyTime_circuit.comp
    (g := fun security => (dimension security, width security)) (by realize_ppt)

/-- The scheme's key generation and encryption are IND-CPA under decision LWE for exactly this
family's dimensions, modulus and centered-binomial noise. -/
theorem indCPA_scheme
    (hLWE : DecisionLWE dimension samples width (fun k => LWE.noiseLaw (width k) (noise k))) :
    Encryption.INDCPA scheme.keyGen scheme.encrypt :=
  indCPA hLWE

end Cslib.Crypto.Homomorphic.GSW.DepthParameters

end

/-! ### Leveled and fully homomorphic encryption -/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DepthParameters

open Circuits Probability Turing.MultiTapeTM
open Parameters (dimension noise)
open scoped NNReal

/-- The base GSW secret width `dimension k * width k` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_secretWidth :
    ComputableInPolyTime secretWidth encUnary encUnary := by
  fun_prop [secretWidth]

/-- For any polynomial-time unary budget family, the unified base reduction `leveledAdversary`
for the leveled GSW scheme is native strict PPT. -/
theorem isPPT_leveledAdversary {budget : ℕ → ℕ}
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT) :
    (Leveled.leveledAdversary scheme (fun k => 2 * budget k) secretWidth adversary).IsPPT :=
  Leveled.isPPT_leveledAdversary isPPTOn_encrypt hadversary isPPTOn_keyGen
    (by fun_prop) computableInPolyTime_secretWidth

/-- Exact concrete-security reduction loss of the leveled GSW scheme to the base GSW scheme
([Gentry2009], Section 2, Theorem 4, p. 171, up to a constant factor in the loss;
the running-time clause is not formalized). -/
theorem advantage_leveled_eq (budget : ℕ → ℕ) (adversary : Encryption.Adversary)
    (security : ℕ) :
    Encryption.advantage (Encryption.game (Leveled.scheme decryptionCircuits budget).keyGen
      (Leveled.scheme decryptionCircuits budget).encrypt adversary) security =
    4 * (dyadicSize (2 * budget security) : ℝ≥0) * dyadicSize (secretWidth security) *
      Encryption.advantage (Encryption.game scheme.keyGen scheme.encrypt
        (Leveled.leveledAdversary scheme (fun k => 2 * budget k) secretWidth adversary)) security :=
  Leveled.advantage_scheme_eq_leveledAdversary decryptionCircuits budget secretWidth adversary
    security (secretWidth security) (fixedWidth.secret_length security) le_rfl

/-- One uniform reduction bounds the base GSW scheme's chosen-message advantage by twice its
decision-LWE advantage plus `hidingError`. -/
theorem advantage_scheme_le (adversary : Encryption.Adversary) (security : ℕ) :
    Encryption.advantage (Encryption.game scheme.keyGen scheme.encrypt adversary) security ≤
    2 * Game.advantage
      (distinguishingGame
        (LWE.realEnsemble dimension samples width
          (fun k => LWE.noiseLaw (width k) (noise k)) security)
        (lweDistinguisher dimension samples width adversary security))
      (distinguishingGame
        (LWE.uniformEnsemble dimension samples width security)
        (lweDistinguisher dimension samples width adversary security)) +
      hidingError (dimension security) (samples security) (width security) := by
  have h := GSW.advantage_game_le dimension samples width noise adversary security
  have hfg :
      Encryption.advantage (Encryption.game scheme.keyGen scheme.encrypt adversary) security =
      Encryption.advantage
        (Encryption.game (fun k => LWE.keyGenSerialized (dimension k) (samples k) (width k)
            (noise k))
          (fun k => encryptSerialized (dimension k) (samples k) (width k)) adversary) security :=
    congrArg₂
      (fun kg enc => Encryption.advantage (Encryption.game kg enc adversary) security)
      rfl rfl
  exact hfg.trans_le h

/-- Concrete-security bound for the leveled GSW scheme in terms of the decision-LWE distinguisher
advantage and `hidingError` ([Gentry2009], Section 2, Theorem 4, p. 171, up to a constant factor
in the loss; the running-time clause is not formalized). -/
theorem advantage_leveled_le (budget : ℕ → ℕ) (adversary : Encryption.Adversary)
    (security : ℕ) :
    Encryption.advantage (Encryption.game (Leveled.scheme decryptionCircuits budget).keyGen
      (Leveled.scheme decryptionCircuits budget).encrypt adversary) security ≤
    4 * (dyadicSize (2 * budget security) : ℝ≥0) * dyadicSize (secretWidth security) *
      (2 * Game.advantage
        (distinguishingGame
          (LWE.realEnsemble dimension samples width
            (fun k => LWE.noiseLaw (width k) (noise k)) security)
          (lweDistinguisher dimension samples width
            (Leveled.leveledAdversary scheme (fun k => 2 * budget k) secretWidth adversary)
            security))
        (distinguishingGame
          (LWE.uniformEnsemble dimension samples width security)
          (lweDistinguisher dimension samples width
            (Leveled.leveledAdversary scheme (fun k => 2 * budget k) secretWidth adversary)
            security)) +
        hidingError (dimension security) (samples security) (width security)) :=
  (advantage_leveled_eq budget adversary security).trans_le
    (mul_le_mul_of_nonneg_left
      (advantage_scheme_le
        (Leveled.leveledAdversary scheme (fun k => 2 * budget k) secretWidth adversary) security)
      zero_le)

/-- The leveled GSW scheme's complete tagged decryption algorithm has a uniformly generated family
of polynomial-size circuits on the derived widths
`(3 * secretWidth k + 1) + (ciphertextWidth k + 1)`, shared across all depth budgets and requiring
no computational assumption. -/
theorem exists_leveled_decrypt_circuits :
    ∃ circuits : ∀ k, Circuit Boolean.signature
        ((3 * secretWidth k + 1) + (ciphertextWidth k + 1)) 1,
      ComputableInPolyTime
        (fun k => (⟨_, circuits k⟩ : Σ m, Circuit Boolean.signature m 1))
        encUnary (Boolean.encCircuit 1) ∧
      PolynomiallyBounded (fun k => (circuits k).size) ∧
      ∀ (budget : ℕ → ℕ) k (sk ciphertext : List Bool),
        sk.length = 3 * secretWidth k + 1 →
        ciphertext.length = ciphertextWidth k + 1 →
        (circuits k).eval Boolean.interpretation
            (BitString.ofList ((3 * secretWidth k + 1) + (ciphertextWidth k + 1))
              (sk ++ ciphertext)) 0 =
          (Leveled.scheme decryptionCircuits budget).decrypt k sk ciphertext :=
  Leveled.exists_uniform_decrypt_circuits decryptionCircuits
    computableInPolyTime_decryptionCircuits computableInPolyTime_secretWidth

/-- Leveled FHE from GSW under decision LWE for this family, with quasi-polynomial modulus.
One uniformly generated polynomial-size circuit family computes the common decryption algorithm
`Leveled.decrypt decryptionCircuits`, which is natively computable, and the key and ciphertext
widths are fixed polynomials; all of these are chosen before the depth. Every polynomially
bounded depth family is then covered by an actual scheme with an efficiently computable budget
and exactly that decryption algorithm: it is correct for every circuit of the requested depth,
has the fixed widths, native algorithms and IND-CPA security. No circular-security assumption is
used. -/
theorem exists_leveled_of_decisionLWE
    (hLWE : DecisionLWE dimension samples width (fun k => LWE.noiseLaw (width k) (noise k))) :
    ∃ circuits : ∀ k, Circuit Boolean.signature
        ((3 * secretWidth k + 1) + (ciphertextWidth k + 1)) 1,
      ComputableInPolyTime
        (fun k => (⟨_, circuits k⟩ : Σ m, Circuit Boolean.signature m 1))
        encUnary (Boolean.encCircuit 1) ∧
      PolynomiallyBounded (fun k => (circuits k).size) ∧
      (∀ k (sk ciphertext : List Bool), sk.length = 3 * secretWidth k + 1 →
        ciphertext.length = ciphertextWidth k + 1 →
        (circuits k).eval Boolean.interpretation
            (BitString.ofList ((3 * secretWidth k + 1) + (ciphertextWidth k + 1))
              (sk ++ ciphertext)) 0 =
          Leveled.decrypt decryptionCircuits k sk ciphertext) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) => Leveled.decrypt decryptionCircuits n sk c)
        (encKeyedInput encBits) encBool ∧
      PolynomiallyBounded (fun k => 3 * secretWidth k + 1) ∧
      PolynomiallyBounded (fun k => ciphertextWidth k + 1) ∧
      ∀ depth : ℕ → ℕ, PolynomiallyBounded depth →
        ∃ budget : ℕ → ℕ,
          ComputableInPolyTime budget encUnary encUnary ∧
          (∀ k, depth k ≤ budget k) ∧
          (Leveled.scheme decryptionCircuits budget).decrypt =
            Leveled.decrypt decryptionCircuits ∧
          (Leveled.scheme decryptionCircuits budget).Correct ∧
          (∀ k c, c.2.depth ≤ depth k → (Leveled.scheme decryptionCircuits budget).permitted k c) ∧
          (Leveled.scheme decryptionCircuits budget).FixedWidth (fun k => 3 * secretWidth k + 1)
            (fun k => ciphertextWidth k + 1) ∧
          IsPPTOn encUnary (encProd encBits encBits)
            (Leveled.scheme decryptionCircuits budget).keyGen ∧
          IsPPTOn (encKeyedInput encBool) encBits
            (fun (n, pk, bit) => (Leveled.scheme decryptionCircuits budget).encrypt n pk bit) ∧
          IsPPTOn
            (encProd encUnary (encProd encBits
              (encProd (Boolean.encCircuit 1) (encList encBits))))
            encBits
            (fun (n, pk, C, cts) =>
              (Leveled.scheme decryptionCircuits budget).evaluate n pk C cts) ∧
          Encryption.INDCPA (Leveled.scheme decryptionCircuits budget).keyGen
            (Leveled.scheme decryptionCircuits budget).encrypt := by
  have hD := computableInPolyTime_decryptionCircuits
  obtain ⟨circuits, hgen, hsize, hcircuits⟩ := exists_leveled_decrypt_circuits
  obtain ⟨hsecret, hciphertext⟩ := Leveled.polynomiallyBounded_widths decryptionCircuits hD
  refine ⟨circuits, hgen, hsize, hcircuits (fun _ => 0),
    Leveled.computableInPolyTime_scheme_decrypt decryptionCircuits hD (fun _ => 0),
    hsecret, hciphertext, fun depth hdepth => ?_⟩
  obtain ⟨budget, hbudget, hle, hcorrect, hpermitted, hwidth, -, -, hkeyGen, hencrypt, -,
      hevaluate, hsecure⟩ :=
    Leveled.exists_scheme_of_polynomiallyBounded decryptionCircuits correct fixedWidth
      bootstrappable (indCPA_scheme hLWE) isPPTOn_keyGen isPPTOn_encrypt isPPTOn_evaluate hD
      hdepth
  exact ⟨budget, hbudget, hle, rfl, hcorrect, hpermitted, hwidth, hkeyGen,
    hencrypt, hevaluate, hsecure⟩

/-- Fully homomorphic encryption from GSW: under decision LWE for this family, with
quasi-polynomial modulus, and the explicit one-key circular-security assumption for the base
scheme, the self-loop construction correctly evaluates every finite circuit. Its widths are those
of GSW, its decryption circuits have polynomial size, its four algorithms are native, and it is
IND-CPA. -/
theorem fullyHomomorphic_of_decisionLWE_of_circularSecure
    (hLWE : DecisionLWE dimension samples width (fun k => LWE.noiseLaw (width k) (noise k)))
    (hcircular : Encryption.CircularSecure scheme.keyGen scheme.encrypt) :
    (FixedKey.scheme decryptionCircuits).Correct ∧
      (∀ k c, (FixedKey.scheme decryptionCircuits).permitted k c) ∧
      (FixedKey.scheme decryptionCircuits).FixedWidth secretWidth ciphertextWidth ∧
      PolynomiallyBounded secretWidth ∧ PolynomiallyBounded ciphertextWidth ∧
      PolynomiallyBounded
        (fun k => ((FixedKey.decryptionCircuits decryptionCircuits).circuit k).size) ∧
      IsPPTOn encUnary (encProd encBits encBits) (FixedKey.scheme decryptionCircuits).keyGen ∧
      IsPPTOn (encKeyedInput encBool) encBits
        (fun (n, pk, bit) => (FixedKey.scheme decryptionCircuits).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) =>
          (FixedKey.scheme decryptionCircuits).decrypt n sk c)
        (encKeyedInput encBits) encBool ∧
      IsPPTOn
        (encProd encUnary (encProd encBits
          (encProd (Boolean.encCircuit 1) (encList encBits))))
        encBits
        (fun (n, pk, C, cts) => (FixedKey.scheme decryptionCircuits).evaluate n pk C cts) ∧
      Encryption.INDCPA (FixedKey.scheme decryptionCircuits).keyGen
        (FixedKey.scheme decryptionCircuits).encrypt :=
  FixedKey.fullyHomomorphic decryptionCircuits correct fixedWidth bootstrappable
    (indCPA_scheme hLWE) hcircular isPPTOn_keyGen isPPTOn_encrypt isPPTOn_evaluate
    computableInPolyTime_decryptionCircuits

end Cslib.Crypto.Homomorphic.GSW.DepthParameters

end
