/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Basic
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Family
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Hessenberg
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Program
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Perm5
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.NC1ToNC0

/-!
# Concrete Non-Vacuity and Execution Witnesses for AIK Randomized Encodings

External execution, correctness, privacy, locality, degree, uniform-PPT, and negative boundary
witnesses for `Cslib.Crypto.RandomizedEncoding.AIK`:

* Exact `hessenbergDet` agreement with `Matrix.det` over `ZMod 2` on concrete `1×1`, `2×2`, and
  `3×3` subdiagonal-1 Hessenberg matrices;
* Concrete `xorSplitDecode (xorSplitEncode T w z) = parity 4 T` execution witness;
* Concrete negative witnesses showing `0 : Matrix (Fin 2) (Fin 2) (ZMod 2)` fails `IsHessenberg`
  and a non-constant encoding fails `HasLocality 0`;
* Non-trivial `m = 3 > 1` width-2, length-2 permutation branching-program round-trip and full
  correctness, zero-distance simulation privacy, split locality `(1, 3)`, `NC⁰_4` locality,
  `𝔽₂`-degree `≤ 3`, and `ℤ`-degree `≤ 4` witnesses;
* Concrete `NC1Circuit 1` witnesses (`idCircuit`, `notCircuit`, `andCircuit`, `orCircuit`):
  executable end-to-end word-level `aikPerm5EncodeWord` / `aikPerm5DecodeWord` round-trips,
  `m = 0` and empty `Perm5Desc` boundary witnesses, direct evaluation of `evalPerm5List` on
  `barringtonCompile 1 andCircuit`, concrete scaling uniform-PPT witnesses (`endpointsAndCircuit`,
  `xorChainPerm5`, `aikPerm5Family_isUniformPPT`, `aikNC1Family_isUniformPPT`,
  `aikNC1Family_encode_ppt`), PRG-composition `ℤ`-degree `≤ 3 * d + 1`, and an `n = 0` boundary
  witness for `aik_nc1_to_nc0`.
-/

public section

namespace CslibFrontierTests.Crypto.AIKRandomizedEncoding

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits Cslib.Probability
open Cslib.Crypto.RandomizedEncoding.AIK Turing.MultiTapeTM

/-! ### 1. Concrete Hessenberg Determinant, XOR-Splitting, and Negative Witnesses -/

/-- Concrete `1×1`, `2×2`, and `3×3` subdiagonal-1 Hessenberg matrices over `ZMod 2` where
`hessenbergDet` agrees with `bitEquiv M.det`. -/
theorem witness_hessenbergDet_concrete :
    hessenbergDet (fun i j => if hi : i < 1 then if hj : j < 1 then
        bitEquiv ((!![(1 : ZMod 2)] : Matrix (Fin 1) (Fin 1) (ZMod 2)) ⟨i, hi⟩ ⟨j, hj⟩)
        else false else false) 1 =
      bitEquiv (!![(1 : ZMod 2)] : Matrix (Fin 1) (Fin 1) (ZMod 2)).det ∧
    hessenbergDet (fun i j => if hi : i < 2 then if hj : j < 2 then
        bitEquiv ((!![(0 : ZMod 2), 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ⟨i, hi⟩ ⟨j, hj⟩)
        else false else false) 2 =
      bitEquiv (!![(0 : ZMod 2), 1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
    hessenbergDet (fun i j => if hi : i < 3 then if hj : j < 3 then
        bitEquiv ((!![(1 : ZMod 2), 0, 1; 1, 1, 0; 0, 1, 1] :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) ⟨i, hi⟩ ⟨j, hj⟩)
        else false else false) 3 =
      bitEquiv (!![(1 : ZMod 2), 0, 1; 1, 1, 0; 0, 1, 1] :
        Matrix (Fin 3) (Fin 3) (ZMod 2)).det := by
  refine ⟨?_, ?_, ?_⟩
  · exact bitEquiv.symm.injective <| by
      rw [bitEquiv_symm_apply, bitEquiv.symm_apply_apply]
      exact hessenbergDet_eq_det !![(1 : ZMod 2)]
        ⟨fun i j => by fin_cases i; fin_cases j; decide,
          fun i j => by fin_cases i; fin_cases j; decide⟩
  · exact bitEquiv.symm.injective <| by
      rw [bitEquiv_symm_apply, bitEquiv.symm_apply_apply]
      exact hessenbergDet_eq_det !![(0 : ZMod 2), 1; 1, 1]
        ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
          fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
  · exact bitEquiv.symm.injective <| by
      rw [bitEquiv_symm_apply, bitEquiv.symm_apply_apply]
      exact hessenbergDet_eq_det !![(1 : ZMod 2), 0, 1; 1, 1, 0; 0, 1, 1]
        ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
          fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-- Concrete `3×3` Hessenberg determinant value check by kernel evaluation (`decide`). -/
theorem witness_hessenbergDet_eval :
    hessenbergDet (fun i j =>
      if i == 0 && j == 0 then true
      else if i == 0 && j == 2 then true
      else if i == 1 && j == 0 then true
      else if i == 1 && j == 1 then true
      else if i == 2 && j == 1 then true
      else if i == 2 && j == 2 then true
      else false) 3 = false := by
  decide

/-- Concrete `xorSplitEncode` / `xorSplitDecode` round-trip on 4-term Boolean vectors by direct
kernel evaluation (`decide`). -/
theorem witness_xorSplit_roundtrip :
    let T : BitString 4 := ![true, false, true, true]
    let w : BitString 4 := ![false, true, true, false]
    let z : BitString 3 := ![true, true, false]
    xorSplitDecode (xorSplitEncode T w z) = true := by
  decide

/-- Negative witness: the `2×2` zero matrix is not subdiagonal-1 upper-Hessenberg (`IsHessenberg`),
because entry `(1, 0)` is `0 ≠ 1`. -/
theorem witness_not_isHessenberg_zero :
    ¬ Boolean.IsHessenberg (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro h
  have h10 := h.2 1 0 rfl
  simp at h10

/-- Negative witness: a 1-bit identity encoding does not have locality `0`. -/
theorem witness_not_hasLocality_zero :
    let E : BitRandomizedEncoding 1 :=
      { randLen := 0
        outLen := 1
        encode := fun x _ => x
        decode := fun y => y 0
        sim := fun b => pure (fun _ => b) }
    ¬ E.HasLocality 0 := by
  intro E hloc
  have hcard := hloc 0
  have hmem : (Sum.inl 0 : Fin 1 ⊕ Fin 0) ∈ essVars (E.outputBit 0) :=
    (mem_essVars_iff _ _).2 ⟨fun _ => false, by decide⟩
  have hpos : 0 < (essVars (E.outputBit 0)).card := Finset.card_pos.2 ⟨_, hmem⟩
  omega

/-! ### 2. Non-Trivial `m = 3 > 1` Branching-Program AIK Encoding Witness -/

/-- Width-2, length-2 permutation branching program (`bpDim 2 2 = 3 > 1`) computing 2-input XOR
with swapping permutation `Equiv.swap 0 1`. -/
@[expose] def xorBP2 : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 2)) :=
  FreeMonoid.ofList
    [Instruction.cond 0 (Equiv.swap 0 1) 1, Instruction.cond 1 (Equiv.swap 0 1) 1]

/-- Kernel-checked `m = 3 > 1` round-trip of `aikEncodeOfMatrix` / `aikDecodeOfDim` on `xorBP2`
(exercising `3×3` Hessenberg elimination, `L`/`R` randomization, and 9-term XOR-splitting). -/
theorem witness_aikProgram_m3_roundtrip :
    let rand : BitString (aikRandLen 3) := fun k => decide (k.val % 3 = 1)
    aikDecodeOfDim 3 (aikEncodeOfMatrix (bpMatrix xorBP2 0 1 ![false, false]) rand) = false ∧
      aikDecodeOfDim 3 (aikEncodeOfMatrix (bpMatrix xorBP2 0 1 ![false, true]) rand) = true ∧
      aikDecodeOfDim 3 (aikEncodeOfMatrix (bpMatrix xorBP2 0 1 ![true, false]) rand) = true ∧
      aikDecodeOfDim 3 (aikEncodeOfMatrix (bpMatrix xorBP2 0 1 ![true, true]) rand) = false := by
  decide

/-- Full correctness, zero-distance simulation privacy, split locality `(1, 3)`, `NC^0_4` locality,
`𝔽₂`-degree `≤ 3`, and `ℤ`-degree `≤ 4` witness on `xorBP2` (`m = 3 > 1`). -/
theorem witness_aikEncodingOfProgram_xorBP2 :
    (aikEncodingOfProgram xorBP2 0 1).IsCorrect (fun x => xor (x 0) (x 1)) ∧
      (aikEncodingOfProgram xorBP2 0 1).IsPerfectlyPrivate (fun x => xor (x 0) (x 1)) ∧
      (aikEncodingOfProgram xorBP2 0 1).HasSplitLocality 1 3 ∧
      (aikEncodingOfProgram xorBP2 0 1).HasLocality 4 ∧
      (aikEncodingOfProgram xorBP2 0 1).HasF2Degree 3 ∧
      (aikEncodingOfProgram xorBP2 0 1).HasZDegree 4 := by
  have hcomp : xorBP2.Computes (Equiv.swap 0 1) (fun x => xor (x 0) (x 1)) := fun x => by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [xorBP2, MonoidProgram.eval_eq_prod, Instruction.eval, Instruction.cond, hx0, hx1]
  exact ⟨aikEncodingOfProgram_correct (by decide) (by decide) hcomp,
    aikEncodingOfProgram_private (by decide) (by decide) hcomp,
    aikEncodingOfProgram_splitLocality xorBP2 0 1,
    aikEncodingOfProgram_locality xorBP2 0 1,
    aikEncodingOfProgram_f2Degree xorBP2 0 1,
    aikEncodingOfProgram_zDegree xorBP2 0 1⟩

/-- Degenerate `L = 0` empty-program correctness and privacy witness (verifying no `1 ≤ L`
hypothesis is needed). -/
theorem witness_aikEncodingOfProgram_empty :
    let P : MonoidProgram (Fin 1) Bool (Equiv.Perm (Fin 2)) := FreeMonoid.ofList []
    (aikEncodingOfProgram P 0 1).IsCorrect (fun _ => false) ∧
      (aikEncodingOfProgram P 0 1).IsPerfectlyPrivate (fun _ => false) := by
  intro P
  have hcomp : MonoidProgram.Computes P (Equiv.swap 0 1) (fun _ => false) := fun _ => rfl
  exact ⟨aikEncodingOfProgram_correct (by decide) (by decide) hcomp,
    aikEncodingOfProgram_private (by decide) (by decide) hcomp⟩

/-! ### 3. Concrete `NC1Circuit 1` Witnesses and Executable Word-Level AIK Round-Trips -/

/-- 1-input identity circuit of depth `0` in `NC1Circuit 1`. -/
@[expose] def idCircuit : NC1Circuit 1 where
  numInputs := 1
  hpos := le_rfl
  circuit := ⟨.empty, fun _ => .input 0⟩
  hdepth := by decide

/-- 1-input NOT circuit of depth `1` in `NC1Circuit 1`. -/
@[expose] def notCircuit : NC1Circuit 1 where
  numInputs := 1
  hpos := le_rfl
  circuit := ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩
  hdepth := by decide

/-- 2-input AND circuit of depth `1` in `NC1Circuit 1`. -/
@[expose] def andCircuit : NC1Circuit 1 where
  numInputs := 2
  hpos := by decide
  circuit := ⟨.gate .empty ⟨.and, fun a => if a = 0 then .input 0 else .input 1⟩, fun _ => .gate 0⟩
  hdepth := by decide

/-- 2-input OR circuit of depth `1` in `NC1Circuit 1`. -/
@[expose] def orCircuit : NC1Circuit 1 where
  numInputs := 2
  hpos := by decide
  circuit := ⟨.gate .empty ⟨.or, fun a => if a = 0 then .input 0 else .input 1⟩, fun _ => .gate 0⟩
  hdepth := by decide

/-- Executable word-level end-to-end AIK encode/decode round-trip on `idCircuit` and `notCircuit`,
verified by kernel reduction (`decide`). -/
theorem witness_aikWord_id_not :
    let dId := (barringtonCompile 1 idCircuit).val
    let dNot := (barringtonCompile 1 notCircuit).val
    aikPerm5DecodeWord 1 (aikPerm5EncodeWord dId [true] [true, false, true, false]) = true ∧
      aikPerm5DecodeWord 1 (aikPerm5EncodeWord dId [false] [true, true, false, true]) = false ∧
      aikPerm5DecodeWord 1 (aikPerm5EncodeWord dNot [true] [false, true, true, false]) = false ∧
      aikPerm5DecodeWord 1 (aikPerm5EncodeWord dNot [false] [true, false, false, true]) = true := by
  decide

/-- Executable `m = 0` Hessenberg determinant boundary (`true`, representing `1`) and empty
`Perm5Desc` word-level round-trip witness by kernel reduction (`decide`). -/
theorem witness_aikWord_zero_empty :
    let dEmpty : Perm5Desc := ⟨⟨1, []⟩, le_rfl⟩
    aikPerm5DecodeWord 0 [] = true ∧
      aikPerm5DecodeWord 1 (aikPerm5EncodeWord dEmpty.val [true] [false, true, true, false]) =
        false := by
  decide

/-- Executable non-trivial `m = 2 > 1` word-level `aikMatrixEncodeBit` / `aikPerm5DecodeWord`
round-trip on concrete `2×2` subdiagonal-1 Hessenberg matrices (`det = 1` and `det = 0`), verified
by direct kernel reduction (`decide`). -/
theorem witness_aikWord_m2_roundtrip :
    let m1 : ℕ → ℕ → Bool := fun a b => a == b + 1 || (a == 0 && b == 1)
    let m0 : ℕ → ℕ → Bool := fun a b => a == b + 1
    let r : List Bool := (List.range (aikRandLen 2)).map fun k => decide (k % 3 = 1)
    aikPerm5DecodeWord 2 ((List.range (aikOutLen 2)).map (aikMatrixEncodeBit 2 m1 r)) = true ∧
      aikPerm5DecodeWord 2
        ((List.range (aikOutLen 2)).map (aikMatrixEncodeBit 2 m0 r)) = false := by
  decide

/-- Constructive `barringtonCompile 1 andCircuit` produces a 4-instruction width-5 permutation
branching program whose direct `evalPerm5List` evaluation matches Boolean conjunction on all 4
inputs (length by `decide`, truth table by direct `simp`/`fin_cases` evaluation). -/
theorem witness_barrington_and_truthTable :
    (barringtonCompile 1 andCircuit).val.instrs.length = 4 ∧
      evalPerm5List (by decide : 1 ≤ 2) (barringtonCompile 1 andCircuit).val.instrs
        ![false, false] = 1 ∧
      evalPerm5List (by decide : 1 ≤ 2) (barringtonCompile 1 andCircuit).val.instrs
        ![false, true] = 1 ∧
      evalPerm5List (by decide : 1 ≤ 2) (barringtonCompile 1 andCircuit).val.instrs
        ![true, false] = 1 ∧
      evalPerm5List (by decide : 1 ≤ 2) (barringtonCompile 1 andCircuit).val.instrs
        ![true, true] = canonFiveCycle := by
  have hprog : (barringtonCompile 1 andCircuit).val.instrs =
      perm5And [⟨0, 1, canonFiveCycle⟩] [⟨1, 1, canonFiveCycle⟩] := by
    have hcap : 4 ≤ 4 ^ (Nat.log 2 2 + 1) := by decide
    simp [barringtonCompile, andCircuit, barringtonTable, barringtonGateProg, Circuit.code,
      Program.code, Line.code, capProg, perm5And, perm5Conj, perm5Inv, hcap]
  rw [hprog]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [evalPerm5List, perm5And, perm5Conj, perm5Inv, canonFiveCycle, List.formPerm,
        Equiv.swap_apply_def])

/-- Concrete correctness, zero-distance simulation privacy, split locality `(1, 3)`, `NC⁰_4`
locality, `𝔽₂`-degree `≤ 3`, `ℤ`-degree `≤ 4`, and uniform PPT efficiency instantiated on
`andCircuit` and `orCircuit`. -/
theorem witness_aikNC1Family_and_or :
    ((aikNC1Family 1).encoding andCircuit).IsCorrect
        (fun x => andCircuit.circuit.eval Boolean.interpretation x 0) ∧
      ((aikNC1Family 1).encoding andCircuit).IsPerfectlyPrivate
        (fun x => andCircuit.circuit.eval Boolean.interpretation x 0) ∧
      ((aikNC1Family 1).encoding andCircuit).HasSplitLocality 1 3 ∧
      ((aikNC1Family 1).encoding andCircuit).HasLocality 4 ∧
      ((aikNC1Family 1).encoding andCircuit).HasF2Degree 3 ∧
      ((aikNC1Family 1).encoding andCircuit).HasZDegree 4 ∧
      ((aikNC1Family 1).encoding orCircuit).IsCorrect
        (fun x => orCircuit.circuit.eval Boolean.interpretation x 0) ∧
      ((aikNC1Family 1).encoding orCircuit).IsPerfectlyPrivate
        (fun x => orCircuit.circuit.eval Boolean.interpretation x 0) ∧
      (aikNC1Family 1).IsUniformPPT (encNC1Circuit 1) :=
  ⟨aikNC1Family_correct 1 andCircuit, aikNC1Family_private 1 andCircuit,
    aikNC1Family_splitLocality 1 andCircuit, aikNC1Family_locality 1 andCircuit,
    aikNC1Family_f2Degree 1 andCircuit, aikNC1Family_zDegree 1 andCircuit,
    aikNC1Family_correct 1 orCircuit, aikNC1Family_private 1 orCircuit,
    aikNC1Family_isUniformPPT 1⟩

/-- Concrete PRG-substitution `ℤ`-degree witness (`≤ 3 * 1 + 1 = 4`) on `andCircuit`. -/
theorem witness_aikNC1Family_prg_zDegree (j : Fin ((aikNC1Family 1).encoding andCircuit).outLen) :
    totalDegree (fun xu : Fin 2 ⊕ Fin ((aikNC1Family 1).encoding andCircuit).randLen → Bool =>
      bitVal ℤ (((aikNC1Family 1).encoding andCircuit).encode
        (xu ∘ Sum.inl) (xu ∘ Sum.inr) j)) ≤ 4 :=
  aikNC1Family_comp_prg_zDegree 1 andCircuit (G := id) (d := 1)
    (fun k => totalDegree_le_iff_mem_lowDegree.2 (bitVal_mem_lowDegree k)) j

/-! ### 4. Concrete Scaling Uniform-PPT Witnesses and `n = 0` Non-Uniform Boundary -/

/-- Scaling `n`-input `NC1Circuit 1` family (`n ≥ 1`) computing the conjunction of the first and
last input wires (`x 0 && x (n - 1)`). -/
@[expose] def endpointsAndCircuit (n : ℕ) (hn : 1 ≤ n) : NC1Circuit 1 where
  numInputs := n
  hpos := hn
  circuit := ⟨.gate .empty ⟨.and, fun a =>
    if a = 0 then .input ⟨0, hn⟩ else .input ⟨n - 1, by omega⟩⟩, fun _ => .gate 0⟩
  hdepth := by
    rw [Circuit.depth_le_iff]
    intro j
    fin_cases j
    change (Program.gate Program.empty _).depths (Fin.last 0) ≤ 1 * (Nat.log 2 n + 1)
    rw [Program.depths_gate_last]
    simp [Line.depth, Fin.foldl_succ, Program.wireDepths]

/-- Scaling `n`-input, `n`-instruction width-5 permutation branching program family (`n ≥ 1`)
whose AIK matrix dimension `bpDim 5 n`, randomness length, and output length grow with `n`. -/
@[expose] def xorChainPerm5 (n : ℕ) (hn : 1 ≤ n) : Perm5Desc :=
  ⟨⟨n, (List.range n).map fun i => ⟨i, 1, Equiv.swap 0 1⟩⟩, hn⟩

/-- Concrete scaling uniform-PPT witness for `BitRandomizedEncodingFamily.IsUniformPPT`,
`IsUniformPPT.comp`, `IsUniformPPT.encode_ppt`, `aikPerm5Family`, and `aikNC1Family 1` across
arbitrary input sizes `n ≥ 1`, exercising `EncodeInput`, `DecodeInput`, `SimInput`, their
`enc*Input` encodings, scaling output/randomness lengths on `xorChainPerm5 n`, and exact
correctness/privacy on `endpointsAndCircuit n`. -/
theorem witness_aikFamily_scaling_ppt :
    aikPerm5Family.IsUniformPPT encPerm5Desc ∧
      IsPPTOn (encProd encPerm5Desc encBits) encBits
        (fun p : Perm5Desc × List Bool =>
          encBitString (aikPerm5Family.encoding p.1).outLen <$>
            (aikPerm5Family.encoding p.1).encComp
              (BitString.ofList (aikPerm5Family.inputLen p.1) p.2)) ∧
      (aikNC1Family 1).IsUniformPPT (encNC1Circuit 1) ∧
      IsPPTOn (encProd (encNC1Circuit 1) encBits) encBits
        (fun p : NC1Circuit 1 × List Bool =>
          encBitString ((aikNC1Family 1).encoding p.1).outLen <$>
            ((aikNC1Family 1).encoding p.1).encComp (BitString.ofList p.1.numInputs p.2)) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        let d := xorChainPerm5 n hn
        let C := endpointsAndCircuit n hn
        let f : BitString n → Bool := fun x => x ⟨0, hn⟩ && x ⟨n - 1, by omega⟩
        aikPerm5Family.inputLen d = n ∧
          (aikPerm5Family.encoding d).outLen = aikOutLen (bpDim 5 n) ∧
          (aikPerm5Family.encoding d).randLen = aikRandLen (bpDim 5 n) ∧
          (encEncodeInput Perm5Desc encPerm5Desc ⟨d, List.replicate n true, []⟩).length ≥ n ∧
          (encDecodeInput Perm5Desc encPerm5Desc ⟨d, []⟩).length ≥ n ∧
          (encSimInput (NC1Circuit 1) (encNC1Circuit 1) ⟨C, true⟩).length ≥ n ∧
          ((aikNC1Family 1).encoding C).IsCorrect f ∧
          ((aikNC1Family 1).encoding C).IsPerfectlyPrivate f) := by
  refine ⟨aikPerm5Family_isUniformPPT, aikPerm5Family_isUniformPPT.encode_ppt,
    aikNC1Family_isUniformPPT 1, aikNC1Family_encode_ppt 1, fun n hn => ?_⟩
  have heval : (fun x : BitString n =>
      (endpointsAndCircuit n hn).circuit.eval Boolean.interpretation x 0) =
      (fun x : BitString n => x ⟨0, hn⟩ && x ⟨n - 1, by omega⟩) := funext fun x => by
    change (Program.gate Program.empty _).eval Boolean.interpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    simp [Line.eval, Boolean.interpretation]
  have hlenD : n ≤ (encPerm5Desc (xorChainPerm5 n hn)).length := by
    simp only [encPerm5Desc, Function.Embedding.coeFn_mk, encPerm5Program_apply,
      encPerm5ProgramFields, length_encProd, xorChainPerm5, encUnary_apply, List.length_replicate]
    omega
  have hlenC : n ≤ (encNC1Circuit 1 (endpointsAndCircuit n hn)).length :=
    Boolean.le_length_encCircuit ⟨n, (endpointsAndCircuit n hn).circuit⟩
  have hlenP : (xorChainPerm5 n hn).toMonoidProgram.toList.length = n := by
    rw [Perm5Desc.toMonoidProgram_length]
    simp [xorChainPerm5]
  refine ⟨rfl,
    by dsimp only [aikPerm5Family, aikEncodingOfProgram]; rw [hlenP],
    by dsimp only [aikPerm5Family, aikEncodingOfProgram]; rw [hlenP], ?_, ?_, ?_,
    heval ▸ aikNC1Family_correct 1 (endpointsAndCircuit n hn),
    heval ▸ aikNC1Family_private 1 (endpointsAndCircuit n hn)⟩
  · simp only [encEncodeInput_apply, encEncodeInputFields, length_encProd]
    omega
  · simp only [encDecodeInput_apply, encDecodeInputFields, length_encProd]
    omega
  · simp only [encSimInput_apply, encSimInputFields, length_encProd]
    omega

/-- Non-vacuity and `n = 0` boundary witness for `aik_nc1_to_nc0` instantiated on the empty language
`(0 : Language Bool) ∈ Boolean.NC 1` (covering all `n : ℕ`, including `n = 0`). -/
theorem witness_aik_nc1_to_nc0_empty :
    ∃ (pOut pRand : ℕ → ℕ), PolynomiallyBounded pOut ∧ PolynomiallyBounded pRand ∧
      ∀ n : ℕ, ∃ E : BitRandomizedEncoding n,
        E.outLen ≤ pOut n ∧ E.randLen ≤ pRand n ∧
        E.IsCorrect ((0 : Language Bool).slice n) ∧
        E.IsPerfectlyPrivate ((0 : Language Bool).slice n) ∧
        E.HasSplitLocality 1 3 ∧ E.HasLocality 4 ∧ E.HasF2Degree 3 ∧ E.HasZDegree 4 := by
  refine aik_nc1_to_nc0 ?_
  rw [Boolean.NC, Boolean.PolylogDepth.mem_iff]
  refine ⟨1, fun _ => 1, PolynomiallyBounded.const 1, fun n => ?_⟩
  let C : Circuit Boolean.signature n 1 :=
    ⟨.gate .empty ⟨.const false, fun a => a.elim0⟩, fun _ => .gate 0⟩
  refine ⟨C, ?_, ?_, by simp [C]⟩
  · intro x
    funext j
    fin_cases j
    change C.program.eval Boolean.interpretation x (Fin.last 0) = (0 : Language Bool).slice n x
    rw [Program.eval_gate_last]
    simp [Language.slice, Line.eval, Boolean.interpretation]
  · rw [Circuit.depth_le_iff]
    intro j
    fin_cases j
    change C.program.depths (Fin.last 0) ≤ 1 * (Nat.log 2 n + 1) ^ 1
    rw [Program.depths_gate_last]
    simp [Line.depth]

/-- Direct `n = 0` boundary instantiation of `aik_nc1_to_nc0` on the empty language. -/
theorem witness_aik_nc1_to_nc0_zero :
    ∃ E : BitRandomizedEncoding 0,
      E.IsCorrect ((0 : Language Bool).slice 0) ∧
      E.IsPerfectlyPrivate ((0 : Language Bool).slice 0) ∧
      E.HasLocality 4 := by
  obtain ⟨_, _, _, _, h⟩ := witness_aik_nc1_to_nc0_empty
  obtain ⟨E, _, _, hc, hp, _, hl, _, _⟩ := h 0
  exact ⟨E, hc, hp, hl⟩

end CslibFrontierTests.Crypto.AIKRandomizedEncoding
