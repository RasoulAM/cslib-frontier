/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Basic
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Hessenberg
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Program

/-!
# Concrete Non-Vacuity and Execution Witnesses for Core AIK Randomized Encodings

External execution, correctness, privacy, locality, degree, and negative boundary witnesses for
`Cslib.Crypto.RandomizedEncoding.AIK`:

* Exact `hessenbergDet` agreement with `Matrix.det` over `ZMod 2` on concrete `1×1`, `2×2`, and
  `3×3` subdiagonal-1 Hessenberg matrices;
* Concrete `xorSplitDecode (xorSplitEncode T w z) = parity 4 T` execution witness;
* Concrete negative witnesses showing `0 : Matrix (Fin 2) (Fin 2) (ZMod 2)` fails `IsHessenberg`
  and a non-constant encoding fails `HasLocality 0`;
* Non-trivial `m = 3 > 1` width-2, length-2 permutation branching-program round-trip and full
  correctness, zero-distance simulation privacy, split locality `(1, 3)`, `NC⁰_4` locality,
  `𝔽₂`-degree `≤ 3`, and `ℤ`-degree `≤ 4` witnesses.
-/

public section

namespace CslibFrontierTests.Crypto.AIKRandomizedEncoding

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Probability
open Cslib.Crypto.RandomizedEncoding.AIK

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
    ¬ IsHessenberg (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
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

end CslibFrontierTests.Crypto.AIKRandomizedEncoding
