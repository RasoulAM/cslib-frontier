/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Computational.FuzzyExtractor.Concrete
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.InvertCert
import CslibFrontier.Crypto.Computational.Lattice.GIVP.Concrete
import CslibFrontier.Crypto.Computational.Lattice.RegevStepParams
import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
import CslibFrontier.Crypto.Computational.MLDSA.Concrete
import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
import CslibFrontier.Crypto.Computational.SIS.Ell2.Concrete
import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# LWE trapdoor, GIVP, SIS, `SampleD`, and fuzzy extractor concrete tests

Consolidated LWE trapdoor axiom-dependency guards and concrete boundary/non-vacuity checks
for lattice GIVP, SIS, `sampleDComp`, and fuzzy extractors.
-/

set_option linter.privateModule false

/-! ## Computational/LWE/Trapdoor -/

section Computational_LWE_TrapdoorSection

namespace CslibFrontierTests.Crypto.Computational.LWE.Trapdoor

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.LWE.Trapdoor
open scoped BigOperators _root_.Matrix

/-! ### 1. Primitive Gadget Matrix, Short Kernel Basis `S_w`, and `g_G`-Inversion -/

private def toySyndrome2 : Fin 2 → ZMod (2 ^ 4) := ![11, 6]
private def toyScalarError : Fin 4 → ℤ := ![1, -2, 3, -1]

-- Concrete checks for `gadgetDecomp`, `scalarBasis`, and `invertScalar` at width `w = 4`:
-- (1) `gadgetDecomp` reconstructs `![11, 6]` under `gadgetMatrix 4`;
-- (2) `scalarBasis 4` has determinant `16 = 2 ^ 4` and annihilates `gadgetVector 4`;
-- (3) `invertScalar 4` recovers `s = 13` from `s • g + e` with signed error `![1, -2, 3, -1]`
--     (`4 * 3 = 12 < 16`).
example :
    gadgetMatrix 4 *ᵥ (Int.cast ∘ gadgetDecomp 4 toySyndrome2) = toySyndrome2 ∧
      (scalarBasis 4).det = 16 ∧
      gadgetVector 4 ᵥ* (scalarBasis 4).map (Int.cast : ℤ → ZMod (2 ^ 4)) = 0 ∧
      invertScalar 4 ((13 : ZMod (2 ^ 4)) • gadgetVector 4 + (Int.cast ∘ toyScalarError)) =
        (13 : ZMod (2 ^ 4)) := by
  decide +kernel

-- Without the quarter-modulus margin `4 * |e_j| < 2 ^ w`, `invertScalar` can fail:
-- an error of `+4` in the `j = 0` coordinate crosses the quarter-modulus boundary and flips the
-- recovered MSB (`2 ^ 3 = 8`).
example :
    invertScalar 4
        ((0 : ZMod (2 ^ 4)) • gadgetVector 4 + (Int.cast ∘ (![4, 0, 0, 0] : Fin 4 → ℤ))) =
      (8 : ZMod (2 ^ 4)) := by
  decide +kernel

-- Every column of `gadgetBasis w` lies in `Λ^⊥(G)` and has squared Euclidean norm at most `5`.
example (w : ℕ) (q : Fin 2 × Fin w) :
    InKernelLattice (gadgetMatrix (ι := Fin 2) w) (fun p => gadgetBasis w p q) ∧
      ∑ p : Fin 2 × Fin w, (gadgetBasis w p q) ^ 2 ≤ 5 :=
  ⟨gadgetBasis_col_inKernelLattice w q, sum_sq_gadgetBasis_col_le_five w q⟩

/-! ### 2. Tagged Parity-Check Matrices, Syndrome Lifting (`f_A⁻¹`), and Kernel Basis `[R; I] S` -/

private def toyAbar : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)) := !![3, 9; 12, 5]

private def toyR : _root_.Matrix (Fin 2) (Fin 2 × Fin 4) ℤ := fun j p =>
  if j.val = p.1.val ∧ p.2.val < 2 then 1
  else if p.2.val = 3 then -1
  else 0

private def toyH : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)) := !![1, 2; 0, 1]
private def toyHinv : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)) := !![1, 14; 0, 1]

private theorem toyH_mul_toyHinv : toyH * toyHinv = 1 := by
  decide +kernel

-- Concrete check of `taggedMatrix_mulVec_invertSyndrome` and `extendedGadgetBasis` with the
-- non-identity upper-triangular invertible tag `toyH`.
example (u : Fin 2 → ZMod (2 ^ 4)) :
    taggedMatrix 4 toyAbar toyR toyH *ᵥ (Int.cast ∘ invertSyndrome 4 toyHinv toyR u) = u ∧
      taggedMatrix 4 toyAbar toyR toyH *
        (extendedGadgetBasis 4 toyR).map (Int.cast : ℤ → ZMod (2 ^ 4)) = 0 ∧
      (∀ j : Fin 2, (invertSyndrome 4 toyHinv toyR u (Sum.inl j)).natAbs ≤ 8) ∧
      (∀ p : Fin 2 × Fin 4, (invertSyndrome 4 toyHinv toyR u (Sum.inr p)).natAbs ≤ 1) :=
  ⟨taggedMatrix_mulVec_invertSyndrome 4 toyAbar toyR toyH_mul_toyHinv u,
    taggedMatrix_mul_extendedGadgetBasis 4 toyAbar toyR toyH,
    fun j => by
      simpa using natAbs_invertSyndrome_inl_le 4 toyHinv toyR u j 1
        (fun p => by revert j p; decide +kernel),
    fun p => natAbs_invertSyndrome_inr_le 4 toyHinv toyR u p⟩

/-! ### 3. Trapdoor LWE Inversion (`Algorithm 2`, `Theorem 5.4`) and `GenTrap` Support -/

private def toySecret : Fin 2 → ZMod (2 ^ 4) := ![7, 13]

private def toyLWEError : Fin 2 ⊕ (Fin 2 × Fin 4) → ℤ
  | Sum.inl 0 => 1
  | Sum.inl 1 => -1
  | Sum.inr (_, 0) => 1
  | Sum.inr (_, _) => 0

-- Concrete end-to-end execution of Algorithm 2 (`invertLWE`): recovers both `toySecret = ![7, 13]`
-- and the signed error vector `toyLWEError` in the presence of a non-identity tag `toyH`.
example :
    invertLWE 4 toyAbar toyR toyH toyHinv
        (trapdoorLWE 4 (taggedMatrix 4 toyAbar toyR toyH) toySecret toyLWEError) =
      (toySecret, toyLWEError) := by
  refine invertLWE_trapdoorLWE_of_norm_bound 4 toyAbar toyR toyH_mul_toyHinv toySecret toyLWEError
    (B_R := 1) (B_e := 1)
    (fun j p => by revert j p; decide +kernel)
    (fun k => by revert k; decide +kernel)
    (by decide)

-- End-to-end correctness of `genTrap` followed by `invertLWE` for any key pair `(A, R)` in the
-- support of `genTrap n mbar w η H` whenever `4 * (1 + mbar * η) * B_e < 2 ^ w`.
example {n mbar w η B_e : ℕ}
    {H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (hHinv : Hinv * H = 1)
    {out : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hout : out ∈ (ProbComp.eval (genTrap n mbar w η H)).support)
    (s : Fin n → ZMod (2 ^ w))
    (e : Fin mbar ⊕ (Fin n × Fin w) → ℤ)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hbound : 4 * (1 + mbar * η) * B_e < 2 ^ w) :
    IsHTagTrapdoor w out.1 out.2 H ∧
      Function.Surjective
        (fun x : Fin mbar ⊕ (Fin n × Fin w) → ℤ => out.1 *ᵥ (Int.cast ∘ x)) ∧
      ∃ Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)),
        out.1 = taggedMatrix w Abar out.2 H ∧
          invertLWE w Abar out.2 H Hinv (trapdoorLWE w out.1 s e) = (s, e) := by
  have hHunit : IsUnit H := ⟨⟨H, Hinv, hH, hHinv⟩, rfl⟩
  rcases mem_support_genTrap n mbar w η hHunit hout with ⟨htrap, hR, Abar, hA⟩
  refine ⟨htrap, htrap.surjective, Abar, hA, ?_⟩
  rw [hA]
  exact invertLWE_trapdoorLWE_of_norm_bound w Abar out.2 hH s e hR he
    (by simpa [Fintype.card_fin] using hbound)

-- Tag-independence of the idealized hybrid `genTrapIdeal`: the public matrix distribution under
-- `toyH` is identical to the one under the zero tag `H = 0` and equals
-- the uniform distribution.
example :
    ProbComp.eval (genTrapIdeal 2 2 4 toyH) = ProbComp.eval (genTrapIdeal 2 2 4 0) ∧
      ProbComp.eval (genTrapIdeal 2 2 4 toyH) =
        PMF.uniformOfFintype
          (_root_.Matrix (Fin 2) (Fin 2 ⊕ (Fin 2 × Fin 4)) (ZMod (2 ^ 4))) :=
  ⟨eval_genTrapIdeal_eq_of_tags 2 2 4 toyH 0, eval_genTrapIdeal_eq_uniform 2 2 4 toyH⟩

/-! ### 4. Axiom Hygiene Guards for Choice-Free Results -/

/--
info: 'Cslib.Crypto.LWE.Trapdoor.natAbs_scalarBasis_le_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms Cslib.Crypto.LWE.Trapdoor.natAbs_scalarBasis_le_two

/--
info: 'Cslib.Crypto.LWE.Trapdoor.natAbs_gadgetBasis_le_two' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cslib.Crypto.LWE.Trapdoor.natAbs_gadgetBasis_le_two

/--
info: 'Cslib.Crypto.LWE.Trapdoor.natAbs_gadgetDecomp_le_one' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.LWE.Trapdoor.natAbs_gadgetDecomp_le_one

private example :
    let aBarWord : List Bool := [true, false, false, false, true, false]
    let rMat : List (List ℤ) := [[1, 0, -1], [0, 1, 0]]
    let hWord : List Bool := [true, false, false]
    let uWord : List Bool := [true, true, false]
    Cslib.Crypto.LWE.Trapdoor.taggedMatrixWord 1 2 3 aBarWord rMat hWord =
        [true, false, false, false, true, false,
         false, false, false, false, false, false, true, false, true] ∧
      Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord 1 2 3 hWord rMat uWord =
        some [1, 1, 1, 1, 0] := by
  intro aBarWord rMat hWord uWord
  have htag : isValidTagMatrixWord 1 3 hWord = true := by
    rw [isValidTagMatrixWord_eq_true_iff]
    refine ⟨by omega, by omega, rfl, ?_⟩
    have h1 : Cslib.Matrix.ofBinary 1 1 3 hWord = 1 := by decide
    rw [h1]
    exact isUnit_one
  have htrap : isValidTrapdoorMatrixWord 2 1 3 rMat = true := by
    rw [isValidTrapdoorMatrixWord_eq_true_iff]
    refine ⟨⟨rfl, by decide⟩,
      fun h0 => by have := congrFun (congrFun h0 0) (0, 0); revert this; decide⟩
  refine ⟨by decide, ?_⟩
  rw [invertSyndromeWord_eq, htag, htrap]
  have hu : uWord.length = 1 * 3 := rfl
  simp only [hu, decide_true, Bool.and_self, ↓reduceIte]
  congr 1
  decide

private example :
    let aBarWord : List Bool := [true, false, false, false, true, false]
    let rMat : List (List ℤ) := [[1, 0, -1], [0, 1, 0]]
    let hWord : List Bool := [true, false, false]
    let bWord : List Bool :=
      [false, true, true, false, true, false, false, false, false, false, false, false,
       true, false, false]
    Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord 1 2 3 hWord rMat bWord =
        some [true, false, true] ∧
      Cslib.Crypto.LWE.Trapdoor.invertLWEWord 1 2 3 aBarWord rMat hWord hWord bWord =
        some ⟨[true, false, true], [1, 0, 0, 0, 0]⟩ := by
  intro aBarWord rMat hWord bWord
  have htag : isValidTagMatrixWord 1 3 hWord = true := by
    rw [isValidTagMatrixWord_eq_true_iff]
    refine ⟨by omega, by omega, rfl, ?_⟩
    have h1 : Cslib.Matrix.ofBinary 1 1 3 hWord = 1 := by decide
    rw [h1]
    exact isUnit_one
  have hpair : isValidTagMatrixPairWord 1 3 hWord hWord = true := by
    rw [isValidTagMatrixPairWord_eq_true_iff]
    exact ⟨by omega, by omega, rfl, rfl, by decide⟩
  have htrap : isValidTrapdoorMatrixWord 2 1 3 rMat = true := by
    rw [isValidTrapdoorMatrixWord_eq_true_iff]
    refine ⟨⟨rfl, by decide⟩,
      fun h0 => by have := congrFun (congrFun h0 0) (0, 0); revert this; decide⟩
  have ha : aBarWord.length = 1 * 2 * 3 := rfl
  have hb : bWord.length = (2 + 1 * 3) * 3 := rfl
  refine ⟨?_, ?_⟩
  · rw [invertLWESecretWord_eq, htag, htrap]
    simp only [hb, decide_true, Bool.and_self, ↓reduceIte]
    exact congrArg Option.some (by decide)
  · rw [invertLWEWord_eq, hpair, htrap]
    simp only [ha, hb, decide_true, Bool.and_self, ↓reduceIte]
    exact congrArg Option.some (congrArg₂ InvertLWEWord.mk (by decide) (by decide))

private example :
    let Abar : _root_.Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 3)) := fun _ j => if j = 0 then 1 else 2
    let R : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ := fun j p =>
      if j = 0 then (if p.2 = 0 then 1 else if p.2 = 2 then -1 else 0)
      else (if p.2 = 1 then 1 else 0)
    let u : Fin 1 → ZMod (2 ^ 3) := fun _ => 3
    ∃ zWord,
      Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord 1 2 3
          (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 3))))
          (Cslib.Crypto.LWE.Trapdoor.serializeTrapdoorIntMatrix R)
          (Cslib.Crypto.LWE.serializeSecret u) = some zWord ∧
        Cslib.Crypto.LWE.Trapdoor.taggedMatrix 3 Abar R 1 *ᵥ
          (Int.cast ∘ Cslib.Crypto.LWE.Trapdoor.decodePartitionedIntVec 2 1 3 zWord) = u := by
  intro Abar R u
  have hR : R ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 0) (0, 0)
    simp [R] at this
  refine ⟨_, Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord_canonical isUnit_one hR u, ?_⟩
  rw [Cslib.Crypto.LWE.Trapdoor.decode_serializePartitionedIntVec]
  exact Cslib.Crypto.LWE.Trapdoor.taggedMatrix_mulVec_invertSyndrome 3 Abar R (by simp) u

private example :
    let Abar : _root_.Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 3)) := fun _ j => if j = 0 then 1 else 2
    let R : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ := fun j p =>
      if j = 0 then (if p.2 = 0 then 1 else if p.2 = 2 then -1 else 0)
      else (if p.2 = 1 then 1 else 0)
    let s : Fin 1 → ZMod (2 ^ 3) := fun _ => 5
    let e : Fin 2 ⊕ (Fin 1 × Fin 3) → ℤ := Sum.elim (fun j => if j = 0 then 1 else 0) (fun _ => 0)
    let b := Cslib.Crypto.LWE.Trapdoor.trapdoorLWE 3
      (Cslib.Crypto.LWE.Trapdoor.taggedMatrix 3 Abar R 1) s e
    (∃ sWord,
        Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord 1 2 3
            (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 3))))
            (Cslib.Crypto.LWE.Trapdoor.serializeTrapdoorIntMatrix R)
            (Cslib.Crypto.LWE.Trapdoor.serializePartitionedZModVec b) = some sWord ∧
          Cslib.Crypto.LWE.decodeSecret 1 3 sWord = s) ∧
      ∃ out,
        Cslib.Crypto.LWE.Trapdoor.invertLWEWord 1 2 3 (Cslib.Matrix.toBinary Abar)
            (Cslib.Crypto.LWE.Trapdoor.serializeTrapdoorIntMatrix R)
            (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 3))))
            (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 3))))
            (Cslib.Crypto.LWE.Trapdoor.serializePartitionedZModVec b) = some out ∧
          Cslib.Crypto.LWE.Trapdoor.decodeInvertLWEOut 2 1 3 out = (s, e) := by
  intro Abar R s e b
  have hR : R ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 0) (0, 0)
    simp [R] at this
  have hproj : ∀ p : Fin 1 × Fin 3,
      4 * (Cslib.Crypto.LWE.Trapdoor.projectedError R e p).natAbs < 2 ^ 3 := fun p => by
    fin_cases p <;> simp [e, Cslib.Crypto.LWE.Trapdoor.projectedError,
      _root_.Matrix.vecMul, dotProduct, R]
  refine ⟨⟨_, Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord_canonical isUnit_one hR b, ?_⟩,
    ⟨_, Cslib.Crypto.LWE.Trapdoor.invertLWEWord_canonical Abar hR (by simp) b, ?_⟩⟩
  · rw [Cslib.Crypto.LWE.decode_serializeSecret]
    exact Cslib.Crypto.LWE.Trapdoor.invertLWESecret_trapdoorLWE 3 Abar R
      (H := 1) (Hinv := 1) (by simp) s e hproj
  · rw [Cslib.Crypto.LWE.Trapdoor.decode_serializeInvertLWEOut]
    refine Cslib.Crypto.LWE.Trapdoor.invertLWE_trapdoorLWE 3 Abar R
      (H := 1) (Hinv := 1) (by simp) s e hproj ?_
    intro k
    rcases k with j | p
    · fin_cases j <;> simp [e]
    · fin_cases p <;> simp [e]

-- Degenerate zero-dimension boundary: total `taggedMatrixWord` emits `[]`, validated
-- `invertSyndromeWord`, `invertLWESecretWord`, and `invertLWEWord` fail closed with `none`, and
-- `eval_genTrapWord` / `closeTo_genTrapWord_publicMatrix` hold at `n = mbar = w = 0`.
private example :
    Cslib.Crypto.LWE.Trapdoor.taggedMatrixWord 0 2 3 [] [[1], [0]] [] = [] ∧
      Cslib.Crypto.LWE.Trapdoor.taggedMatrixWord 1 2 0 [] [[1]] [] = [] ∧
      Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord 0 0 3 [] [] [] = none ∧
      Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord 0 0 3 [] [] [] = none ∧
      Cslib.Crypto.LWE.Trapdoor.invertLWEWord 0 0 0 [] [] [] [] [] = none ∧
      ProbComp.eval (genTrapWord 0 0 0 0 []) =
        (ProbComp.eval (genTrap 0 0 0 0 (Cslib.Matrix.ofBinary 0 0 0 []))).map
          (fun out => if out.2 = 0 then none else some (serializeGenTrapOut out)) ∧
      Cslib.Probability.CloseTo
        ((ProbComp.eval (genTrapWord 0 0 0 1
          (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 0) (Fin 0) (ZMod (2 ^ 0)))))).map
          (Option.map GenTrapWord.publicMatrix))
        ((genTrapPublicWordLaw 0 0 0 1 (1 : _root_.Matrix (Fin 0) (Fin 0) (ZMod (2 ^ 0)))).map some)
        1 := by
  have h0unit : IsUnit (Cslib.Matrix.ofBinary 0 0 0 []) :=
    Subsingleton.elim (Cslib.Matrix.ofBinary 0 0 0 []) 1 ▸ isUnit_one
  refine ⟨by decide, by decide, ?_, ?_, ?_, eval_genTrapWord rfl h0unit,
    closeTo_genTrapWord_publicMatrix (by omega) isUnit_one⟩
  · simp [invertSyndromeWord_eq]
  · simp [invertLWESecretWord_eq]
  · simp [invertLWEWord_eq]

-- Strict-PPT certificate for `genTrapWord` on a live invertible identity tag family.
private example :
    Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.LWE.Trapdoor.encGenTrapWord)
      (fun κ => Cslib.Crypto.LWE.Trapdoor.genTrapWord (κ + 1) (2 * κ + 2) (κ + 3) 1
        (Cslib.Matrix.buildBinary (κ + 1) (κ + 1) (κ + 3)
          fun i j => if decide (i = j) then 1 else 0)) := by
  refine Cslib.Crypto.LWE.Trapdoor.isPPTOn_genTrapWord
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  exact Turing.MultiTapeTM.ComputableInPolyTime.matrixBuildBinary
    (by fun_prop) (by fun_prop) (by fun_prop) (by polytime)

-- Positive non-vacuous honest `genTrapWord` support and `< 1` closeness witness on non-identity
-- invertible `toyH = !![1, 2; 0, 1]` modulo `2 ^ 4`.
private example :
    let out : GenTrapWord :=
      ⟨taggedMatrixWord 2 2 4 (Cslib.Matrix.toBinary toyAbar)
          (serializeTrapdoorIntMatrix toyR) (Cslib.Matrix.toBinary toyH),
        serializeTrapdoorIntMatrix toyR⟩
    some out ∈ (ProbComp.eval (genTrapWord 2 2 4 1 (Cslib.Matrix.toBinary toyH))).support ∧
      isValidTagMatrixWord 2 4 (Cslib.Matrix.toBinary toyH) = true ∧
      isValidTagMatrixPairWord 2 4 (Cslib.Matrix.toBinary toyH)
        (Cslib.Matrix.toBinary toyHinv) = true ∧
      Cslib.Probability.CloseTo
        (ProbComp.eval (genTrapWord 2 2 4 1 (Cslib.Matrix.toBinary toyH)))
        ((ProbComp.eval (genTrap 2 2 4 1 toyH)).map fun pair => some (serializeGenTrapOut pair))
        ((1 / 2 : NNReal) ^ (2 * 2 * 4)) ∧
      Cslib.Probability.CloseTo
        ((ProbComp.eval (genTrapWord 2 2 4 1 (Cslib.Matrix.toBinary toyH))).map
          (Option.map GenTrapWord.publicMatrix))
        ((genTrapPublicWordLaw 2 2 4 1 toyH).map some)
        ((1 / 2 : NNReal) ^ (2 * 2 * 4)) := by
  intro out
  have hHinv_mul : toyHinv * toyH = 1 := by decide +kernel
  have hHunit : IsUnit toyH := ⟨⟨toyH, toyHinv, toyH_mul_toyHinv, hHinv_mul⟩, rfl⟩
  have hR0 : toyR ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 0) (0, 0)
    revert this
    decide
  have hRbd : ∀ j p, (toyR j p).natAbs ≤ 1 := by intro j p; revert j p; decide +kernel
  have hmem : (taggedMatrix 4 toyAbar toyR toyH, toyR) ∈
      (ProbComp.eval (genTrap 2 2 4 1 toyH)).support := by
    have hAbar : toyAbar ∈
        (PMF.uniformOfFintype (_root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)))).support := by
      rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    simp only [genTrap, ProbComp.eval_bind, ProbComp.eval_pure, LWE.eval_sampleMatrix,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨toyAbar, hAbar, toyR, (mem_support_sampleTrapdoorMatrix_iff 2 2 4 1 toyR).mpr hRbd, rfl⟩
  have hHunit' : IsUnit (Cslib.Matrix.ofBinary 2 2 4 (Cslib.Matrix.toBinary toyH)) := by
    simpa only [Cslib.Matrix.ofBinary_toBinary] using hHunit
  refine ⟨?_, isValidTagMatrixWord_toBinary (by omega) (by omega) hHunit,
    isValidTagMatrixPairWord_toBinary (by omega) (by omega) toyH_mul_toyHinv,
    by simpa only [Cslib.Matrix.ofBinary_toBinary] using
      closeTo_genTrapWord (by omega) (Cslib.Matrix.length_toBinary toyH) hHunit',
    closeTo_genTrapWord_publicMatrix (by omega) hHunit⟩
  rw [eval_genTrapWord (Cslib.Matrix.length_toBinary toyH) hHunit', Cslib.Matrix.ofBinary_toBinary,
    PMF.mem_support_map_iff]
  refine ⟨(taggedMatrix 4 toyAbar toyR toyH, toyR), hmem, ?_⟩
  simp [hR0, out, serializeGenTrapOut, taggedMatrixWord_canonical]

-- Negative witness 1 (universal): no all-zero trapdoor (including
-- `List.replicate mbar (List.replicate (n * w) 0)`) ever appears as `some out` in honest
-- `genTrapWord` support for any parameters or tag word.
private example (n mbar w η : ℕ) (hWord : List Bool) (out : GenTrapWord)
    (h0 : decodeTrapdoorIntMatrix mbar n w out.trapdoor = 0) :
    some out ∉ (ProbComp.eval (genTrapWord n mbar w η hWord)).support := fun hmem =>
  (mem_support_genTrapWord hmem).2.2.2.2.2.2.1 h0

-- Negative witness 2 (universal): `genTrapWord` rejects empty `hWord = []`, canonical-length
-- all-zero `H = 0`, and zero noise `η = 0` with `pure none`.
private example (n mbar w η : ℕ) (hWord : List Bool) :
    genTrapWord n mbar w η [] = pure none ∧
      genTrapWord n mbar w η (List.replicate (n * n * w) false) = pure none ∧
      genTrapWord n mbar w 0 hWord = pure none := by
  refine ⟨genTrapWord_of_invalid ?_, genTrapWord_of_invalid ?_,
    genTrapWord_of_invalid (by omega)⟩
  · rintro ⟨hn, _, hw, _, hlen, _⟩
    have : 0 < n * n * w := Nat.mul_pos (Nat.mul_pos hn hn) hw
    simp only [List.length_nil] at hlen
    omega
  · rintro ⟨hn, _, hw, _, _, hu⟩
    have h0 : Cslib.Matrix.ofBinary n n w (List.replicate (n * n * w) false) = 0 := by
      have h0bin : Cslib.Matrix.toBinary (0 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) =
          List.replicate (n * n * w) false := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp [Cslib.Matrix.toBinary]
      rw [← h0bin, Cslib.Matrix.ofBinary_toBinary]
    rw [h0] at hu
    rcases hu with ⟨U, hU⟩
    have h01 := congrArg (fun M : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) =>
      M ⟨0, hn⟩ ⟨0, hn⟩) (by simpa [hU] using U.mul_inv)
    have h2w : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have : NeZero (2 ^ w) := ⟨by omega⟩
    have hval := congrArg ZMod.val h01
    simp only [_root_.Matrix.zero_apply, _root_.Matrix.one_apply_eq, ZMod.val_zero,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h2w] at hval
    omega

-- Negative witness 3 (concrete singular tag): nonzero singular `!![2, 0; 0, 1]` modulo `2 ^ 4`
-- fails `isValidTagMatrixWord` and is rejected by `genTrapWord` with `pure none`.
private example :
    isValidTagMatrixWord 2 4
        (Cslib.Matrix.toBinary (!![2, 0; 0, 1] : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)))) =
        false ∧
      genTrapWord 2 2 4 1
        (Cslib.Matrix.toBinary (!![2, 0; 0, 1] : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)))) =
        pure none := by
  have hsing : ¬ IsUnit (!![2, 0; 0, 1] : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4))) := by
    rintro ⟨U, hU⟩
    have hmul : ((!![2, 0; 0, 1] : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4))) * U.inv) 0 0 =
        1 := by
      rw [← hU, U.val_inv]; rfl
    have h2 : (2 : ZMod (2 ^ 4)) * (U.inv 0 0) = 1 := by
      simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using hmul
    have h8 := congrArg (8 * ·) h2
    have h16 : (8 : ZMod (2 ^ 4)) * 2 = 0 := by decide
    rw [← mul_assoc, h16, zero_mul, mul_one] at h8
    exact absurd h8 (by decide)
  refine ⟨?_, genTrapWord_of_invalid ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [isValidTagMatrixWord_eq_true_iff] at h
    exact hsing (by simpa only [Cslib.Matrix.ofBinary_toBinary] using h.2.2.2)
  · rintro ⟨_, _, _, _, _, hu⟩
    rw [Cslib.Matrix.ofBinary_toBinary] at hu
    exact hsing hu

-- Negative witness 4 (universal): empty `rMat = []`, all-zero `rMat`, and mismatched tag pairs
-- are rejected with `none` by all three word inverters across all parameters and inputs.
private example (n mbar w : ℕ) (aBarWord hWord hInvWord uWord bWord : List Bool) :
    let zeroR : List (List ℤ) := List.replicate mbar (List.replicate (n * w) 0)
    invertSyndromeWord n mbar w hInvWord [] uWord = none ∧
      invertLWESecretWord n mbar w hInvWord [] bWord = none ∧
      invertLWEWord n mbar w aBarWord [] hWord hInvWord bWord = none ∧
      invertSyndromeWord n mbar w hInvWord zeroR uWord = none ∧
      invertLWESecretWord n mbar w hInvWord zeroR bWord = none ∧
      invertLWEWord n mbar w aBarWord zeroR hWord hInvWord bWord = none ∧
      invertLWEWord 2 2 4 (Cslib.Matrix.toBinary toyAbar) (serializeTrapdoorIntMatrix toyR)
        (Cslib.Matrix.toBinary toyH)
        (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4))))
        (List.replicate ((2 + 2 * 4) * 4) false) = none := by
  intro zeroR
  have hzero : isValidTrapdoorMatrixWord mbar n w zeroR = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [isValidTrapdoorMatrixWord_eq_true_iff] at h
    apply h.2
    ext i p
    simp only [zeroR, decodeTrapdoorIntMatrix, Cslib.rowEntry, _root_.Matrix.of_apply,
      _root_.Matrix.zero_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.isLt,
      (finProdFinEquiv p).isLt, ↓reduceIte, Option.getD_some]
  have hmismatch : isValidTagMatrixPairWord 2 4 (Cslib.Matrix.toBinary toyH)
      (Cslib.Matrix.toBinary (1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 4)))) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [isValidTagMatrixPairWord_eq_true_iff] at h
    have hmul := h.2.2.2.2
    rw [Cslib.Matrix.ofBinary_toBinary, Cslib.Matrix.ofBinary_toBinary,
      _root_.Matrix.mul_one] at hmul
    exact absurd hmul (by decide)
  refine ⟨by simp [invertSyndromeWord_eq], by simp [invertLWESecretWord_eq],
    by simp [invertLWEWord_eq], by simp [invertSyndromeWord_eq, hzero],
    by simp [invertLWESecretWord_eq, hzero], by simp [invertLWEWord_eq, hzero],
    by simp [invertLWEWord_eq, hmismatch]⟩

-- Negative witness 5 (universal): trailing-bit suffixes and extra `rMat` rows are rejected with
-- `none` across `invertSyndromeWord`, `invertLWESecretWord`, and `invertLWEWord`.
private example {n mbar w : ℕ} {aBarWord hWord hInvWord uWord bWord : List Bool}
    (haBar : aBarWord.length = n * mbar * w) (hh : hWord.length = n * n * w)
    (hhInv : hInvWord.length = n * n * w) (hu : uWord.length = n * w)
    (hb : bWord.length = (mbar + n * w) * w) {rMat : List (List ℤ)} (hrMat : rMat.length = mbar)
    {extra : List Bool} (he : extra ≠ []) {extraRows : List (List ℤ)} (her : extraRows ≠ []) :
    invertSyndromeWord n mbar w (hInvWord ++ extra) rMat uWord = none ∧
      invertSyndromeWord n mbar w hInvWord (rMat ++ extraRows) uWord = none ∧
      invertSyndromeWord n mbar w hInvWord rMat (uWord ++ extra) = none ∧
      invertLWESecretWord n mbar w (hInvWord ++ extra) rMat bWord = none ∧
      invertLWESecretWord n mbar w hInvWord (rMat ++ extraRows) bWord = none ∧
      invertLWESecretWord n mbar w hInvWord rMat (bWord ++ extra) = none ∧
      invertLWEWord n mbar w (aBarWord ++ extra) rMat hWord hInvWord bWord = none ∧
      invertLWEWord n mbar w aBarWord (rMat ++ extraRows) hWord hInvWord bWord = none ∧
      invertLWEWord n mbar w aBarWord rMat (hWord ++ extra) hInvWord bWord = none ∧
      invertLWEWord n mbar w aBarWord rMat hWord (hInvWord ++ extra) bWord = none ∧
      invertLWEWord n mbar w aBarWord rMat hWord hInvWord (bWord ++ extra) = none := by
  have hepos : 0 < extra.length := List.length_pos_of_ne_nil he
  have herpos : 0 < extraRows.length := List.length_pos_of_ne_nil her
  have htag_inv : isValidTagMatrixWord n w (hInvWord ++ extra) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hlen := ((isValidTagMatrixWord_eq_true_iff n w _).mp h).2.2.1
    simp only [List.length_append, hhInv] at hlen
    omega
  have htrap_extra : isValidTrapdoorMatrixWord mbar n w (rMat ++ extraRows) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hlen := ((isValidTrapdoorMatrixWord_eq_true_iff mbar n w _).mp h).1.1
    simp only [List.length_append, hrMat] at hlen
    omega
  have hpair_h : isValidTagMatrixPairWord n w (hWord ++ extra) hInvWord = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hlen := ((isValidTagMatrixPairWord_eq_true_iff n w _ _).mp h).2.2.1
    simp only [List.length_append, hh] at hlen
    omega
  have hpair_hinv : isValidTagMatrixPairWord n w hWord (hInvWord ++ extra) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hlen := ((isValidTagMatrixPairWord_eq_true_iff n w _ _).mp h).2.2.2.1
    simp only [List.length_append, hhInv] at hlen
    omega
  refine ⟨by simp [invertSyndromeWord_eq, htag_inv], by simp [invertSyndromeWord_eq, htrap_extra],
    by simp [invertSyndromeWord_eq, hu, Nat.ne_of_gt hepos],
    by simp [invertLWESecretWord_eq, htag_inv], by simp [invertLWESecretWord_eq, htrap_extra],
    by simp [invertLWESecretWord_eq, hb, Nat.ne_of_gt hepos],
    by simp [invertLWEWord_eq, haBar, Nat.ne_of_gt hepos],
    by simp [invertLWEWord_eq, htrap_extra], by simp [invertLWEWord_eq, hpair_h],
    by simp [invertLWEWord_eq, hpair_hinv],
    by simp [invertLWEWord_eq, hb, Nat.ne_of_gt hepos]⟩

end CslibFrontierTests.Crypto.Computational.LWE.Trapdoor

end Computational_LWE_TrapdoorSection

/-! ## ConcreteLatticeGivp -/

section ConcreteLatticeGivpSection

namespace CslibFrontierTests.Crypto.ConcreteLatticeGivp

open Cslib Cslib.Crypto Cslib.Crypto.Game Module
open scoped ENNReal NNReal

/-- Local test record pairing a lattice `L` with a revealed candidate family `S`. -/
private structure RevealedGIVPInstance (E : Type*) [AddCommGroup E] where
  L : Submodule ℤ E
  S : Fin (finrank ℤ L) → E

/-- Local test solver interface consuming `RevealedGIVPInstance E`. -/
private abbrev RevealedGIVPSolver (E : Type*) [AddCommGroup E] : Type _ :=
  ℕ → (inst : RevealedGIVPInstance E) → PMF (Fin (finrank ℤ inst.L) → E)

/-- Local test game revealing `(L, S)` directly to `solver`. -/
private noncomputable def revealedGIVPGame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Submodule ℤ E → ℝ) (γ : ℝ)
    (sampleInst : ℕ → PMF (RevealedGIVPInstance E))
    (solver : RevealedGIVPSolver E) (κ : ℕ) : Game :=
  (sampleInst κ).bind fun inst => (solver κ inst).map fun v =>
    @decide (IsValidLattice inst.L ∧ GIVP.IsSolution φ γ inst.L v) (Classical.propDecidable _)

/-- Local echo solver returning `inst.S` verbatim. -/
private noncomputable def revealCandidateSolver (E : Type*) [AddCommGroup E] :
    RevealedGIVPSolver E :=
  fun _ inst => PMF.pure inst.S

/-- Non-trivial target distribution on `ℤ²` (`![1/2, 1/2]` and `![3/2, -5/2]`). -/
private noncomputable def sampleGDDCornersZ2 : ℕ → PMF (GDDInstance (Fin 2 → ℝ)) :=
  fun _ => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b =>
    ⟨stdSupLattice 1, if b then ![1 / 2, 1 / 2] else ![3 / 2, -5 / 2]⟩

/-- The dense real submodule `⊤ : Submodule ℤ ℝ` is not a discrete lattice. -/
private theorem not_isValidLattice_top_real : ¬ IsValidLattice (⊤ : Submodule ℤ ℝ) := by
  intro h
  have hopen : IsOpen ({(0 : (⊤ : Submodule ℤ ℝ))} : Set (⊤ : Submodule ℤ ℝ)) :=
    @isOpen_discrete _ _ h.discrete _
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton_self 0)
  have hpt : (⟨ε / 2, Submodule.mem_top⟩ : (⊤ : Submodule ℤ ℝ)) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_pos (half_pos hεpos), half_lt_self hεpos]
  have heq : (⟨ε / 2, Submodule.mem_top⟩ : (⊤ : Submodule ℤ ℝ)) = 0 := by
    simpa using hball hpt
  have h0 : ε / 2 = 0 := congrArg Subtype.val heq
  linarith

/-- `stdGDDSolver 1` solves `GDD^1_{1/2}` on `sampleGDDCornersZ2` with probability `1` and refutes
`ε = 3 / 4`. -/
example (κ : ℕ) :
    Game.succProbability (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2
      (stdGDDSolver 1) κ) = 1 ∧
    ¬ Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2)
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 3 / 4) := by
  have hL : ∀ inst ∈ (sampleGDDCornersZ2 κ).support, inst.L = stdSupLattice 1 := by
    intro inst hmem
    rw [sampleGDDCornersZ2, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨b, _, hb⟩
    exact congrArg GDDInstance.L hb.symm
  refine ⟨succProbability_gddGame_stdSupLattice sampleGDDCornersZ2 κ hL (by norm_num), ?_⟩
  exact not_gddGame_succWithin_stdSupLattice (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 3 / 4) hL (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)

/-- Monotonicity (`γ = 1 / 2 ≤ 1`) and parameter-scaling (`φ _ = 1 ≤ 2 * (1 / 2)`) transfers
for `gddGame` on `sampleGDDCornersZ2`. -/
example {Resource : Type}
    (Within : ℕ → Resource → GDDSolver (Fin 2 → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin (gddGame (fun _ => 1 / 2) (1 * 2) sampleGDDCornersZ2) Within ε) :
    Game.SuccWithin (gddGame (fun _ => 1) (1 / 2) sampleGDDCornersZ2) Within ε :=
  gddGame_succWithin_mono (by norm_num) (fun _ _ _ => by norm_num)
    (gddGame_succWithin_of_param_le (c := 2) zero_le_one (fun _ _ _ => by norm_num) h)

/-- `stdGIVPSolver 2` solves `GIVP^1_1` on `ℤ³` (`stdSupLattice 2`) with exact probability `1`,
refuting `ε = 1 / 2`. -/
example (κ : ℕ) :
    Game.succProbability
      (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)) (stdGIVPSolver 2) κ) = 1 ∧
    ¬ Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2)))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
  ⟨succProbability_givpGame_stdSupLattice κ (by norm_num),
    not_givpGame_succWithin_stdSupLattice (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2)
      (by norm_num) (κ := κ) (r := ()) trivial (by norm_num)⟩

/-- Monotonicity (`γ = 1 ≤ 2`) and parameter-scaling (`φ _ = 1 ≤ 2 * (1 / 2)`) transfers for
`givpGame` on `ℤ³`. -/
example {Resource : Type}
    (Within : ℕ → Resource → GIVPSolver (Fin 3 → ℝ) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (h : Game.SuccWithin
      (givpGame (fun _ => 1 / 2) (2 * 2) (fun _ => PMF.pure (stdSupLattice 2))) Within ε) :
    Game.SuccWithin (givpGame (fun _ => 1) 1 (fun _ => PMF.pure (stdSupLattice 2))) Within ε :=
  givpGame_succWithin_mono (by norm_num) (fun _ _ _ => by norm_num)
    (givpGame_succWithin_of_param_le (c := 2) (by norm_num) (fun _ _ _ => by norm_num) h)

/-- Candidate-family-revealing `GIVP` echo fixture on `ℤ³`: a test game whose input already
carries a valid `GIVP` witness `inst.S` lets `revealCandidateSolver` succeed with probability `1`
and conditionally refutes `Game.SuccWithin` below `1`. -/
example (κ : ℕ) :
    let pair : RevealedGIVPInstance (Fin 3 → ℝ) :=
      ⟨stdSupLattice 2, fun i => Pi.basisFun ℝ (Fin 3) (Fin.cast (finrank_stdSupLattice 2) i)⟩
    Game.succProbability (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair)
      (revealCandidateSolver (Fin 3 → ℝ)) κ) = 1 ∧
    ¬ Game.SuccWithin (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) := by
  intro pair
  have h1 : Game.succProbability (revealedGIVPGame (fun _ => 1) 1 (fun _ => PMF.pure pair)
      (revealCandidateSolver (Fin 3 → ℝ)) κ) = 1 := by
    dsimp only [revealedGIVPGame]
    refine succProbability_bind_eq_one_of_forall _ (revealCandidateSolver (Fin 3 → ℝ) κ) _ ?_
    intro p hp v hv
    have hpeq : p = pair := by simpa using hp
    have hveq : v = p.S := by simpa [revealCandidateSolver] using hv
    rw [hveq, hpeq]
    exact ⟨isValidLattice_stdSupLattice 2,
      (Pi.basisFun ℝ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _),
      fun _ => Submodule.subset_span ⟨_, rfl⟩,
      fun i => by simp [pair, Pi.basisFun_apply, Pi.norm_single]⟩
  refine ⟨h1, fun hsec => ?_⟩
  have hle : (1 : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa [h1] using hsec κ () (revealCandidateSolver (Fin 3 → ℝ)) trivial
  exact not_le_of_gt (by norm_num : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1) hle

/-- `IncGDD` monotonicity (`g' = 8 ≤ 16 = g`), `incGDDSolverOfGDD (stdGDDSolver 1)` exact `= 1`
on `ℤ²`, and `zeroIncGDDSolver` exact `= 1` at `t = 0`. -/
example (κ : ℕ) :
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => Pi.basisFun ℝ (Fin 2) (Fin.cast (finrank_stdSupLattice 1) i)
    let inst1 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, ![1 / 2, -1 / 2], 1⟩
    let inst0 : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst1)
      (incGDDSolverOfGDD (stdGDDSolver 1)) κ) = 1 ∧
    ¬ Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) ∧
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure inst0)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 1 := by
  intro S inst1 inst0
  have hS_indep : LinearIndependent ℝ S :=
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _)
  have hS_mem : ∀ i, S i ∈ stdSupLattice 1 := fun _ => Submodule.subset_span ⟨_, rfl⟩
  have hval1 : IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst1.L inst1.S inst1.r :=
    ⟨hS_indep, hS_mem, by norm_num [inst1]⟩
  have hval0 : IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst0.L inst0.S inst0.r :=
    ⟨hS_indep, hS_mem, by norm_num [inst0]⟩
  have hi1 : ∀ inst ∈ (PMF.pure inst1).support,
      inst.L = stdSupLattice 1 ∧ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r ∧
        (1 / 2 : ℝ) ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst1 := by simpa using hinst
    subst heq
    exact ⟨rfl, hval1, by norm_num [inst1]⟩
  have hi0 : ∀ inst ∈ (PMF.pure inst0).support,
      IsValidLattice inst.L ∧ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r ∧
        ‖inst.t‖ ≤ inst.r := by
    intro inst hinst
    have heq : inst = inst0 := by simpa using hinst
    subst heq
    exact ⟨isValidLattice_stdSupLattice 1, hval0, by simp [inst0]⟩
  refine ⟨succProbability_incGDDGame_stdSupLattice (fun _ => PMF.pure inst1) κ (by norm_num) hi1,
    ?_, succProbability_incGDDGame_zero (fun _ => PMF.pure inst0) κ (by norm_num) hi0⟩
  intro h8
  have h16 : Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 16 (fun _ => PMF.pure inst1))
      (fun _ _ _ => True) (fun (_ : ℕ) (_ : Unit) => 1 / 2) :=
    incGDDGame_succWithin_mono_g (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) ≤ 16) h8
  exact not_incGDDGame_succWithin_stdSupLattice (g := 16) (fun _ _ _ => True)
    (fun (_ : ℕ) (_ : Unit) => 1 / 2) (by norm_num) hi1 (κ := κ) (r := ()) trivial (by norm_num)
    h16

/-- Direct `gddGame_succWithin_of_incGDD` instantiation lifts valid-`IncGDD` hardness to the
`(L, t)` marginal `gddGame`. -/
example {SourceResource TargetResource : Type}
    {sampleIncGDD : ℕ → PMF (IncGDDInstance (Fin 2 → ℝ))}
    (hval : ∀ κ inst, inst ∈ (sampleIncGDD κ).support →
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) inst.L inst.S inst.r)
    {WithinInc : ℕ → SourceResource → IncGDDSolver (Fin 2 → ℝ) → Prop}
    {WithinGDD : ℕ → TargetResource → GDDSolver (Fin 2 → ℝ) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hInc : Game.SuccWithin (incGDDGame (fun _ => 1) (1 / 2) 8 sampleIncGDD) WithinInc ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ κ res solver, WithinGDD κ res solver →
      WithinInc κ (mapRes κ res) (incGDDSolverOfGDD solver)) :
    Game.SuccWithin
      (gddGame (fun _ => 1) (1 / 2) (fun κ => (sampleIncGDD κ).map IncGDDInstance.toGDDInstance))
      WithinGDD (fun κ res => ε κ (mapRes κ res)) :=
  gddGame_succWithin_of_incGDD (by norm_num) hval hInc mapRes hwithin

/-- Malformed-input and partial-rank domain boundaries: `S = 0`, non-strict radius `r ≤ γ * φ L`,
`g = 0` on an otherwise valid and solved `IncGDDInstance`, non-discrete
`L = (⊤ : Submodule ℤ ℝ)` at `γ = -1` in `givpGame`, and the partial-rank axis lattice
`ℤ × {0} ⊂ ℝ²` at solved target `t = 0` in `gddGame` all have exact success probability `0`. -/
example (κ : ℕ) (solverG : GIVPSolver ℝ) :
    let S : Fin (finrank ℤ (stdSupLattice 1)) → (Fin 2 → ℝ) :=
      fun i => Pi.basisFun ℝ (Fin 2) (Fin.cast (finrank_stdSupLattice 1) i)
    let badZeroS : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, (fun _ => 0), 0, 1⟩
    let badRadius : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1 / 2⟩
    let validInst : IncGDDInstance (Fin 2 → ℝ) := ⟨stdSupLattice 1, S, 0, 1⟩
    let axisZ1R2 : Submodule ℤ (Fin 2 → ℝ) :=
      Submodule.span ℤ {Pi.single (0 : Fin 2) (1 : ℝ)}
    Game.succProbability (incGDDGame (fun _ => 0) 1 8 (fun _ => PMF.pure badZeroS)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0 ∧
    Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 8 (fun _ => PMF.pure badRadius)
      (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0 ∧
    (IsValidLattice validInst.L ∧
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) validInst.L validInst.S validInst.r ∧
      IncGDD.IsSolution 0 validInst.L validInst.S validInst.t validInst.r 0 ∧
      Game.succProbability (incGDDGame (fun _ => 1) (1 / 2) 0 (fun _ => PMF.pure validInst)
        (zeroIncGDDSolver (Fin 2 → ℝ)) κ) = 0) ∧
    Game.succProbability (givpGame (fun _ => 1) (-1) (fun _ => PMF.pure (⊤ : Submodule ℤ ℝ))
      solverG κ) = 0 ∧
    ¬ IsValidLattice axisZ1R2 ∧
    (GDD.IsSolution (fun _ => 1) (1 / 2) axisZ1R2 0 0 ∧
      Game.succProbability (gddGame (fun _ => 1) (1 / 2)
        (fun _ => PMF.pure ⟨axisZ1R2, 0⟩) (fun _ _ => PMF.pure 0) κ) = 0) := by
  intro S badZeroS badRadius validInst axisZ1R2
  have hS_indep : LinearIndependent ℝ S :=
    (Pi.basisFun ℝ (Fin 2)).linearIndependent.comp _ (Fin.cast_injective _)
  have hS_mem : ∀ i, S i ∈ stdSupLattice 1 := fun _ => Submodule.subset_span ⟨_, rfl⟩
  have hbadS : ¬ IncGDD.IsValidInstance (fun _ => 0) 1 badZeroS.L badZeroS.S badZeroS.r := by
    intro hv
    have hi : 0 < finrank ℤ (stdSupLattice 1) := by simp [finrank_stdSupLattice]
    exact hv.linearIndependent.ne_zero ⟨0, hi⟩ rfl
  have hbadR :
      ¬ IncGDD.IsValidInstance (fun _ => 1) (1 / 2) badRadius.L badRadius.S badRadius.r := by
    intro hv
    have hlt := hv.radius_gt
    norm_num [badRadius] at hlt
  have hvalidInst :
      IncGDD.IsValidInstance (fun _ => 1) (1 / 2) validInst.L validInst.S validInst.r :=
    ⟨hS_indep, hS_mem, by norm_num [validInst]⟩
  have hsolZeroG : IncGDD.IsSolution 0 validInst.L validInst.S validInst.t validInst.r 0 :=
    ⟨validInst.L.zero_mem, by norm_num [validInst]⟩
  have hbadAxis : ¬ IsValidLattice axisZ1R2 := by
    intro hlat
    have hmem : Pi.single (1 : Fin 2) (1 : ℝ) ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)) :=
      Submodule.mem_top
    rw [← hlat.span_top] at hmem
    have hle : Submodule.span ℝ (axisZ1R2 : Set (Fin 2 → ℝ)) ≤
        Submodule.span ℝ ({Pi.single (0 : Fin 2) (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
      refine Submodule.span_le.2 fun y hy => ?_
      rcases Submodule.mem_span_singleton.1 hy with ⟨k, rfl⟩
      rw [← Int.cast_smul_eq_zsmul ℝ k]
      exact Submodule.smul_mem (Submodule.span ℝ _) (k : ℝ) (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.1 (hle hmem) with ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp at h1
  have hsolAxis : GDD.IsSolution (fun _ => 1) (1 / 2) axisZ1R2 0 0 :=
    ⟨axisZ1R2.zero_mem, by norm_num⟩
  refine ⟨?_, ?_, ⟨isValidLattice_stdSupLattice 1, hvalidInst, hsolZeroG, ?_⟩, ?_, hbadAxis,
    ⟨hsolAxis, ?_⟩⟩
  · simp [incGDDGame, hbadS, Game.succProbability]
  · simp only [incGDDGame, PMF.pure_bind, hbadR, and_false, false_and, decide_false,
      Game.succProbability]
    simp
  · simp [incGDDGame, Game.succProbability]
  · simp [givpGame, not_isValidLattice_top_real, Game.succProbability]
  · simp [gddGame, hbadAxis, Game.succProbability]

end CslibFrontierTests.Crypto.ConcreteLatticeGivp

end ConcreteLatticeGivpSection

/-! ## ConcreteSIS -/

section ConcreteSISSection

namespace CslibFrontierTests.Crypto.ConcreteSIS

open Cslib Cslib.Crypto Cslib.Probability
open scoped _root_.Matrix NNReal ENNReal

/-! ### `q ≤ β` concrete and asymptotic refutations -/

/-- Uniformly valid `κ`-varying SIS parameter family hitting the trivial `q ≤ β` boundary (`m = κ +
1`, `q = 3`, `β = 3`), used to exercise `isPPT_qBasisSolver`, `not_sis_of_q_le_beta`, and
`not_sisEll2_of_q_le_beta`. -/
private def qLeBetaParams : SISParams where
  n _ := 1
  m κ := κ + 1
  q _ := 3
  β _ := 3
  hq _ := inferInstance

/-- Unfolding exposed `qBasisFixedSolver` externally under `module`: fixed `q = 3 ≤ β = 3` breaks
`sisFixedGame` at nonzero `κ = 2` against a non-constant resource bound `ε`. -/
example : ¬ Game.SuccWithin (sisFixedGame 3 1 2 3)
    (fun _ (budget : ℕ) S => ∃ A₀ : Matrix (Fin 1) (Fin 2) (ZMod 3), S A₀ = pure (qBasisVec 3 2)
      ∧ budget ≥ 1)
    (fun κ budget => if budget = 1 then (3 : ℝ≥0) / (κ + 4) else 1) :=
  not_sisFixed_succWithin_of_q_le_beta 2 1 (by decide) (by decide)
    ⟨0, rfl, le_rfl⟩ (by norm_num)

private theorem qLeBetaParams_hm :
    Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.m
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  change Turing.MultiTapeTM.ComputableInPolyTime (fun κ => κ + 1) _ _
  polytime

private theorem qLeBetaParams_hq :
    Turing.MultiTapeTM.ComputableInPolyTime qLeBetaParams.q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
  change Turing.MultiTapeTM.ComputableInPolyTime (fun _ => 3) _ _
  exact .const 3

/-- Family `q ≤ β` refutation at nonzero `κ = 5` against non-constant `ε` (`κ / (κ + 6) < 1`)
for uniform strict PPT solvers (`S.IsPPT`), discharged via `isPPT_qBasisSolver`. -/
example : ¬ Game.SuccWithin (sisConcreteGame qLeBetaParams)
    (fun _ (_ : Unit) S => S.IsPPT)
    (fun κ _ => (κ : ℝ≥0) / (κ + 6)) :=
  not_sisConcreteGame_succWithin_of_q_le_beta qLeBetaParams 5 () (by simp [qLeBetaParams])
    (by simp [qLeBetaParams])
    (isPPT_qBasisSolver qLeBetaParams qLeBetaParams_hm qLeBetaParams_hq) (by norm_num)

/-- Asymptotic `¬ SIS` converse via `isPPT_qBasisSolver` and `not_sis_of_q_le_beta`. -/
example : ¬ SIS qLeBetaParams :=
  not_sis_of_q_le_beta qLeBetaParams qLeBetaParams_hm qLeBetaParams_hq
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun κ =>
      ⟨Nat.succ_pos κ, by simp [qLeBetaParams]⟩))

/-- Asymptotic `¬ SISEll2` converse for the same `q ≤ β` parameter family. -/
example : ¬ SISEll2 qLeBetaParams :=
  not_sisEll2_of_q_le_beta qLeBetaParams qLeBetaParams_hm qLeBetaParams_hq
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun κ =>
      ⟨Nat.succ_pos κ, by simp [qLeBetaParams]⟩))

/-! ### Compressing Ajtai brute-force pigeonhole refutation -/

private def compressingParams : SISParams where
  n _ := 1
  m κ := κ + 2
  q _ := 2
  β _ := 1
  hq _ := inferInstance

/-- Executable brute-force check: at `κ = 0` (`n = 1, m = 2, q = 2`) on `A = !![1, 1]`,
`compressingAjtaiCollider` computes the colliding pair `([false, false], [true, true])`. -/
example :
    compressingAjtaiCollider compressingParams 0 ⟨0, !![(1 : ZMod 2), 1]⟩ =
      pure ([false, false], [true, true]) := by
  dsimp only [compressingAjtaiCollider]
  rfl

/-- Compressing `2 ^ 1 < 2 ^ (κ + 2)` breaks `ajtaiWordCollisionGame` at `κ = 3` against
unbounded adversaries (`fun _ _ _ => True`) and non-constant bound `κ / (κ + 1) < 1`, witnessed by
the exponential-time brute-force search `compressingAjtaiCollider` (not a PPT attack). -/
example : ¬ Game.SuccWithin (ajtaiWordCollisionGame compressingParams)
    (fun _ (_ : Unit) _ => True)
    (fun κ _ => (κ : ℝ≥0) / (κ + 1)) :=
  not_ajtaiWordCollision_succWithin_of_compressing compressingParams 3 ()
    (by simp [compressingParams]) trivial (by norm_num)

/-! ### `ℓ₂`-SIS MR07 brute-force threshold and `ℓ_∞`/`ℓ₂` gap witness -/

/-- Executable brute-force check: on `q = 3, n = 1, m = 2` and `A = !![1, 2]`,
`pigeonholeEll2FixedSolver 3 1 2` computes the short nonzero kernel vector `![-1, -1]`. -/
example :
    pigeonholeEll2FixedSolver 3 1 2 !![(1 : ZMod 3), 2] = pure ![-1, -1] := by
  dsimp only [pigeonholeEll2FixedSolver]
  congr 1
  decide

/-- Unconditional MR07 Lemma 5.2 threshold refutation (`√2 · 3^{1/2} = √6 ≤ 3`) on
`sisEll2FixedGame` at `κ = 4` against unbounded adversaries (`fun _ _ _ => True`) and non-constant
`ε`, witnessed by the exponential-time brute-force search `pigeonholeEll2FixedSolver` (not a PPT
attack). -/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 3)
    (fun _ (_ : Unit) _ => True)
    (fun κ _ => (κ : ℝ≥0) / (κ + 2)) := by
  have hmr : Real.sqrt (2 : ℕ) * ((3 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / (2 : ℕ)) ≤ 3 := by
    norm_num only
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (2 * 3) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact not_sisEll2Fixed_succWithin_of_pigeonhole 4 () (by decide) hmr trivial (by norm_num)

private def mr07ToyParams : SISParams where
  n _ := 1
  m _ := 2
  q _ := 3
  β _ := 3
  hq _ := inferInstance

/-- Family MR07 Lemma 5.2 threshold refutation on `sisEll2ConcreteGame` at `κ = 2` against
unbounded adversaries (`fun _ _ _ => True`), witnessed by the exponential-time brute-force search
`pigeonholeEll2Solver` (not a PPT attack). -/
example : ¬ Game.SuccWithin (sisEll2ConcreteGame mr07ToyParams)
    (fun _ (_ : Unit) _ => True)
    (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hmr : Real.sqrt (mr07ToyParams.m 2) *
      (mr07ToyParams.q 2 : ℝ) ^ ((mr07ToyParams.n 2 : ℝ) / mr07ToyParams.m 2) ≤
      (mr07ToyParams.β 2 : ℝ) := by
    change Real.sqrt (2 : ℕ) * ((3 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / (2 : ℕ)) ≤ 3
    norm_num only
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (2 * 3) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact not_sisEll2Concrete_succWithin_of_pigeonhole mr07ToyParams 2 () (by decide) hmr trivial
    (by norm_num)

/-- Concrete `ℓ₂`-SIS witness on `n = 1, m = 2, q = 3, β = √2` against `ε = 1 / 4 < 1 / 3`:
`![1, 1]` has `‖![1, 1]‖_∞ = 1` (hence `‖![1, 1]‖₂ ≤ √2`) and solves `A` whenever
`A 0 0 + A 0 1 = 0` (`3` of `9` matrices). -/
example : ¬ Game.SuccWithin (sisEll2FixedGame 3 1 2 (Real.sqrt 2))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro h
  classical
  have hle := h 0 () (fun _ => pure ![1, 1]) trivial
  have hsol : ∀ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
      SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] ↔ A 0 0 + A 0 1 = 0 := by
    intro A
    constructor
    · intro ⟨_, _, hker⟩
      have h0 := congrFun hker 0
      simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · intro hsum
      have hinf : SIS.IsSolution A 1 ![1, 1] := by
        refine ⟨by decide, fun i => by fin_cases i <;> decide, ?_⟩
        ext i
        fin_cases i
        simpa [InKernelLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsum
      simpa using hinf.isEll2Solution
  have hprob : Game.succProbability (sisEll2FixedGame 3 1 2 (Real.sqrt 2)
      (fun _ => pure ![1, 1]) 0) = (3 : ℝ≥0)⁻¹ := by
    rw [sisEll2FixedGame, sisEll2Experiment, Game.succProbability]
    have heq : (ProbComp.eval do
        let A ← ProbComp.uniform (Matrix (Fin 1) (Fin 2) (ZMod 3))
        let z ← (pure (![1, 1] : Fin 2 → ℤ))
        return @decide (SIS.IsEll2Solution A (Real.sqrt 2) z) (Classical.propDecidable _)) true =
        ((3 : ℝ≥0∞)⁻¹) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ProbComp.eval_uniform]
      rw [PMF.bind_apply]
      have hcond : (∑' A : Matrix (Fin 1) (Fin 2) (ZMod 3),
          PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 3)) A *
            PMF.pure (@decide (SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1])
              (Classical.propDecidable _)) true) =
          ∑ A : Matrix (Fin 1) (Fin 2) (ZMod 3),
            if A 0 0 + A 0 1 = 0 then (9 : ℝ≥0∞)⁻¹ else 0 := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hcard : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 3)) = 9 := by decide
        by_cases ha : A 0 0 + A 0 1 = 0
        · have hs : SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := (hsol A).mpr ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
        · have hs : ¬ SIS.IsEll2Solution A (Real.sqrt 2) ![1, 1] := mt (hsol A).mp ha
          simp [PMF.uniformOfFintype_apply, hcard, ha, hs]
      rw [hcond]
      have hcnt : (Finset.univ.filter fun A : Matrix (Fin 1) (Fin 2) (ZMod 3) =>
          A 0 0 + A 0 1 = 0).card = 3 := by decide
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt,
        Nat.cast_ofNat]
      have h9 : (9 : ℝ≥0∞) = 3 * 3 := by norm_num
      rw [h9, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [heq]
    change (((((3 : ℝ≥0) : ℝ≥0∞)⁻¹)).toNNReal) = _
    rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_coe]
  rw [hprob] at hle
  exact not_lt_of_ge hle (by norm_num)

/-! ### `SelfTargetMSIS` `0`-query guessing and `1`-query zero-matrix witnesses -/

private def toyChallengeEncode : ZMod 5 ↪ (Fin 1 → ZMod 5) :=
  ⟨fun c _ => c, fun _ _ h => congrFun h 0⟩

/-- `0`-query guessing lower bound refuting non-constant `ε κ Q = Q / 5` at `Q = 0` (`0 < 1 / 5`)
using the nonzero challenge `z₀ = ![1]` (`c₀ = 1`) under query-bounded adversaries. -/
example (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) :
    ¬ Game.SuccWithin
        (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 1 matrices (PMF.pure ()))
        (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q)
        (fun _ Q => (Q : ℝ≥0) / 5) :=
  ModuleSIS.SelfTarget.not_selfTarget_succWithin_of_zeroQueryGuess (some ∘ toyChallengeEncode) 1
    matrices (PMF.pure ()) 3 0 ![1] (fun j => Fin.eq_zero j ▸ by decide) 1
    (congrArg some (funext fun j => Fin.eq_zero j ▸ rfl))
    (ModuleSIS.SelfTarget.isQueryBounded_zeroQueryGuessAdversary ![1]) (by norm_num)

/-- Challenge expansion into `{-1, 1} ⊆ Fin 1 → ZMod 5` with `0 ∉ Im(nonzeroBoolExpand)`, modeling
a positive-weight challenge ball `B_τ` (`τ > 0`). -/
private def nonzeroBoolExpand : Bool → Option (Fin 1 → ZMod 5)
  | false => some ![-1]
  | true => some ![1]

/-- Positive witness (`0 ∉ Im(nonzeroBoolExpand)`, `radius = 1`): `zeroQueryGuessAdversary ![1]`
uses a nonzero witness and attains `1 / 2 ≤ succProbability`, refuting any `SuccWithin` bound with
`ε κ 0 < 1 / 2`. -/
example (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) :
    (∀ c, nonzeroBoolExpand c ≠ some 0) ∧
      (![1] : Fin 1 → ℤ) ≠ 0 ∧
      ((1 / 2 : ℝ≥0) ≤ Game.succProbability
        (ModuleSIS.SelfTarget.selfTargetGame nonzeroBoolExpand 1 matrices (PMF.pure ())
          (ModuleSIS.SelfTarget.zeroQueryGuessAdversary ![1]) 0)) ∧
      ¬ Game.SuccWithin
          (ModuleSIS.SelfTarget.selfTargetGame nonzeroBoolExpand 1 matrices (PMF.pure ()))
          (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q)
          (fun _ Q => (Q : ℝ≥0) / 2) := by
  have hzero : ∀ c, nonzeroBoolExpand c ≠ some 0 := by
    intro c hc
    cases c
    · exact absurd (congrFun (Option.some.inj hc) 0) (by decide)
    · exact absurd (congrFun (Option.some.inj hc) 0) (by decide)
  have hne : (![1] : Fin 1 → ℤ) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have hbd : ∀ j : Fin 1, |(![1] : Fin 1 → ℤ) j| ≤ (1 : ℕ) := by
    intro j
    rw [Fin.eq_zero j]
    decide
  have hexp : nonzeroBoolExpand true = some (fun j => ((![1] : Fin 1 → ℤ) j : ZMod 5)) := by
    refine congrArg some (funext fun j => ?_)
    rw [Fin.eq_zero j]
    rfl
  refine ⟨hzero, hne, ?_, ?_⟩
  · simpa [Fintype.card_bool] using
      ModuleSIS.SelfTarget.inv_card_le_succProbability_selfTargetGame_zeroQueryGuess
        nonzeroBoolExpand 1 matrices (PMF.pure ()) ![1] hbd true hexp 0
  · exact ModuleSIS.SelfTarget.not_selfTarget_succWithin_of_zeroQueryGuess
      nonzeroBoolExpand 1 matrices (PMF.pure ()) 0 0 ![1] hbd true hexp
      (ModuleSIS.SelfTarget.isQueryBounded_zeroQueryGuessAdversary ![1]) (by norm_num)

/-- Negative witness (`0 ∉ Im(nonzeroBoolExpand)`, `radius = 0`): because `0` is outside the image
of `nonzeroBoolExpand`, every adversary has exact success probability `0` at `radius = 0`. -/
example (matrices : PMF (Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5)))
    (adv : ModuleSIS.SelfTarget.Adversary 1 1 1 5 Bool Unit) (κ : ℕ) :
    Game.succProbability
      (ModuleSIS.SelfTarget.selfTargetGame nonzeroBoolExpand 0 matrices (PMF.pure ()) adv κ) = 0 :=
  ModuleSIS.SelfTarget.succProbability_selfTargetGame_zero_radius_eq_zero
    nonzeroBoolExpand
    (fun c hc => by
      cases c
      · exact absurd (congrFun (Option.some.inj hc) 0) (by decide)
      · exact absurd (congrFun (Option.some.inj hc) 0) (by decide))
    matrices (PMF.pure ()) adv κ

open ModuleSIS.SelfTarget in
private theorem not_selfTarget_oneQuery_succWithin_zeroMat {d k n q : ℕ} [NeZero q]
    {C Coins : Type} [Fintype C] [Nonempty C]
    (encode : C → Fin n → ZMod q) (radius : ℕ) (hradius : q / 2 ≤ radius)
    (coins : PMF Coins) {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin
        (selfTargetGame (some ∘ encode) radius
          (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins)
        (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q) (fun _ _ => ε) := by
  intro h
  classical
  let pt0 : Point d n q := ⟨[], 0⟩
  let y : C → Fin (k + 1) → Fin n → ℤ := fun c i j =>
    if i = Fin.last k then (encode c j).valMinAbs else 0
  let adv : Adversary d k n q C Coins := fun _ _ => do
    let c ← OracleComp.query (spec := fun _ : Point d n q => C) pt0
    return ([], y c)
  have hQ : ∀ A s, (adv A s).IsQueryBounded 1 := fun _ _ =>
    .liftBind pt0 _ 0 (fun _ => .pure _ 0)
  have hzero_prod (v : Fin (k + 1) → Fin n → ℤ) :
      product (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q)) v = 0 := by
    ext i j
    simp [product, moduleSISMap, negacyclicMul]
  have hbd (c : C) (i : Fin (k + 1)) (j : Fin n) : |y c i j| ≤ (radius : ℤ) := by
    dsimp only [y]
    split_ifs
    · have hlt := (encode c j).val_lt
      rw [ZMod.valMinAbs_def_pos, abs_le]
      split_ifs <;> constructor <;> omega
    · simp
  have hfresh : Protocols.ROMSignature.oracle C pt0 [] =
      (PMF.uniformOfFintype C).bind fun c => PMF.pure (c, [(pt0, c)]) :=
    Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hconst (c : C) :
      (Protocols.ROMSignature.oracle C ⟨[], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y c)⟩ [(pt0, c)]).bind
          (fun r => PMF.pure (accepts (some ∘ encode) radius (y c) r.1)) = PMF.pure true := by
    rw [hzero_prod]
    have hrun_some : Protocols.ROMSignature.oracle C pt0 [(pt0, c)] =
        PMF.pure (c, [(pt0, c)]) :=
      Protocols.ROMSignature.run_oracle_of_lookup_eq_some (by simp)
    change (Protocols.ROMSignature.oracle C pt0 [(pt0, c)]).bind _ = _
    rw [hrun_some, PMF.pure_bind]
    simp [accepts, hbd, y, ZMod.coe_valMinAbs]
  have hgame : game (some ∘ encode) radius coins adv 0 = PMF.pure true := by
    simp only [game, adv, Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, PMF.bind_bind, PMF.pure_bind]
    change (coins.bind fun _ => (Protocols.ROMSignature.oracle C pt0 []).bind fun p =>
      (Protocols.ROMSignature.oracle C ⟨[], product (0 : Matrix (Fin d) (Fin (k + 1))
        (Fin n → ZMod q)) (y p.1)⟩ p.2).bind
        fun r => PMF.pure (accepts (some ∘ encode) radius (y p.1) r.1)) = PMF.pure true
    rw [hfresh]
    simp only [PMF.bind_bind, PMF.pure_bind, hconst, PMF.bind_const]
  have h1 : Game.succProbability
      (selfTargetGame (some ∘ encode) radius
        (PMF.pure (0 : Matrix (Fin d) (Fin (k + 1)) (Fin n → ZMod q))) coins adv 0) = 1 := by
    simp [selfTargetGame, Game.succProbability, PMF.pure_bind, hgame, PMF.pure_apply]
  exact not_lt_of_ge (h1 ▸ h 0 1 adv hQ) hε

/-- Unconditional `1`-query adaptive forgery break on `PMF.pure 0` at `q = 5, radius = 2 ≥ 5 / 2`.
-/
example : ¬ Game.SuccWithin
    (ModuleSIS.SelfTarget.selfTargetGame (some ∘ toyChallengeEncode) 2
      (PMF.pure (0 : Matrix (Fin 1) (Fin 2) (Fin 1 → ZMod 5))) (PMF.pure ()))
    (fun (_ Q : ℕ) adv => ∀ A s, (adv A s).IsQueryBounded Q) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_selfTarget_oneQuery_succWithin_zeroMat toyChallengeEncode 2
    (by decide) (PMF.pure ()) (by norm_num)

/-- Computable `DecidableEq` on `ModuleSIS.SelfTarget.Point` across strict `module` boundaries:
identifies equal points and distinguishes points differing in `msg` or `product`. -/
example :
    let p : ModuleSIS.SelfTarget.Point 1 1 2 := { msg := [true], product := fun _ _ => 0 }
    (p = ⟨[true], 0⟩) ∧
      (p ≠ { p with msg := [false] }) ∧
      (p ≠ { p with product := fun _ _ => 1 }) := by
  decide

end CslibFrontierTests.Crypto.ConcreteSIS

end ConcreteSISSection

/-! ## ConcreteFuzzyExtractor -/

section ConcreteFuzzyExtractorSection

namespace CslibFrontierTests.Crypto.ConcreteFuzzyExtractor

open Cslib Cslib.Crypto Cslib.Crypto.FuzzyExtractor Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Uniform `ZMod` LWE noise has zero concrete distinguishing error for any resource predicate. -/
private theorem lweWithErrors_indistinguishableWithin_uniform {n m w : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → LWE.Distinguisher n m w → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ w κ))) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within (fun _ _ => 0) := by
  intro κ r D _
  change LWE.advantage _ _ (D κ) ≤ 0
  rw [LWE.advantage_uniform_error_eq_zero]

private theorem lwe_indistinguishableWithin_uniform {n m w : ℕ → ℕ} {Resource : Type*}
    (Within : ℕ → Resource → LWE.Distinguisher n m w → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (ZMod (2 ^ w κ))) (D κ))
      (fun D κ => LWE.randomGame (D κ)) Within (fun _ _ => 0) := by
  simp only [Probability.PMF.pi_uniformOfFintype]
  exact lweWithErrors_indistinguishableWithin_uniform (n := n) (m := m) (w := w) Within

/-- Concrete uniform-additive `decodeThenExtract` security with error `0`, plus fixed-parameter
extraction via `computationallySecureFor_of_indistinguishableWithin`. -/
private theorem decodeThenExtract_add_uniform_concrete :
    ComputationallySecureFor
      (decodeThenExtract 2 1 2 (fun _ _ => pure none)
        (fun (s x : Fin 1 → ZMod 2) => s + x))
      {PMF.uniformOfFintype (Fin 2 → ZMod 2)} (fun _ => True) 0 := by
  have hwithin : ∀ source ∈ ({fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 2)} :
        Set (ℕ → PMF (Fin 2 → ZMod 2))),
      Game.IndistinguishableWithin
        (fun (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) κ =>
          (decodeThenExtract 2 1 2 (fun _ _ => pure none)
            (fun (s x : Fin 1 → ZMod 2) => s + x)).realGame (source κ) (D κ))
        (fun D κ => (decodeThenExtract 2 1 2 (fun _ _ => pure none)
          (fun (s x : Fin 1 → ZMod 2) => s + x)).idealGame (source κ) (D κ))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    rintro _ rfl
    exact indistinguishableWithin_decodeThenExtract_add_uniform
      (m := fun _ => 2) (n := fun _ => 1) (q := fun _ => 2)
      (fun _ _ _ => pure none) (fun _ (_ : Unit) _ => True)
  exact computationallySecureFor_of_indistinguishableWithin hwithin 0 ()
    (by rintro _ rfl; exact ⟨_, rfl, rfl⟩)
    (fun D _ => ⟨fun _ => D, trivial, rfl⟩)

/-- Concrete `lweFuzzyExtractor` security transferred from uniform-noise concrete LWE. -/
private theorem lweFuzzyExtractor_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin (1 + 1) → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (D : LWEFamily.Distinguisher (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)) κ =>
        (lweFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ)).realGame
          (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun D κ => (lweFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ)).idealGame
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) (D κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  simpa using indistinguishableWithin_lweFuzzyExtractor_of_reduction_within
    (m := fun _ => 2) (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    decode (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (lweWithErrors_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ r => r) (fun _ r => r)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Exact zero-error LWE decoder over `ZMod 2` for 1-column matrices `Fin m × Fin 1`: picks any
nonzero row of `A` and returns its syndrome bit, or `none` when `A = 0`. -/
private noncomputable def toyBinaryDecoder (m : ℕ)
    (A : Matrix (Fin m) (Fin 1) (ZMod 2)) (y : Fin m → ZMod 2) :
    ProbComp (Option (Fin 1 → ZMod 2)) :=
  letI := Classical.dec
  if h : ∃ i : Fin m, A i 0 ≠ 0 then
    pure (some fun _ => y (Classical.choose h))
  else
    pure none

private theorem zmod2_ne_zero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem toyBinaryDecoder_eval_eq_pure {m : ℕ}
    (s : Fin 1 → ZMod 2) {A : Matrix (Fin m) (Fin 1) (ZMod 2)} (hA : A ≠ 0) :
    ProbComp.eval (toyBinaryDecoder m A (A.mulVec s + 0)) = PMF.pure (some s) := by
  classical
  have hex : ∃ i : Fin m, A i 0 ≠ 0 := by
    by_contra hnone
    apply hA
    ext i j
    rw [Subsingleton.elim j 0]
    exact not_not.mp fun h => hnone ⟨i, h⟩
  simp only [toyBinaryDecoder]
  rw [dite_eq_left_of_eq_true (eq_true hex), ProbComp.eval_pure]
  refine congrArg PMF.pure (congrArg some (funext fun j => ?_))
  rw [Subsingleton.elim j 0]
  have hentry := zmod2_ne_zero_eq_one (A (Classical.choose hex) 0) (Classical.choose_spec hex)
  simp [Matrix.mulVec, dotProduct, hentry]

private theorem toyBinaryDecoder_correct (m : ℕ) :
    DecoderCorrectWithError (toyBinaryDecoder m) 0 ((2 ^ m : ℝ≥0)⁻¹) := by
  intro s e he
  have he0 : e = 0 := by
    rw [← hammingNorm_eq_zero]
    exact Nat.eq_zero_of_le_zero he
  subst he0
  rw [← ENNReal.coe_le_coe]
  simp only [Game.failProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    decodeGame, decodeCheck, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [PMF.bind_apply, tsum_eq_single (0 : Matrix (Fin m) (Fin 1) (ZMod 2))]
  · have hle : ((ProbComp.eval (toyBinaryDecoder m 0
          ((0 : Matrix (Fin m) (Fin 1) (ZMod 2)).mulVec s + 0))).bind
        (fun sOpt => PMF.pure (decide (sOpt = some s)))) false ≤ 1 := PMF.coe_le_one _ _
    have hunif : (PMF.uniformOfFintype (Matrix (Fin m) (Fin 1) (ZMod 2))) 0 =
        (((2 ^ m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [PMF.uniformOfFintype_apply]
      change ((Fintype.card (Fin m → Fin 1 → ZMod 2) : ℝ≥0∞))⁻¹ = _
      simp [ZMod.card]
    refine (mul_le_mul_of_nonneg_left hle zero_le).trans_eq ?_
    simp [hunif]
  · intro A hA
    rw [toyBinaryDecoder_eval_eq_pure s hA, PMF.pure_bind]
    simp

/-- Concrete `Game.SuccWithin` setup correctness bound `1 / 8` for `commonMatrixFuzzyExtractor`
instantiated with `toyBinaryDecoder 3` on `Fin 3 → ZMod 2`. -/
private theorem commonMatrix_setupCorrect_concrete :
    Game.SuccWithin
      (fun (pair : ℕ → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) κ =>
        setupReproduceFailureGame
          (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (pair κ).1 (pair κ).2)
      (fun κ (_ : Unit) pair => (pair κ).1 = (pair κ).2)
      (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hdec : DecoderCorrectWithError (toyBinaryDecoder 3) 0 (1 / 8 : ℝ≥0) := by
    rw [show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num]
    exact toyBinaryDecoder_correct 3
  exact succWithin_setupReproduceFailureGame_commonMatrix
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (t := fun _ => 0) (δ := fun _ => (1 / 8 : ℝ≥0))
    (fun _ => toyBinaryDecoder 3) (fun _ => hdec) (fun pair => pair)
    (fun κ _ pair => (pair κ).1 = (pair κ).2)
    (fun κ _ pair heq => by simp [heq])

/-- Concrete weak-reusability instantiation for `commonMatrixFuzzyExtractor` under
uniform-noise concrete LWE. -/
private theorem commonMatrix_weaklyReusable_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin (1 + 1) → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => weakReuseRealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1)
          (LWEFamily.encVector 2 1) (LWEFamily.encVector 1 1) κ))
      (fun A κ => weakReuseIdealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin (1 + 1)) (ZMod (2 ^ 1))))
        (commonMatrixFuzzyExtractor 2 1 1 (2 ^ 1) (decode κ))
        (PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1))) 0
        (A.toReuseAdversary 2 1 (LWEFamily.encView 2 (1 + 1) 1)
          (LWEFamily.encVector 2 1) (LWEFamily.encVector 1 1) κ))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  simpa using weakReuse_indistinguishableWithin_commonMatrix_of_lweWithErrors_of_reduction_within
    (m := fun _ => 2) (k := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    decode (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod (2 ^ 1)))
    (lweWithErrors_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ r => r) (fun _ r => r) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Concrete strong-reusability instantiation for the Section 5 scheme
`lweEncryptFuzzyExtractor` with `Q = fun _ => 1` and uniform noise. -/
private theorem lweEncrypt_stronglyReusable_uniformNoise_concrete
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin 1 → ZMod (2 ^ 1)))) :
    Game.IndistinguishableWithin
      (fun (A : WordReuseAdversary) κ => strongReuseRealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
        (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 0
        (LWEFamily.typedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun A κ => strongReuseIdealGame
        (ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
        (lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
          (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
        (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))) 0
        (LWEFamily.typedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ))
      (fun κ (_ : Unit) A => ∀ M pStar,
        ((LWEFamily.typedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ).query
          M pStar).IsQueryBounded 1)
      (fun _ _ => 0) := by
  have hE : ∀ κ : ℕ, ProbComp.eval (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) =
      PMF.pi fun _ : Fin 1 => PMF.uniformOfFintype (ZMod (2 ^ 1)) := fun _ => by
    rw [ProbComp.eval_uniform, Probability.PMF.pi_uniformOfFintype]
  simpa using strongReuse_indistinguishableWithin_lweEncrypt_of_lwe_of_reduction_within
    (m := fun _ => 2) (n := fun _ => 1) (l := fun _ => 1) (w := fun _ => 1)
    (t := fun _ => 0) (Q := fun _ => 1)
    (fun _ => PMF.uniformOfFintype (ZMod (2 ^ 1)))
    (fun _ => ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) hE decode
    (lwe_indistinguishableWithin_uniform (fun _ (_ : Unit) _ => True))
    (fun _ _ _ hq M pStar => hq M pStar)
    (fun _ r => r) (fun _ r => r) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)

/-- Concrete-to-asymptotic recovery for `lweEncryptFuzzyExtractor` via
`stronglyReusable_of_indistinguishableWithin` on `WordReuseAdversary.IsPPT` with typed shift-query
bound `1`. -/
private theorem lweEncrypt_stronglyReusable_uniformNoise_asymptotic
    (decode : (κ : ℕ) → Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1)) →
      (Fin 2 → ZMod (2 ^ 1)) → ProbComp (Option (Fin 1 → ZMod (2 ^ 1)))) :
    StronglyReusable
      (fun _ => ProbComp.uniform (Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 1))))
      (fun κ => lweEncryptFuzzyExtractor 2 1 1 (2 ^ 1)
        (ProbComp.uniform (Fin 1 → ZMod (2 ^ 1))) (decode κ))
      (fun _ => 0)
      {fun _ => PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype (ZMod (2 ^ 1))}
      (fun _ => encProd (Cslib.Matrix.encBinary 2 1 1) (encEncryptHelper 2 1 1 1))
      (fun _ => encEncryptHelper 2 1 1 1)
      (fun _ => encBitString 1)
      (fun A => A.IsPPT ∧ ∀ κ M pStar,
        ((LWEFamily.typedAdversary (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) A κ).query
          M pStar).IsQueryBounded 1) :=
  stronglyReusable_of_indistinguishableWithin
    (fun (_ : ℕ → Unit) => True)
    (by rintro _ rfl; exact lweEncrypt_stronglyReusable_uniformNoise_concrete decode)
    (fun _ hA => ⟨fun _ => (), trivial, fun κ => hA.2 κ⟩)
    (fun _ _ => negligible_zero)

private def WithinStrongQueryBound (κ q : ℕ)
    (adv : ℕ → StrongReuseAdversary (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)) 3 2
      (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) (Fin 1 → ZMod 2)) : Prop :=
  ∀ A cStar, ((adv κ).query A cStar).IsQueryBounded q

private noncomputable def twoQueryRejectStrongAttacker :
    StrongReuseAdversary (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)) 3 2
      (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) (Fin 1 → ZMod 2) where
  query _ _ := do
    let _ ← ProbOracleComp.query 0
    let _ ← ProbOracleComp.query 0
    return 0
  guess _ _ := pure false

/-- Non-vacuous strong-reusability separation on `commonMatrixFuzzyExtractor` (`m = 3, k = 1,
l = 0, q = 2`, decoder error `1 / 8`): exercises `WithinStrongQueryBound` with both a 1-query
acceptance witness for `commonMatrixStrongAttack (toyBinaryDecoder 3)` and a 2-query rejection
witness, refuting concrete strong reusability at bound `1 / 4 < 3 / 8`. -/
private theorem commonMatrix_not_strongReuseWithin_concrete :
    WithinStrongQueryBound 0 1 (fun _ => commonMatrixStrongAttack (toyBinaryDecoder 3)) ∧
    ¬ WithinStrongQueryBound 0 1 (fun _ => twoQueryRejectStrongAttacker) ∧
    ¬ Game.IndistinguishableWithin
      (fun (adv : ℕ → StrongReuseAdversary (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)) 3 2
          (Fin 1 → ZMod 2) (Fin 3 → ZMod 2) (Fin 1 → ZMod 2)) κ =>
        strongReuseRealGame (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0 (adv κ))
      (fun adv κ =>
        strongReuseIdealGame (ProbComp.uniform (Matrix (Fin 3) (Fin (1 + 0)) (ZMod 2)))
          (commonMatrixFuzzyExtractor 3 1 0 2 (toyBinaryDecoder 3))
          (PMF.uniformOfFintype (Fin 3 → ZMod 2)) 0 (adv κ))
      WithinStrongQueryBound
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hadm : WithinStrongQueryBound 0 1 (fun _ => commonMatrixStrongAttack (toyBinaryDecoder 3)) :=
    fun A cStar => isQueryBounded_commonMatrixStrongAttack (toyBinaryDecoder 3) A cStar
  have hrej : ¬ WithinStrongQueryBound 0 1 (fun _ => twoQueryRejectStrongAttacker) := by
    intro h
    have hq := h 0 0
    simp only [twoQueryRejectStrongAttacker, ProbOracleComp.IsQueryBounded] at hq
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hq with ⟨_, hcont⟩
    rcases OracleComp.IsCostBounded.liftBind_iff.mp (hcont (0, 0)) with ⟨hle, _⟩
    simp only [Sum.elim_inr] at hle
    omega
  have hdec : DecoderCorrectWithError (toyBinaryDecoder 3) 0 (1 / 8 : ℝ≥0) := by
    rw [show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num]
    exact toyBinaryDecoder_correct 3
  exact ⟨hadm, hrej, not_strongReuseWithin_commonMatrix_of_attack
    (m := fun _ => 3) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (fun _ => toyBinaryDecoder 3)
    (fun _ => PMF.uniformOfFintype (Fin 3 → ZMod 2)) (fun _ => 0)
    WithinStrongQueryBound (fun _ _ => (1 / 4 : ℝ≥0)) 0 1 hdec hadm (by norm_num)⟩

private def WithinKeyCmp (_κ _q : ℕ)
    (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) : Prop :=
  ∀ r h, ProbComp.eval (D 0 r h) = PMF.pure (decide (r = h.seed))

/-- Non-vacuous key-leakage separation for `decodeThenExtract` with `ext _ s := s` on `ZMod 2`:
checks acceptance of `keyLeakageDistinguisher`, rejection of `fun _ _ _ => pure false`, and
refutes concrete `Game.IndistinguishableWithin` at error `1 / 4 < 1 / 2`. -/
private theorem decodeThenExtract_id_not_secureWithin_concrete :
    WithinKeyCmp 0 1 (fun _ => keyLeakageDistinguisher) ∧
    ¬ WithinKeyCmp 0 1 (fun _ _ _ => pure false) ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) κ =>
        (decodeThenExtract 2 1 2 (fun _ _ => pure none)
          (fun _ (s : Fin 1 → ZMod 2) => s)).realGame
            (PMF.uniformOfFintype (Fin 2 → ZMod 2)) (D κ))
      (fun D κ => (decodeThenExtract 2 1 2 (fun _ _ => pure none)
        (fun _ (s : Fin 1 → ZMod 2) => s)).idealGame
          (PMF.uniformOfFintype (Fin 2 → ZMod 2)) (D κ))
      WithinKeyCmp
      (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hadm : WithinKeyCmp 0 1 (fun _ => keyLeakageDistinguisher) := fun r h => by
    simp [keyLeakageDistinguisher]
  have hrej : ¬ WithinKeyCmp 0 1 (fun _ _ _ => pure false) := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe (h 0 ⟨0, 0, 0⟩)) true
    simp at h0
  refine ⟨hadm, hrej, not_indistinguishableWithin_decodeThenExtract_id
    (m := fun _ => 2) (n := fun _ => 1) (q := fun _ => 2) (Key := fun _ => Fin 1 → ZMod 2)
    (fun _ _ _ => pure none) (fun _ => PMF.uniformOfFintype (Fin 2 → ZMod 2))
    WithinKeyCmp (fun _ _ => (1 / 4 : ℝ≥0)) 0 1 hadm ?_⟩
  have hcard : Fintype.card (Fin 1 → ZMod 2) = 2 := by
    simp [ZMod.card]
  rw [hcard]
  norm_num

/-- Non-vacuous correctness barrier: with the failing decoder `fun _ _ => pure none`,
`reproduceFailureGame` succeeds with probability `1 / 2` even at `w = w' = 0`, refuting
`Game.SuccWithin` at error `1 / 4`. -/
private theorem lwe_noneDecoder_not_correctWithin_concrete :
    ¬ Game.SuccWithin
      (fun (_ : Unit) _ => reproduceFailureGame
        (lweFuzzyExtractor 1 1 0 2 fun _ _ => pure none) 0 0)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_succWithin_reproduceFailureGame_lwe_noneDecoder
    (m := fun _ => 1) (k := fun _ => 1) (l := fun _ => 0) (q := fun _ => 2)
    (fun _ _ => (0, 0)) (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))
    0 () () trivial (by norm_num)

private def WithinWeakQueryBound (κ q : ℕ)
    (adv : ℕ → WeakReuseAdversary Unit 2 2 (Fin 1 → ZMod 2)
      (DecodeHelper 2 1 2 (Fin 1 → ZMod 2)) (DecodeHelper 2 1 2 (Fin 1 → ZMod 2))) : Prop :=
  ∀ pp pStar, ((adv κ).query pp pStar).IsQueryBounded q

private noncomputable def oneQueryWeakAttacker :
    WeakReuseAdversary Unit 2 2 (Fin 1 → ZMod 2)
      (DecodeHelper 2 1 2 (Fin 1 → ZMod 2)) (DecodeHelper 2 1 2 (Fin 1 → ZMod 2)) where
  query _ pStar := do
    let _ ← ProbOracleComp.query 0
    return pStar
  guess _ _ := pure false

/-- Transfers concrete weak reusability under `WithinWeakQueryBound _ 0` to single-enrollment
concrete security via `indistinguishableWithin_of_weakReuse_of_reduction_within` and
`isQueryBounded_ofDistinguisher`, checking that `WithinWeakQueryBound 0 0` rejects a 1-query
adversary. -/
private theorem singleEnrollment_of_weakReuse_zeroQuery_concrete
    (fe₀ : FuzzyExtractor (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) (DecodeHelper 2 1 2 (Fin 1 → ZMod 2)))
    (sources : Set (ℕ → PMF (Fin 2 → ZMod 2)))
    (ε : ℕ → ℕ → ℝ≥0)
    (hReuse : ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun adv κ => weakReuseRealGame (pure () : ProbComp Unit) (fun _ => fe₀) (source κ) 0
        (adv κ))
      (fun adv κ => weakReuseIdealGame (pure () : ProbComp Unit) (fun _ => fe₀) (source κ) 0
        (adv κ))
      WithinWeakQueryBound ε) :
    ¬ WithinWeakQueryBound 0 0 (fun _ => oneQueryWeakAttacker) ∧
    ∀ source ∈ sources, Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin 1 → ZMod 2) → DecodeHelper 2 1 2 (Fin 1 → ZMod 2) → Experiment) κ =>
        fe₀.realGame (source κ) (D κ))
      (fun D κ => fe₀.idealGame (source κ) (D κ))
      (fun _ (_ : Unit) _ => True) (fun κ _ => ε κ 0) := by
  refine ⟨?_, indistinguishableWithin_of_weakReuse_of_reduction_within
    (fun _ => (pure () : ProbComp Unit)) (fun _ => fe₀) (fun _ => 0) sources WithinWeakQueryBound ε
    hReuse (fun _ _ => 0)
    fun κ _ D _ pp pStar => isQueryBounded_ofDistinguisher (D κ) pp pStar⟩
  intro h
  have hq := h () ⟨0, 0, 0⟩
  simp only [oneQueryWeakAttacker, ProbOracleComp.IsQueryBounded] at hq
  rcases OracleComp.IsCostBounded.liftBind_iff.mp hq with ⟨hle, _⟩
  simp only [Sum.elim_inr] at hle
  omega

end CslibFrontierTests.Crypto.ConcreteFuzzyExtractor

end ConcreteFuzzyExtractorSection

/-! ## ConcreteMLDSA -/

section ConcreteMLDSASection

namespace CslibFrontierTests.Crypto.ConcreteMLDSA

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Crypto.MLDSA.FIPS204 Cslib.OracleComp
  Cslib.Probability Cslib.Crypto.Protocols.ROMSignature

private def oneSignOneHashForger (P : Params) (Digest : Type) :
    PublicKey P → OracleComp (SigningROMSpec P Digest) Bool :=
  fun _ => do
    let _ ← OracleComp.query (spec := SigningROMSpec P Digest) (.inl [])
    let _ ← OracleComp.query (spec := SigningROMSpec P Digest) (.inr (0, []))
    return true

private theorem signingHashWithin_oneSignOneHash (P : Params) (Digest : Type) (n : ℕ) :
    SigningHashWithin P Digest n (1, 1) (oneSignOneHashForger P Digest) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact .liftBind (Sum.inl []) _ 0 fun _ =>
      .liftBind (Sum.inr (0, [])) _ 0 fun _ => .pure true 0
  · exact .liftBind (Sum.inl []) _ 1 fun _ =>
      .liftBind (Sum.inr (0, [])) _ 0 fun _ => .pure true 0

private def oneSignOneXofQuantumForger : QuantumSigningForger where
  addressBits := 0
  responseBytes := 0
  workQubits := 0
  program := fun _ => do
    let _ ← OracleComp.query (.inr (.inl .query))
    let _ ← OracleComp.query (.inr (.inr ⟨[], []⟩))
    return ⟨[], [], []⟩

private theorem quantumSigningWithin_oneSignOneXof (n : ℕ) :
    QuantumSigningWithin n (1, 1) oneSignOneXofQuantumForger := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact .liftBind (Sum.inr (Sum.inl Quantum.DeviceRequest.query)) _ 1 fun _ =>
      .liftBind (Sum.inr (Sum.inr (SigningQuery.mk [] []))) _ 0 fun _ => .pure _ 0
  · exact .liftBind (Sum.inr (Sum.inl Quantum.DeviceRequest.query)) _ 0 fun _ =>
      .liftBind (Sum.inr (Sum.inr (SigningQuery.mk [] []))) _ 0 fun _ => .pure _ 0

end CslibFrontierTests.Crypto.ConcreteMLDSA

end ConcreteMLDSASection

/-! ## Computational/Lattice/SampleDPolyTime -/

section SampleDPolyTimeSection

namespace CslibFrontierTests.Crypto.SampleDPolyTime

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.SIS.MR07
open Cslib.LinearAlgebra Cslib.Probability InnerProductSpace ZLattice
open scoped ENNReal _root_.Matrix

private def mat1 : Matrix (Fin 1) (Fin 1) ℤ := !![2]
private def mat2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]
private def mat32 : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 0, 2; 0, 0]
private def matSing : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 0]

private theorem norm_gs_mat1 : ∀ j : Fin 1, ‖gramSchmidt ℝ (intCol mat1) j‖ = 2 := by
  intro j
  fin_cases j
  have h0 : gramSchmidt ℝ (intCol mat1) 0 = intCol mat1 0 :=
    (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal (by simp) (by simp)).symm
  dsimp only
  change ‖gramSchmidt ℝ (intCol mat1) 0‖ = 2
  rw [h0, EuclideanSpace.norm_eq]
  simp [intCol, mat1]

private theorem li_mat1 : LinearIndependent ℝ (intCol mat1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hg
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    PiLp.smul_apply, intCol, mat1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Int.cast_ofNat, smul_eq_mul, PiLp.zero_apply] at h
  rw [Fin.eq_zero j]
  linarith

private theorem li_mat2 : LinearIndependent ℝ (intCol mat2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hg
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hg
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    intCol, mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero, smul_eq_mul] at h0 h1
  intro j
  fin_cases j
  · exact show g 0 = 0 by linarith
  · exact show g 1 = 0 by linarith

private theorem norm_gs_mat2 : ∀ j : Fin 2, ‖gramSchmidt ℝ (intCol mat2) j‖ = 1 := by
  intro j
  fin_cases j
  · have h0 : gramSchmidt ℝ (intCol mat2) 0 = intCol mat2 0 :=
      (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal (by simp) (by simp)).symm
    change ‖gramSchmidt ℝ (intCol mat2) 0‖ = 1
    rw [h0, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, intCol, mat2]
  · let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h1 : gramSchmidt ℝ (intCol mat2) 1 = e1 := by
      refine (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_).symm
      · have heq : e1 - intCol mat2 1 = (-2 : ℝ) • intCol mat2 0 := by
          ext r
          fin_cases r <;> simp [e1, intCol, mat2]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
      · rw [Submodule.mem_orthogonal]
        refine fun x hx => Submodule.span_induction (motive := fun y _ => inner ℝ y e1 = 0)
          ?_ (by simp)
          (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun a _ _ hy => by rw [inner_smul_left, hy, mul_zero]) hx
        rintro _ ⟨i, hi, rfl⟩
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
        subst hi0
        simp [e1, intCol, mat2, PiLp.inner_apply, Fin.sum_univ_two]
    change ‖gramSchmidt ℝ (intCol mat2) 1‖ = 1
    rw [h1, EuclideanSpace.norm_eq]
    simp [e1, Fin.sum_univ_two]

private theorem mat2_err_lt_quarter :
    (2 : ℝ) * sampleDOneDimErr 4 11 1344 ((1 / 2 : ℝ) ^ 5) +
      (1 - ((1 - (1 / 2 : ℝ) ^ 5) / (1 + (1 / 2 : ℝ) ^ 5)) ^ 2) < 1 / 4 := by
  have ht1 : (1 - 1 / (16 * (2 * (4 : ℕ) + 6 : ℝ))) ^ 1344 ≤ (1 / 2 : ℝ) ^ 6 := calc
    _ ≤ Real.exp (-((6 : ℕ) : ℝ)) := Real.one_sub_pow_le_exp (by norm_num) (by norm_num)
    _ ≤ (1 / 2 : ℝ) ^ 6 := Real.exp_le_half_pow 6 le_rfl
  have ht3 : Real.exp (-Real.pi * ((4 : ℕ) : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ 12 := by
    refine Real.exp_le_half_pow 12 ?_
    push_cast
    linarith [Real.pi_gt_three]
  unfold sampleDOneDimErr
  norm_num at ht1 ht3 ⊢
  have hle :
      2 * ((223 / 224 : ℝ) ^ 1344 + 7 / 256 + 33 / 31 * (2 * Real.exp (-(Real.pi * 16)))) +
        128 / 1089 ≤
      2 * (1 / 64 + 7 / 256 + 33 / 31 * (2 * (1 / 4096))) + 128 / 1089 := by
    gcongr
  exact hle.trans_lt (by norm_num)

/-- Non-vacuous 1-D scaled lattice test: `B = !![2]`, `c = [-3 / 5]`, `sSq = 36`, `κ = 3`,
error `≤ 1 / 8 < 1 / 4`. -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let inp := SampleDInput.ofPrecision (RowTable.ofMatrix mat1) [-3 / 5] 36 3
      let cVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      CloseTo
        ((ProbComp.eval (sampleDComp inp)).map fun z =>
          (⟨∑ j : Fin 1, z.getD j.val 0 • intCol mat1 j,
            Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice mat1))
        (ZLattice.discreteGaussian (intLattice mat1)
          (Real.sqrt ((36 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
        (ENNReal.ofReal δ) := by
  refine ⟨(1 / 2 : ℝ) ^ 3, by norm_num, ?_⟩
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin 1 => WithLp.toLp 2 fun r : Fin 1 => (mat1 r j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice mat1))
  exact closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix mat1) [-3 / 5] 36 3 mat1
    rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt mat1 r.isLt c.isLt) li_mat1 (by norm_num)
    fun j => by
      change Real.sqrt ((3 + Nat.clog 2 2 + 5 : ℕ) : ℝ) ≤
        Real.sqrt ((36 : ℚ) : ℝ) / ‖gramSchmidt ℝ (intCol mat1) j‖
      rw [norm_gs_mat1 j, show Nat.clog 2 2 = 1 by decide]
      rw [show (3 + 1 + 5 : ℕ) = 9 by decide, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), show ((36 : ℚ) : ℝ) = 6 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num

/-- Non-vacuous 2-D skewed non-orthogonal lattice test: `B = !![1, 2; 0, 1]`,
`c = [-1 / 3, 5 / 4]`, irrational width `√10`, `κ = 3`, error `≤ 1 / 8 < 1 / 4`. -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let inp := SampleDInput.ofPrecision (RowTable.ofMatrix mat2) [-1 / 3, 5 / 4] 10 3
      let cVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      CloseTo
        ((ProbComp.eval (sampleDComp inp)).map fun z =>
          (⟨∑ j : Fin 2, z.getD j.val 0 • intCol mat2 j,
            Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice mat2))
        (ZLattice.discreteGaussian (intLattice mat2)
          (Real.sqrt ((10 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
        (ENNReal.ofReal δ) := by
  refine ⟨(1 / 2 : ℝ) ^ 3, by norm_num, ?_⟩
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin 2 => WithLp.toLp 2 fun r : Fin 2 => (mat2 r j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice mat2))
  exact closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix mat2) [-1 / 3, 5 / 4] 10 3 mat2
    rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt mat2 r.isLt c.isLt) li_mat2 (by norm_num)
    fun j => by
      change Real.sqrt ((3 + Nat.clog 2 3 + 5 : ℕ) : ℝ) ≤
        Real.sqrt ((10 : ℚ) : ℝ) / ‖gramSchmidt ℝ (intCol mat2) j‖
      rw [norm_gs_mat2 j, div_one, show Nat.clog 2 3 = 2 by decide]
      norm_num

private theorem mat2_smoothing_le :
    ∀ j : Fin 2, ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 5) ≤
      Real.sqrt ((9 : ℚ) : ℝ) / ‖gramSchmidt ℝ (intCol mat2) j‖ := fun j =>
  (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 5).trans <| by
    rw [norm_gs_mat2 j, div_one]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- Direct `closeTo_eval_sampleDComp_sampleD` bridge check on `mat2` (no `DiscreteTopology`
required) with total error `< 1 / 4` against `Cslib.Algorithms.LatticeReduction.sampleD`. -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let inp : SampleDInput := ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩
      let cVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      CloseTo
        ((ProbComp.eval (sampleDComp inp)).map fun z =>
          (⟨∑ j : Fin 2, z.getD j.val 0 • intCol mat2 j,
            Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
            Submodule.span ℤ (Set.range (intCol mat2))))
        (sampleD (intCol mat2) li_mat2
          (Real.sqrt ((9 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
        (ENNReal.ofReal δ) := by
  refine ⟨(2 : ℝ) * sampleDOneDimErr 4 11 1344 ((1 / 2 : ℝ) ^ 5), ?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ 1 - ((1 - (1 / 2 : ℝ) ^ 5) / (1 + (1 / 2 : ℝ) ^ 5)) ^ 2 := by norm_num
    linarith [mat2_err_lt_quarter]
  · refine closeTo_eval_sampleDComp_sampleD
      ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩ mat2 rfl rfl
      (fun r c => RowTable.entry_ofMatrix_of_lt mat2 r.isLt c.isLt) li_mat2 (by norm_num)
      (fun j => by
        change (1 : ℝ) ≤ Real.sqrt ((9 : ℚ) : ℝ) / ‖gramSchmidt ℝ (intCol mat2) j‖
        rw [norm_gs_mat2 j, div_one]
        exact Real.one_le_sqrt.mpr (by norm_num))
      (by positivity) (by norm_num) mat2_smoothing_le (by decide)

/-- Direct `closeTo_eval_sampleDComp_intLattice` check on `mat2` with explicit `det ≠ 0`,
`ε = (1 / 2) ^ 5`, `tail = 4`, `prec = 11`, `maxTrials = 1344`, total error `< 1 / 4`. -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let inp : SampleDInput := ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩
      let cVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      CloseTo
        ((ProbComp.eval (sampleDComp inp)).map fun z =>
          (⟨∑ j : Fin 2, z.getD j.val 0 • intCol mat2 j,
            Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice mat2))
        (ZLattice.discreteGaussian (intLattice mat2)
          (Real.sqrt ((9 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
        (ENNReal.ofReal δ) := by
  refine ⟨_, mat2_err_lt_quarter, ?_⟩
  refine closeTo_eval_sampleDComp_intLattice
    ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩ mat2 rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt mat2 r.isLt c.isLt) (by decide) (by norm_num)
    (fun j => by
      rw [norm_gs_mat2 j, div_one]
      exact Real.one_le_sqrt.mpr (by norm_num))
    (by positivity) (by norm_num) mat2_smoothing_le (by decide)

/-- Direct `closeTo_eval_sampleDComp_basis` check on `intLattice mat2` via `Module.Basis.span`
(without supplying `hli` or `ht`). -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let b : Module.Basis (Fin 2) ℤ (intLattice mat2) :=
        Module.Basis.span (li_mat2.restrict_scalars' ℤ)
      let inp : SampleDInput := ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩
      let cVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      CloseTo
        ((ProbComp.eval (sampleDComp inp)).map fun z => ∑ j : Fin 2, z.getD j.val 0 • b j)
        (ZLattice.discreteGaussian (intLattice mat2)
          (Real.sqrt ((9 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
        (ENNReal.ofReal δ) := by
  let b : Module.Basis (Fin 2) ℤ (intLattice mat2) :=
    Module.Basis.span (li_mat2.restrict_scalars' ℤ)
  refine ⟨_, mat2_err_lt_quarter, ?_⟩
  refine closeTo_eval_sampleDComp_basis
    ⟨RowTable.ofMatrix mat2, [-1 / 3, 5 / 4], 9, 4, 11, 1344⟩ mat2 (intLattice mat2) b
    (fun j => congrArg Subtype.val (Module.Basis.span_apply (li_mat2.restrict_scalars' ℤ) j))
    rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt mat2 r.isLt c.isLt) (by norm_num)
    (fun j => by
      change (1 : ℝ) ≤ Real.sqrt ((9 : ℚ) : ℝ) / ‖gramSchmidt ℝ (intCol mat2) j‖
      rw [norm_gs_mat2 j, div_one]
      exact Real.one_le_sqrt.mpr (by norm_num))
    (by positivity) (by norm_num) mat2_smoothing_le (by decide)

/-- Rectangular `3 × 2` full-column-rank lattice check via
`closeTo_eval_sampleDComp_ofPrecision`. -/
example :
    ∃ δ : ℝ, δ < 1 / 4 ∧
      let cols : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 fun r => (mat32 r j : ℝ)
      let inp := SampleDInput.ofPrecision (RowTable.ofMatrix mat32) [1 / 2, -1 / 4, 7] 90 3
      let cVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
      ∃ (hli : LinearIndependent ℝ cols),
        letI : DiscreteTopology (Submodule.span ℤ (Set.range cols)) :=
          ZLattice.discreteTopology_span_int hli
        CloseTo
          ((ProbComp.eval (sampleDComp inp)).map fun z =>
            (⟨∑ j : Fin 2, z.getD j.val 0 • cols j,
              Submodule.sum_mem _ fun j _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
              Submodule.span ℤ (Set.range cols)))
          (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range cols))
            (Real.sqrt ((90 : ℚ) : ℝ)) (Real.sqrt_pos.mpr (by norm_num)) cVec)
          (ENNReal.ofReal δ) := by
  let cols : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 fun r => (mat32 r j : ℝ)
  have hli : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hg
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      cols, mat32, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero, smul_eq_mul] at h0 h1
    intro j
    fin_cases j
    · exact show g 0 = 0 by linarith
    · exact show g 1 = 0 by linarith
  refine ⟨(1 / 2 : ℝ) ^ 3, by norm_num, hli, ?_⟩
  have : DiscreteTopology (Submodule.span ℤ (Set.range cols)) :=
    ZLattice.discreteTopology_span_int hli
  have hgs : ∀ j : Fin 2, ‖gramSchmidt ℝ cols j‖ ≤ 3 := by
    intro j
    refine (norm_gramSchmidt_le ℝ cols j).trans ?_
    rw [EuclideanSpace.norm_eq]
    fin_cases j
    · simp [cols, mat32, Fin.sum_univ_three]
    · simp only [cols, mat32, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        Fin.isValue]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix mat32) [1 / 2, -1 / 4, 7] 90 3
    mat32 rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt mat32 r.isLt c.isLt) hli (by norm_num)
    fun j => ?_
  have hpos : 0 < ‖gramSchmidt ℝ cols j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
  rw [show Nat.clog 2 3 = 2 by decide, show (3 + 2 + 5 : ℕ) = 10 by decide]
  calc Real.sqrt ((10 : ℕ) : ℝ) = Real.sqrt ((90 : ℚ) : ℝ) / 3 := by
          rw [eq_div_iff (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.sqrt_mul (by norm_num)]
          norm_num
    _ ≤ Real.sqrt ((90 : ℚ) : ℝ) / ‖gramSchmidt ℝ cols j‖ :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos (hgs j)

/-- Degenerate `n = 0` columns: `sampleDComp` deterministically returns `[]`. -/
example (c : List ℚ) (sSq : ℚ) (t p mt : ℕ) :
    ProbComp.eval (sampleDComp ⟨⟨2, 0, [[], []]⟩, c, sSq, t, p, mt⟩) = PMF.pure [] := by
  ext z
  by_cases hz : z = []
  · subst hz
    have hsum := PMF.tsum_coe (ProbComp.eval (sampleDComp ⟨⟨2, 0, [[], []]⟩, c, sSq, t, p, mt⟩))
    rw [tsum_eq_single []] at hsum
    · simpa using hsum
    · intro w hw
      by_contra hne
      exact hw (List.eq_nil_of_length_eq_zero (length_eq_of_mem_support_sampleDComp _ hne))
  · rw [PMF.pure_apply_of_ne _ _ hz]
    by_contra hne
    exact hz (List.eq_nil_of_length_eq_zero (length_eq_of_mem_support_sampleDComp _ hne))

/-- Degenerate `sSq = 0` and `sSq = -3 / 2`: deterministic zero output of length `2`. -/
example :
    ProbComp.eval (sampleDComp ⟨RowTable.ofMatrix mat2, [1 / 2, -1], 0, 2, 10, 100⟩) =
        PMF.pure [0, 0] ∧
      ProbComp.eval (sampleDComp ⟨RowTable.ofMatrix mat2, [1 / 2, -1], -3 / 2, 2, 10, 100⟩) =
        PMF.pure [0, 0] :=
  ⟨eval_sampleDComp_of_sSq_le_zero _ le_rfl, eval_sampleDComp_of_sSq_le_zero _ (by norm_num)⟩

/-- Degenerate rank-deficient basis `matSing = !![1, 2; 0, 0]`: every supported output has length
`2` and coordinate `1` equal to `0`. -/
example (z : List ℤ)
    (hz : z ∈ (ProbComp.eval
      (sampleDComp ⟨RowTable.ofMatrix matSing, [1 / 2, 3 / 4], 9, 2, 10, 100⟩)).support) :
    z.length = 2 ∧ z.getD 1 0 = 0 := by
  refine ⟨length_eq_of_mem_support_sampleDComp _ hz, ?_⟩
  refine getD_eq_zero_of_mem_support_sampleDComp_of_mem_span _ matSing rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt matSing r.isLt c.isLt) (j := 1) ?_ hz
  have heq : (WithLp.toLp 2 fun r : Fin 2 => (matSing r 1 : ℝ)) =
      (2 : ℝ) • WithLp.toLp 2 fun r : Fin 2 => (matSing r 0 : ℝ) := by
    ext r
    fin_cases r <;> simp [matSing]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)

/-- Concrete `IsPPTOn` composition: `sampleDComp` composed with `SampleDInput.ofPrecision` on
`mat2` with varying unary precision parameter `κ` is strict PPT. -/
example :
    IsPPTOn Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin)
      (fun κ => sampleDComp
        (SampleDInput.ofPrecision (RowTable.ofMatrix mat2) [-1 / 3, 5 / 4] 10 κ)) :=
  isPPTOn_sampleDComp.preprocess <|
    SampleDInput.computableInPolyTime_ofPrecision
      (.const _) (.const _) (.const _) .id'

end CslibFrontierTests.Crypto.SampleDPolyTime

end SampleDPolyTimeSection

/-! ## Computational/Lattice/RegevStepParams -/

section RegevStepParamsSection

namespace CslibFrontierTests.Crypto.RegevStepParams

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open InnerProductSpace ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped ENNReal _root_.Matrix
open scoped RegevScheduleInput RegevStepInput RegevStepParams

/-- External `module` usability client: composing `RegevScheduleInput.stepInput` and unexposed
`regevStepParams` produces a polynomial-time `AffineShiftInstance` and `GaussianStatePrepInstance`
pair using only the exported `module` interface. -/
example :
    ComputableInPolyTime
      (fun q : RegevScheduleInput × ℕ =>
        let p := regevStepParams (q.1.stepInput q.2 8)
        ((⟨p.bitWidth, (p.gridScale : ℤ), q.1.basisB⟩ : AffineShiftInstance), p.prepZ))
      (encProd RegevScheduleInput.enc encUnary)
      (encProd encAffineShiftInstance encGaussianStatePrepInstance) := by
  have hsched := fst RegevScheduleInput.enc encUnary
  have hk := snd RegevScheduleInput.enc encUnary
  have hp := computableInPolyTime_regevStepParams.comp
    (RegevScheduleInput.computableInPolyTime_stepInput hsched hk (const 8))
  exact (encAffineShiftInstance_mk_polyTime
    (RegevStepParams.enc_bitWidth_polyTime hp)
    (intBin_natCast.comp (RegevStepParams.enc_gridScale_polyTime hp))
    (RegevScheduleInput.enc_basisB_polyTime hsched)).prod
    (RegevStepParams.enc_prepZ_polyTime hp)

/-- External `module` usability client: `RegevScheduleInput.sampleD_width_le_sqrt_widthSq_zero`
directly discharges `closeTo_eval_sampleDComp_ofPrecision` from `SampleDPolyTime` on a skewed
negative-determinant 2-D lattice, and `regevStepParams` specs remain usable without `import all`. -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]
    let sched : RegevScheduleInput := ⟨RowTable.ofMatrix B, 6, 1 / 4, 2880, 20⟩
    let p := regevStepParams (sched.stepInput 0 8)
    p.invEps = 32 ∧ 1 ≤ p.bitWidth ∧ 0 < p.delta ∧ p.delta ≤ 1 / 4 ∧
      CloseTo
        ((ProbComp.eval (sampleDComp
          (SampleDInput.ofPrecision (RowTable.ofMatrix B) [0, 0] (sched.widthSq 0) 20))).map
          fun z => (⟨∑ j : Fin 2, z.getD j.val 0 • intCol B j,
            Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice B))
        (discreteGaussian (intLattice B) √(sched.widthSq 0 : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr
            (sched.widthSq_pos (by decide) (by decide) (by norm_num [sched])
              (by norm_num [sched]) 0)))
          (WithLp.toLp 2 fun r : Fin 2 => (([0, 0] : List ℚ).getD r.val 0 : ℝ)))
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ 20)) := by
  intro B sched p
  have hB : B.det ≠ 0 := by decide
  have hδ := regevStepParams_delta_bounds (sched.stepInput 0 8)
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin 2 => WithLp.toLp 2 fun r : Fin 2 => (B r j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice B))
  refine ⟨by simp [p, RegevScheduleInput.stepInput], regevStepParams_bitWidth_pos _, hδ.1, hδ.2, ?_⟩
  exact closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix B) [0, 0]
    (sched.widthSq 0) 20 B rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt B r.isLt c.isLt)
    ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
    (sched.widthSq_pos (by decide) (by decide) (by norm_num [sched]) (by norm_num [sched]) 0)
    (sched.sampleD_width_le_sqrt_widthSq_zero rfl hB (by decide)
      (by norm_num [sched]) (by norm_num [sched]))

end CslibFrontierTests.Crypto.RegevStepParams

end RegevStepParamsSection
