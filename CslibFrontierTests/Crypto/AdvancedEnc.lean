/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
public import CslibFrontier.Crypto.Computational.AdvancedEnc.BroadcastAndWitness
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.EvalHom

/-! # Tests for Functional Encryption, IPFE, KP/CP-ABE, Broadcast & Witness Encryption

Provides the `assumptions.md`-linked non-vacuity tests (`test_not_feSelectiveSimSecure_cleartext`,
`test_feSelectiveSimSecure_constWordFE`, `test_not_extractable_cleartextWE`), concrete parameter
instantiations (`ipfeConcreteSlack_lt_one` at `n = 3`, `ZMod 7` CP-ABE 2-key collusion attack,
BGW punctured-key clamping, `witnessHolder_advantage_eq_one` at `x = 4, w = 2`), positive and
negative `ipfeDecryptWord` subgroup-membership and vector-length regressions on
`schnorrDecodableGroups` and arbitrary `DecodablePrimeOrderGroupFamily`, and a closed concrete
`ZMod 3` witness exercising BGG+14 homomorphic matrix, ciphertext, error, and simulation-trapdoor
evaluation (`evalPk`, `evalCt`, `evalErr`, `evalSim`, `evalPkExec`, `evalCtExec`,
`evalSimExec`). -/

public section

namespace CslibFrontierTests.Crypto.AdvancedEnc

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AdvancedEnc Turing.MultiTapeTM
open scoped NNReal PrimeOrderGroupFamily

/-! ### `assumptions.md`-linked non-vacuity tests -/

/-- Check `not_feSelectiveSimSecure_cleartext` (negative attack on `FESelectiveSimSecure`). -/
theorem test_not_feSelectiveSimSecure_cleartext :
    ¬ FESelectiveSimSecure encBool cleartextBoolWordFE boolConstNullFunctionality :=
  not_feSelectiveSimSecure_cleartext

/-- Check positive non-vacuity (`= 0 < 1`) of `FESelectiveSimSecure`. -/
theorem test_feSelectiveSimSecure_constWordFE :
    FESelectiveSimSecure encBool (constWordFE (Msg := Bool) (Out := Bool))
        boolConstNullFunctionality :=
  feSelectiveSimSecure_constWordFE encBool boolConstNullFunctionality

/-- Check Witness Encryption non-vacuity (`not_extractable_cleartextWE`) for `assumptions.md`. -/
theorem test_not_extractable_cleartextWE :
    ¬ WitnessEnc.Extractable EvenWitness encNat encNat encBool encBool
        (fun _ _ _ => true) (fun _ => cleartextWE) :=
  not_extractable_cleartextWE

/-! ### Concrete parameter instantiations -/

example : (6 : ℝ≥0) / (2 : ℝ≥0) ^ 3 < 1 :=
  ipfeConcreteSlack_lt_one (by norm_num)

/-- Concrete `ZMod 7` instance of the honest-correct CP-ABE 2-key collusion attack (`adv = 1`). -/
theorem test_naiveSplitCPABE_zmod7_collusion :
    (naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).Correct AccessPolicy.eval ∧
      CPABE.admissible AccessPolicy.eval [[false], [true]] conjPolicy = true ∧
      Experiment.advantage
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) false)
        ((naiveSplitCPABE (G := ZMod 7) 7 (1 : ZMod 7)).indCpaExperiment AccessPolicy.eval
          (naiveSplitCPABECollusionAdversary 7 (1 : ZMod 7)) true) = 1 :=
  ⟨naiveSplitCPABE_correct 7 (1 : ZMod 7),
    naiveSplitCPABE_collusionAdversary_admissible,
    naiveSplitCPABE_collusionAttack_advantage 7 (1 : ZMod 7) (by decide)⟩

/-- Check BGW punctured-range clamping on `ZMod 7` (zeroes out exponents `> 2 * n` and `0`). -/
example (α : ZMod 7) :
    bgwPuncturedPk₁ (1 : ZMod 7) α 2 9 (by omega) = 0 ∧
      bgwPuncturedPk₁ (1 : ZMod 7) α 2 0 (by omega) = 0 :=
  ⟨bgwPuncturedPk₁_eq_zero_of_gt (1 : ZMod 7) α 2 (by omega) (by omega),
    bgwPuncturedPk₁_zero (1 : ZMod 7) α 2 (by omega)⟩

/-- Check universal YES-instance witness-holder attack at `x = 4, w = 2` (`adv = 1`). -/
example :
    Experiment.advantage
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) false)
      (weSoundnessExperiment (classicalIdealWE (M := Bool) EvenWitness) (fun _ _ => true) 4
        (witnessHolderAdversary (classicalIdealWE (M := Bool) EvenWitness) 2 false true) true) =
      1 :=
  witnessHolder_advantage_eq_one (classicalIdealWE_correct EvenWitness) (x := 4) (w := 2) rfl rfl
    (by decide)

end CslibFrontierTests.Crypto.AdvancedEnc

end

namespace CslibFrontierTests.Crypto.AdvancedEnc

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AdvancedEnc Turing.MultiTapeTM
open scoped PrimeOrderGroupFamily

/-! ### IPFE `ipfeDecryptWord` subgroup-membership and length-validation regressions -/

private noncomputable def schnorrDesc31 : schnorrGroups.Desc where
  modulus := 31
  order := 5
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

-- Positive IPFE regression: honest `d31` decryption (non-identity `⟨[2, 1], [1, 2]⟩ = 4` giving
-- `2^4 = 16` and identity `⟨[2, 1], [2, 1]⟩ = 0` giving `1`), `FE.Correct`, and polytime
-- decryption on `schnorrDecodableGroups`.
example :
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31
        (ipfeKeyGen schnorrGroups schnorrDesc31 ⟨2, [3, 4]⟩ [2, 1])
        (ipfeEncryptWith schnorrGroups (ipfeMpkOf schnorrGroups schnorrDesc31 2 [3, 4]) [1, 2] 2) =
      some (16 : ℕ).bits ∧
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31
        (ipfeKeyGen schnorrGroups schnorrDesc31 ⟨2, [3, 4]⟩ [2, 1])
        (ipfeEncryptWith schnorrGroups (ipfeMpkOf schnorrGroups schnorrDesc31 2 [3, 4]) [2, 1] 2) =
      some (schnorrGroups.encode schnorrDesc31 0) ∧
    (ipfeFE schnorrDecodableGroups schnorrDesc31 2 3).Correct
      (ipfeFunctionality schnorrGroups schnorrDesc31 2) ∧
    ComputableInPolyTime
      (fun p : schnorrDecodableGroups.Desc × IPFESk × IPFECiphertext =>
        ipfeDecryptWord schnorrDecodableGroups p.1 p.2.1 p.2.2)
      (encProd schnorrDecodableGroups.encDesc (encProd encIPFESk encIPFECiphertext))
      (encSilentOption encBits) := by
  have h16 : schnorrGroups.encode schnorrDesc31
      ((PrimeOrderGroupFamily.dotProductNat (schnorrGroups.order schnorrDesc31) [2, 1] [1, 2] :
        ZMod (schnorrGroups.order schnorrDesc31)) • schnorrGroups.generator schnorrDesc31) =
      (16 : ℕ).bits := by
    have hdot : PrimeOrderGroupFamily.dotProductNat (schnorrGroups.order schnorrDesc31)
        [2, 1] [1, 2] = 4 := by decide
    have hg : schnorrGroups.encode schnorrDesc31 (schnorrGroups.generator schnorrDesc31) =
        (2 : ℕ).bits := SchnorrGroup.encode_generator schnorrDesc31
    rw [hdot, ← schnorrGroups.smul_encode schnorrDesc31 4 (schnorrGroups.generator schnorrDesc31),
      hg]
    decide
  have h0 : schnorrGroups.encode schnorrDesc31
      ((PrimeOrderGroupFamily.dotProductNat (schnorrGroups.order schnorrDesc31) [2, 1] [2, 1] :
        ZMod (schnorrGroups.order schnorrDesc31)) • schnorrGroups.generator schnorrDesc31) =
      schnorrGroups.encode schnorrDesc31 0 := by
    have hdot : (PrimeOrderGroupFamily.dotProductNat (schnorrGroups.order schnorrDesc31)
        [2, 1] [2, 1] : ZMod (schnorrGroups.order schnorrDesc31)) = 0 := by decide
    rw [hdot, zero_smul]
  refine ⟨?_, ?_, ipfeFE_correct schnorrDecodableGroups schnorrDesc31 2 3,
    computableInPolyTime_ipfeDecryptWord schnorrDecodableGroups (by fun_prop) (by fun_prop)
      (by fun_prop)⟩
  · exact (ipfeDecryptWord_ipfeEncryptWith schnorrDecodableGroups schnorrDesc31
      (ℓ := 2) (s := [3, 4]) (x := [1, 2]) (y := [2, 1]) rfl rfl rfl 2).trans (congrArg some h16)
  · exact (ipfeDecryptWord_ipfeEncryptWith schnorrDecodableGroups schnorrDesc31
      (ℓ := 2) (s := [3, 4]) (x := [2, 1]) (y := [2, 1]) rfl rfl rfl 2).trans (congrArg some h0)

-- Negative IPFE regression (Schnorr `d31` order-3 `c0Word` twist, order-2 `cWords` twist at first
-- or second coordinate, and universal Schnorr zero-residue `c0Word = []` bypass): every malformed
-- twist or zero-residue ciphertext is rejected with `none` regardless of secret key scalars.
example (sk : IPFESk) (y₀ y₁ s : ℕ) (d : schnorrGroups.Desc)
    (cWords : List (List Bool)) :
    schnorrDecodableGroups.isElem (schnorrDesc31, (5 : ℕ).bits) = false ∧
    schnorrDecodableGroups.isElem (schnorrDesc31, (30 : ℕ).bits) = false ∧
    schnorrDecodableGroups.isElem (d, []) = false ∧
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31 sk ⟨(5 : ℕ).bits, []⟩ = none ∧
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31 sk
      ⟨(5 : ℕ).bits, List.replicate sk.vec.length (schnorrGroups.encode schnorrDesc31 0)⟩ = none ∧
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31 ⟨[y₀], s⟩
      ⟨schnorrGroups.encode schnorrDesc31 0, [(30 : ℕ).bits]⟩ = none ∧
    ipfeDecryptWord schnorrDecodableGroups schnorrDesc31 ⟨[y₀, y₁], s⟩
      ⟨schnorrGroups.encode schnorrDesc31 0,
        [schnorrGroups.encode schnorrDesc31 0, (30 : ℕ).bits]⟩ = none ∧
    ipfeDecryptWord schnorrDecodableGroups d sk ⟨[], cWords⟩ = none := by
  have h5 : schnorrDecodableGroups.isElem (schnorrDesc31, (5 : ℕ).bits) = false := by
    rw [schnorrDecodableGroups_isElem]; decide
  have h30 : schnorrDecodableGroups.isElem (schnorrDesc31, (30 : ℕ).bits) = false := by
    rw [schnorrDecodableGroups_isElem]; decide
  have hnil : schnorrDecodableGroups.isElem (d, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  refine ⟨h5, h30, hnil, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ipfeDecryptWord, h5, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [ipfeDecryptWord, h5, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [ipfeDecryptWord, List.all_cons, h30, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [ipfeDecryptWord, List.all_cons, h30, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [ipfeDecryptWord, hnil, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

-- Universal negative IPFE regression across every `DecodablePrimeOrderGroupFamily`: trailing extra
-- coordinates (`ct.cWords ++ extra` with `extra ≠ []`), missing coordinates (`cWords.length <
-- sk.vec.length`), and non-subgroup words are rejected with `none`, and every accepted output
-- satisfies exact length equality and subgroup membership (`ipfeDecryptWord_eq_some_iff`).
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (sk : IPFESk) (ct : IPFECiphertext)
    (extra : List (List Bool)) (hextra : extra ≠ []) (hlen : sk.vec.length ≤ ct.cWords.length)
    (ctShort : IPFECiphertext) (hshort : ctShort.cWords.length < sk.vec.length) (out : List Bool) :
    (⟨ct.c0Word, ct.cWords ++ extra⟩ : IPFECiphertext) ≠ ct ∧
    ipfeDecryptWord F d sk ⟨ct.c0Word, ct.cWords ++ extra⟩ = none ∧
    ipfeDecryptWord F d sk ctShort = none ∧
    (ipfeDecryptWord F d sk ct = some out →
      ct.cWords.length = sk.vec.length ∧
      F.isElem (d, ct.c0Word) = true ∧
      (∀ w ∈ ct.cWords, F.isElem (d, w) = true) ∧
      F.isElem (d, out) = true) := by
  have hpos : 0 < extra.length := List.length_pos_iff.mpr hextra
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hl := congrArg (fun c : IPFECiphertext => c.cWords.length) h
    simp only [List.length_append] at hl
    omega
  · have hne : ((ct.cWords ++ extra).length == sk.vec.length) = false := by
      simp only [List.length_append, beq_eq_false_iff_ne]
      omega
    simp only [ipfeDecryptWord, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hne : (ctShort.cWords.length == sk.vec.length) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    simp only [ipfeDecryptWord, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro hsome
    obtain ⟨heq, c0, cs, hc0, hcs, rfl⟩ := (ipfeDecryptWord_eq_some_iff F d sk ct out).mp hsome
    refine ⟨heq, hc0 ▸ F.isElem_encode d c0, ?_, F.isElem_encode d _⟩
    intro w hw
    rw [hcs, List.mem_map] at hw
    rcases hw with ⟨c, _, rfl⟩
    exact F.isElem_encode d c

section BGG14

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra
open Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.AdvancedEnc.BGG14
open scoped _root_.Matrix

/-! ### Closed concrete BGG+14 homomorphic evaluation witness (`q = 3, n = 1, w = 2, mA = 2`) -/

private def depth2Circuit : Circuit Boolean.signature 3 1 where
  size := 3
  program := (Program.empty : Program Boolean.signature 3 0)
    |>.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩
    |>.gate ⟨Boolean.Op.not, ![Wire.input 2]⟩
    |>.gate ⟨Boolean.Op.or, ![Wire.gate 0, Wire.gate 1]⟩
  outputs := fun _ => Wire.gate 2

private def notCircuit : Circuit Boolean.signature 1 1 where
  size := 1
  program := (Program.empty : Program Boolean.signature 1 0)
    |>.gate ⟨Boolean.Op.not, ![Wire.input 0]⟩
  outputs := fun _ => Wire.gate 0

private def bggA : _root_.Matrix (Fin 1) (Fin 2) (ZMod 3) := !![2, 1]

private def bggR : Fin 3 → _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; -1, 1], !![0, 1; 1, -1], !![-1, 1; 0, 1]]

private def bggB : Fin 3 → _root_.Matrix (Fin 1) (Fin 2) (ZMod 3) :=
  ![!![0, 2], !![1, 1], !![0, 1]]

private def bggS : Fin 1 → ZMod 3 := ![2]

private def bggE : Fin 3 → Fin 2 → ℤ := ![![1, -1], ![-2, 1], ![1, -2]]

private def bggC : Fin 3 → Fin 2 → ZMod 3 := ![![0, 1], ![2, 1], ![0, 1]]

-- Closed concrete BGG+14 homomorphic evaluation witness over `ZMod 3` (`n = 1, w = 2, mA = 2`)
-- discharging `hB`, `hR`, `hc`, and `he` on literal matrices/vectors and checking concrete
-- `evalPk`/`evalSim`/`evalCt`/`evalErr` values, growth bounds, and executable decoding bridges.
example :
    depth2Circuit.depth = 2 ∧
      depth2Circuit.eval Boolean.interpretation ![true, false, true] 0 = false ∧
      depth2Circuit.eval Boolean.interpretation ![true, true, true] 0 = true ∧
      notCircuit.eval Boolean.interpretation ![false] 0 = true ∧
      notCircuit.eval Boolean.interpretation ![true] 0 = false ∧
      flatGadget 1 3 2 * (flatDecomp 3 2 bggA).map (Int.cast : ℤ → ZMod 3) = bggA ∧
      evalPk 3 2 bggB depth2Circuit = !![2, 0] ∧
      evalSim 3 2 bggB depth2Circuit ![true, false, true] bggR = !![1, 0; 0, -3] ∧
      evalPk 3 2 bggB depth2Circuit =
        bggA * (evalSim 3 2 bggB depth2Circuit ![true, false, true] bggR).map
          (Int.cast : ℤ → ZMod 3) ∧
      (∀ r j, (evalSim 3 2 bggB depth2Circuit ![true, false, true] bggR r j).natAbs ≤ 9) ∧
      evalCt 3 2 bggB depth2Circuit ![true, true, true] bggC = ![0, 1] ∧
      evalErr 3 2 bggB depth2Circuit ![true, true, true] bggE = ![0, 3] ∧
      evalCt 3 2 bggB depth2Circuit ![true, true, true] bggC =
        bggS ᵥ* (evalPk 3 2 bggB depth2Circuit + flatGadget 1 3 2) +
          (fun j => (evalErr 3 2 bggB depth2Circuit ![true, true, true] bggE j : ZMod 3)) ∧
      (∀ j, (evalErr 3 2 bggB depth2Circuit ![true, true, true] bggE j).natAbs ≤ 18) ∧
      decodeModMatrix 3 (evalPkExec ⟨3, 1, 2, List.ofFn fun i => encodeModMatrix (bggB i),
          ⟨3, depth2Circuit⟩⟩) = evalPk 3 2 bggB depth2Circuit ∧
      decodeModVec 3 (evalCtExec ⟨3, 1, 2, List.ofFn fun i => encodeModMatrix (bggB i),
          List.ofFn ![true, true, true], List.ofFn fun i => encodeModVec (bggC i),
          ⟨3, depth2Circuit⟩⟩) = evalCt 3 2 bggB depth2Circuit ![true, true, true] bggC ∧
      decodeIntMatrix (evalSimExec ⟨3, 1, 2, 2, List.ofFn fun i => encodeModMatrix (bggB i),
          List.ofFn ![true, false, true], List.ofFn fun i => RowTable.ofMatrix (bggR i),
          ⟨3, depth2Circuit⟩⟩) = evalSim 3 2 bggB depth2Circuit ![true, false, true] bggR := by
  have hd : depth2Circuit.depth = 2 := by decide
  have hf : depth2Circuit.eval Boolean.interpretation ![true, false, true] 0 = false := by decide
  have ht : depth2Circuit.eval Boolean.interpretation ![true, true, true] 0 = true := by decide
  have hB : ∀ i, bggB i = bggA * (bggR i).map (Int.cast : ℤ → ZMod 3) -
      if (![true, false, true] : Fin 3 → Bool) i then flatGadget 1 3 2 else 0 := by
    decide
  have hR : ∀ i r j, (bggR i r j).natAbs ≤ 1 := by decide
  have hc : ∀ i, bggC i = bggS ᵥ* (bggB i +
      if (![true, true, true] : Fin 3 → Bool) i then flatGadget 1 3 2 else 0) +
      fun j => (bggE i j : ZMod 3) := by
    decide
  have he : ∀ i j, (bggE i j).natAbs ≤ 2 := by decide
  have hpk := evalPk_eq_evalSim (by omega : 1 ≤ 3) (by norm_num : 3 ≤ 2 ^ 2) bggA bggB
    depth2Circuit ![true, false, true] bggR hB
  rw [hf] at hpk
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hpk
  have hct := evalCt_eq_evalErr (by omega : 1 ≤ 3) (by norm_num : 3 ≤ 2 ^ 2) bggS bggB
    depth2Circuit ![true, true, true] bggC bggE hc
  rw [ht] at hct
  simp only [↓reduceIte] at hct
  refine ⟨hd, hf, ht, by decide, by decide,
    flatGadget_mul_flatDecomp (by omega : 1 ≤ 3) (by norm_num : 3 ≤ 2 ^ 2) bggA,
    by decide, by decide, hpk, fun r j => ?_, by decide, by decide, hct, fun j => ?_,
    decodeModMatrix_evalPkExec (ℓ := 3) (n := 1) (q := 3) (w := 2) (by omega) bggB depth2Circuit,
    decodeModVec_evalCtExec (ℓ := 3) (n := 1) (q := 3) (w := 2) (by omega) bggB depth2Circuit
      ![true, true, true] bggC,
    decodeIntMatrix_evalSimExec (ℓ := 3) (mA := 2) (n := 1) (q := 3) (w := 2) (by omega) bggB
      depth2Circuit ![true, false, true] bggR⟩
  · have hle := natAbs_evalSim_le bggB depth2Circuit ![true, false, true] bggR hR r j
    rw [hd] at hle
    exact hle.trans (by norm_num)
  · have hle := natAbs_evalErr_le bggB depth2Circuit ![true, true, true] bggE he j
    rw [hd] at hle
    exact hle.trans (by norm_num)

end BGG14

end CslibFrontierTests.Crypto.AdvancedEnc
