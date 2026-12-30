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
import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Security
import CslibFrontier.Languages.Probabilistic.CenteredBinomial.Split
import CslibFrontier.Probability.PMF.BlockFold
import Mathlib.NumberTheory.LucasPrimality

/-! # Tests for Functional Encryption, IPFE, KP/CP-ABE, Broadcast & Witness Encryption

Provides the `assumptions.md`-linked non-vacuity tests (`test_not_feSelectiveSimSecure_cleartext`,
`test_feSelectiveSimSecure_constWordFE`, `test_not_extractable_cleartextWE`), concrete parameter
instantiations (`ipfeConcreteSlack_lt_one` at `n = 3`, `ZMod 7` CP-ABE 2-key collusion attack,
BGW punctured-key clamping, `witnessHolder_advantage_eq_one` at `x = 4, w = 2`), positive and
negative `ipfeDecryptWord` subgroup-membership and vector-length regressions on
`schnorrDecodableGroups` and arbitrary `DecodablePrimeOrderGroupFamily`, and a closed concrete
`ZMod 3` witness exercising BGG+14 homomorphic matrix, ciphertext, error, and simulation-trapdoor
evaluation (`evalPk`, `evalCt`, `evalErr`, `evalSim`, `evalPkExec`, `evalCtExec`,
`evalSimExec`), a kernel-verified 53-bit prime BGG+14 KP-ABE correctness, compactness, and 5-hop
static selective security witness (`bgg14StatErr < 1`, `BGG14GaussianRegime`,
`staticSelectiveINDCPA_concrete_stat_closeTo`, `hybrid6_false_eq_true`), tight positive/negative
`decodeBit` and `bgg14StatErr` boundaries, closed concrete witnesses for `pptSampleRight`,
`CenteredBinomial.Split`, general-modulus `Trapdoor.Regularity`, `PMF.piFin_succ_last`, and
`LWE.publicMatrixLaw_succ_split`, plus an explicit-exponent `WithExp` usability witness for
`BGG14/Reduction.lean` and `BGG14/Security.lean`. -/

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

/-! ### Concrete 53-bit prime `toKPABE_correct`, compactness, and `decodeBit` boundary -/

open scoped ENNReal NNReal BGG14Params BGG14Mpk BGG14Msk BGG14Sk BGG14Ct
open scoped KeyGenInput SampleLeftInput SampleRightInput

-- Single modular squaring `x ^ 2 mod m`.
private def sq1 (m x : ℕ) : ℕ := x * x % m

private theorem cast_sq1 (m x : ℕ) : (sq1 m x : ZMod m) = (x : ZMod m) ^ 2 := by
  simp [sq1, sq]

-- Ten repeated modular squarings `x ^ 1024 mod m` (non-recursive for fast kernel checking).
private def sq10 (m x : ℕ) : ℕ :=
  let a := sq1 m (sq1 m (sq1 m (sq1 m (sq1 m x))))
  sq1 m (sq1 m (sq1 m (sq1 m (sq1 m a))))

private theorem pow_eq_of_sq10 {m a e b c : ℕ} (h : (a : ZMod m) ^ e = (b : ZMod m))
    (hsq : sq10 m b = c) : (a : ZMod m) ^ (e * 1024) = (c : ZMod m) := by
  rw [pow_mul, h, ← hsq]; simp only [sq10, cast_sq1, ← pow_mul]

-- Concrete 53-bit Proth prime `p = 7 * 2 ^ 50 + 1 = 7881299347898369`.
private def concretePrime : ℕ := 7 * 2 ^ 50 + 1

private theorem prime_concretePrime : Nat.Prime concretePrime := by
  have hb0 : ((6 : ℕ) : ZMod concretePrime) ^ 7 = ((279936 : ℕ) : ZMod concretePrime) := by norm_num
  have hb1 := pow_eq_of_sq10 hb0 (by decide : sq10 concretePrime 279936 = 3225732090542475)
  have hb2 := pow_eq_of_sq10 hb1
    (by decide : sq10 concretePrime 3225732090542475 = 6195383572523214)
  have hb3 := pow_eq_of_sq10 hb2
    (by decide : sq10 concretePrime 6195383572523214 = 6561872438075946)
  have hb4 := pow_eq_of_sq10 hb3
    (by decide : sq10 concretePrime 6561872438075946 = 5679609339112586)
  have hb9 : ((6 : ℕ) : ZMod concretePrime) ^ ((concretePrime - 1) / 2) =
      ((7881299347898368 : ℕ) : ZMod concretePrime) := by
    have hsq9 : sq1 concretePrime (sq1 concretePrime (sq1 concretePrime (sq1 concretePrime
        (sq1 concretePrime (sq1 concretePrime (sq1 concretePrime (sq1 concretePrime
        (sq1 concretePrime 5679609339112586)))))))) = 7881299347898368 := by decide
    have hpow := congrArg (· ^ 512) hb4
    rw [← pow_mul] at hpow
    rw [show (concretePrime - 1) / 2 = 7 * 1024 * 1024 * 1024 * 1024 * 512 by decide, hpow, ← hsq9]
    simp only [cast_sq1, ← pow_mul]
  have h1 : (6 : ZMod concretePrime) ^ (concretePrime - 1) = 1 := by
    rw [show concretePrime - 1 = (concretePrime - 1) / 2 * 2 by decide, pow_mul,
      show (6 : ZMod concretePrime) = ((6 : ℕ) : ZMod concretePrime) from rfl, hb9, ← cast_sq1]
    exact congrArg (Nat.cast : ℕ → ZMod concretePrime) (by decide)
  refine lucas_primality concretePrime (6 : ZMod concretePrime) h1 ?_
  intro q hq hdvd
  rw [show concretePrime - 1 = 7 * 2 ^ 50 by decide] at hdvd
  rcases hq.dvd_mul.mp hdvd with h7 | h2pow
  · rcases (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7 with rfl
    have ha1 := pow_eq_of_sq10 (a := 6) (e := 1) (by simp)
      (by decide : sq10 concretePrime 6 = 6913423628579749)
    have ha2 := pow_eq_of_sq10 ha1
      (by decide : sq10 concretePrime 6913423628579749 = 6991877217242801)
    have ha3 := pow_eq_of_sq10 ha2
      (by decide : sq10 concretePrime 6991877217242801 = 3099130957622846)
    have ha4 := pow_eq_of_sq10 ha3
      (by decide : sq10 concretePrime 3099130957622846 = 7446790780004513)
    have ha5 := pow_eq_of_sq10 ha4
      (by decide : sq10 concretePrime 7446790780004513 = 296251403418829)
    rw [show (concretePrime - 1) / 7 = 1 * 1024 * 1024 * 1024 * 1024 * 1024 by decide,
      show (6 : ZMod concretePrime) = ((6 : ℕ) : ZMod concretePrime) from rfl, ha5]
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, show (1 : ZMod concretePrime) = ((1 : ℕ) : ZMod concretePrime) from rfl,
      ZMod.val_natCast] at hv
    norm_num [concretePrime] at hv
  · rcases (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2pow) with rfl
    rw [show (6 : ZMod concretePrime) = ((6 : ℕ) : ZMod concretePrime) from rfl, hb9]
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, show (1 : ZMod concretePrime) = ((1 : ℕ) : ZMod concretePrime) from rfl,
      ZMod.val_natCast] at hv
    norm_num [concretePrime] at hv

private instance : Fact (Nat.Prime concretePrime) := ⟨prime_concretePrime⟩

-- Concrete prime-modulus BGG+14 parameter bundle (`n=1, mbar=76, w=53, p=7*2^50+1`),
-- satisfying zero-error decryption (`4 * totalNoiseBound + 2 < p`).
private def concreteParams : BGG14Params where
  n := 1
  mbar := 76
  width := 53
  modulus := concretePrime
  attrLen := 1
  maxDepth := 1
  uniformPrec := 20
  trapdoorBound := 1
  sSq := 6400000000
  sGSq := 144
  tail := 5
  prec := 20
  maxTrials := 5120
  smudgeBound := 32000
  smudgeWidth := 24

private instance : Fact (Nat.Prime concreteParams.modulus) := ⟨prime_concretePrime⟩

-- Non-degenerate centered-binomial noise sampler `B_1` supported on `{-1, 0, 1} (mod p)`.
private noncomputable def concreteNoise : ProbComp (ZMod concreteParams.modulus) :=
  (Int.cast : ℤ → ZMod concreteParams.modulus) <$> ProbComp.sampleCenteredBinomial 1

private theorem concreteNoise_support_bounded :
    ∀ e ∈ (ProbComp.eval concreteNoise).support, (ZMod.valMinAbs e).natAbs ≤ 1 := by
  intro e he
  simp only [concreteNoise, ProbComp.eval_map, PMF.mem_support_map_iff] at he
  obtain ⟨z, hz, rfl⟩ := he
  have hzb := (ProbComp.mem_support_sampleCenteredBinomial_iff 1 z).mp hz
  rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl
  · have hv : ((-1 : ℤ) : ZMod concreteParams.modulus).valMinAbs = -1 := by
      change ((-1 : ℤ) : ZMod concretePrime).valMinAbs = -1
      rw [Int.cast_neg, Int.cast_one, ZMod.valMinAbs_def_pos,
        show (-1 : ZMod concretePrime).val = concretePrime - 1 from ZMod.val_neg_one (7 * 2 ^ 50)]
      norm_num [concretePrime]
    rw [hv]; decide
  · simp
  · have hv : ((1 : ℤ) : ZMod concreteParams.modulus).valMinAbs = 1 := by
      change ((1 : ℤ) : ZMod concretePrime).valMinAbs = 1
      rw [Int.cast_one, ZMod.valMinAbs_def_pos, ZMod.val_one concretePrime]
      norm_num [concretePrime]
    rw [hv]; decide

private theorem concreteParams_keyGap :
    ∀ R : _root_.Matrix (Fin concreteParams.mbar)
        (Fin concreteParams.n × Fin concreteParams.width) ℤ,
      (∀ j p, (R j p).natAbs ≤ concreteParams.trapdoorBound) →
      (concreteParams.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (concreteParams.sSq : ℝ) ∧
      (80000 : ℝ) * Real.sqrt (concreteParams.mKey : ℕ) *
          ((concreteParams.tail : ℝ) +
            3 / Real.sqrt ((concreteParams.sSq : ℝ) -
              (concreteParams.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (concreteParams.mG : ℕ) *
          ((concreteParams.tail : ℝ) * (12 : ℝ) + 3 * Real.sqrt 5) ≤ (6000000 : ℝ) := by
  intro R hR
  have hsq : trapdoorSpectralNorm R ^ 2 ≤ 4028 := by
    have h := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
    have hcard : ((Fintype.card (Fin concreteParams.mbar) : ℝ) *
        (Fintype.card (Fin concreteParams.n × Fin concreteParams.width) : ℝ)) *
        (concreteParams.trapdoorBound : ℝ) ^ 2 = 4028 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      simp only [concreteParams]; norm_num
    linarith
  have hsSq : (concreteParams.sSq : ℝ) = 6400000000 := by simp [concreteParams]
  have hsGSq : (concreteParams.sGSq : ℝ) = 144 := by simp [concreteParams]
  have hsqrt_diff : (30 : ℝ) ≤ Real.sqrt ((concreteParams.sSq : ℝ) -
      (concreteParams.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) :=
    Real.le_sqrt_of_sq_le (by rw [hsSq, hsGSq]; linarith)
  have hdiv3 : 3 / Real.sqrt ((concreteParams.sSq : ℝ) -
      (concreteParams.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)) ≤ 1 / 10 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsqrt_mKey : Real.sqrt (concreteParams.mKey : ℕ) ≤ 14 := by
    rw [show (concreteParams.mKey : ℕ) = 182 by decide]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hsqrt_mG : Real.sqrt (concreteParams.mG : ℕ) ≤ 8 := by
    rw [show (concreteParams.mG : ℕ) = 53 by decide]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hsqrt_R : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) ≤ 64 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hsqrt5 : Real.sqrt 5 ≤ 5 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  refine ⟨by rw [hsSq, hsGSq]; linarith, ?_⟩
  have ht1 : (80000 : ℝ) * Real.sqrt (concreteParams.mKey : ℕ) *
      ((concreteParams.tail : ℝ) +
        3 / Real.sqrt ((concreteParams.sSq : ℝ) -
          (concreteParams.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))) ≤
      80000 * 14 * (5 + 1 / 10) := by
    rw [show (concreteParams.tail : ℝ) = 5 by simp [concreteParams]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_mKey (by norm_num)) (by linarith)
      (by positivity) (by positivity)
  have ht2 : Real.sqrt (1 + trapdoorSpectralNorm R ^ 2) * Real.sqrt (concreteParams.mG : ℕ) *
      ((concreteParams.tail : ℝ) * 12 + 3 * Real.sqrt 5) ≤ 64 * 8 * (5 * 12 + 3 * (5 / 2)) := by
    rw [show (concreteParams.tail : ℝ) = 5 by simp [concreteParams]]
    exact mul_le_mul (mul_le_mul hsqrt_R hsqrt_mG (Real.sqrt_nonneg _) (by norm_num))
      (by linarith) (by positivity) (by positivity)
  linarith

-- Closed non-vacuous `toKPABE_correct` and ciphertext compactness witness at `concreteParams`
-- (`p = 7 * 2 ^ 50 + 1`), exercising both full-length (`attrs = [false]`) and short (`attrs = []`)
-- attribute encryption via `toKPABE`.
example :
    (toKPABE concreteParams concreteNoise).Correct
        (fun C x => C.val.eval Boolean.interpretation x 0) ∧
      (∃ ct ∈ (ProbComp.eval ((toKPABE concreteParams concreteNoise).encrypt
          (mkMpk concreteParams 0 (fun _ => 0) 0) (fun _ => false) true)).support,
        (BGG14Ct.enc ct).length ≤ ctMaxLen concreteParams.attrLen concreteParams.n
          concreteParams.mbar concreteParams.width concreteParams.modulus) ∧
      (∃ ct ∈ (ProbComp.eval (encrypt concreteParams concreteNoise
          (mkMpk concreteParams 0 (fun _ => 0) 0) [] false)).support,
        (BGG14Ct.enc ct).length ≤ ctMaxLen concreteParams.attrLen concreteParams.n
          concreteParams.mbar concreteParams.width concreteParams.modulus) := by
  refine ⟨toKPABE_correct (P := concreteParams) (sampleNoise := concreteNoise) (noiseBound := 1)
    (keyBound := 6000000) (s := 80000) (sG := 12) (by decide) concreteNoise_support_bounded
    (by norm_num) (by norm_num) (by norm_num [concreteParams]) (by norm_num [concreteParams])
    concreteParams_keyGap (by decide), ?_, ?_⟩
  · obtain ⟨ct, hct⟩ := PMF.support_nonempty (ProbComp.eval
      ((toKPABE concreteParams concreteNoise).encrypt
        (mkMpk concreteParams 0 (fun _ => 0) 0) (fun _ => false) true))
    have hct' : ct ∈ (ProbComp.eval (encrypt concreteParams concreteNoise
        (mkMpk concreteParams 0 (fun _ => 0) 0)
        (List.ofFn (fun _ : Fin concreteParams.attrLen => false)) true)).support := by
      simpa only [toKPABE_encrypt] using hct
    exact ⟨ct, hct,
      length_encCt_le (P := concreteParams) concreteNoise _ (by simp [concreteParams]) true hct'⟩
  · obtain ⟨ct, hct⟩ := PMF.support_nonempty (ProbComp.eval
      (encrypt concreteParams concreteNoise
        (mkMpk concreteParams 0 (fun _ => 0) 0) [] false))
    exact ⟨ct, hct,
      length_encCt_le (P := concreteParams) concreteNoise _ (Nat.zero_le _) false hct⟩

-- Tight positive and negative boundary witness for `decodeBit` at `q = 9`: `e = -1` satisfies
-- `4 * |e| + 2 = 6 < 9` and decodes both bits correctly, while `e = -2` violates `4 * |e| + 2 < 9`
-- by 1 (`10 >= 9`) and fails to decode `true`.
example :
    (4 * ((-1 : ℤ).natAbs) + 2 < 9) ∧
      decodeBit 9 ((((-1 : ℤ) : ZMod 9) + ((9 / 2 : ℕ) : ZMod 9)).val) = true ∧
      decodeBit 9 (((-1 : ℤ) : ZMod 9).val) = false ∧
      ¬ (4 * ((-2 : ℤ).natAbs) + 2 < 9) ∧
      decodeBit 9 ((((-2 : ℤ) : ZMod 9) + ((9 / 2 : ℕ) : ZMod 9)).val) = false := by
  have hdec0 := decodeBit_of_noise_bound false (-1) (by decide : 4 * (-1 : ℤ).natAbs + 2 < 9)
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdec0
  refine ⟨by decide, decodeBit_of_noise_bound true (-1) (by decide), hdec0, by decide, ?_⟩
  have hval : ((((-2 : ℤ) : ZMod 9) + ((9 / 2 : ℕ) : ZMod 9)).val) = 2 := by decide
  rw [hval]; decide

/-! ### Closed concrete `CenteredBinomial.Split`, `Regularity`, and `SampleRight` witnesses -/

-- Closed quantitative witness for `cbdTail` and `eval_sampleCenteredBinomial_succ` computing
-- exact `cbdTail` outputs and the exact probability mass `P[B_1 = 1] = 1 / 4`.
example :
    ProbComp.cbdTail 1 ![true, false, true] = 0 ∧
      ProbComp.cbdTail 1 ![true, true, true] = -1 ∧
      ProbComp.cbdTail 1 ![true, false, false] = 1 ∧
      (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)) 1 = 1 / 4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [ProbComp.eval_sampleCenteredBinomial_succ 0, PMF.map_apply]
  rw [tsum_eq_single (true, fun _ => false)]
  · simp [ProbComp.cbdTail, PMF.uniformOfFintype_apply]
  · intro ⟨b, bits⟩ hne
    have hneq : (1 : ℤ) ≠ (b.toNat : ℤ) + ProbComp.cbdTail 0 bits := by
      cases b
      · cases hb0 : bits 0 <;> simp [ProbComp.cbdTail, hb0]
      · have htrue : bits 0 = true := by
          by_contra hf
          exact hne (Prod.ext rfl (funext fun i => by fin_cases i; simpa using hf))
        simp [ProbComp.cbdTail, htrue]
    simp [hneq]

-- Closed non-vacuous general-modulus regularity witness at `n = 1, mbar = 8, q = 5, Cols = Fin 2`:
-- `primeLhlBound 1 8 2 5 = √(5 / 256) < 1 / 4`, yielding concrete `CloseTo` distance `< 1 / 4`.
example :
    primeLhlBound 1 8 2 5 < 1 / 4 ∧
      CloseTo
        ((PMF.uniformOfFintype (_root_.Matrix (Fin 1) (Fin 8) (ZMod 5))).bind fun Abar =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin 8) (Fin 2) Bool)).map fun B =>
            (Abar, Abar * B.map fun b => (b.toNat : ZMod 5)))
        (PMF.uniformOfFintype
          (_root_.Matrix (Fin 1) (Fin 8) (ZMod 5) × _root_.Matrix (Fin 1) (Fin 2) (ZMod 5)))
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hlt : primeLhlBound 1 8 2 5 < 1 / 4 := by
    have hnn : NNReal.sqrt ((5 : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 8) < 1 / 4 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [NNReal.sq_sqrt]; norm_num)
    simpa [primeLhlBound] using hnn
  refine ⟨hlt, (closeTo_mul_binary_uniform 1 8 5 (Fin 2)).mono ?_⟩
  exact_mod_cast (by simpa [primeLhlBound] using hlt.le :
    (((Fintype.card (Fin 2) : ℕ) : ℝ≥0) *
      NNReal.sqrt ((5 : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 8) / 2 : ℝ≥0) ≤ 1 / 4)

private def bggTrapR : _root_.Matrix (Fin 2) (Fin (1 * 2)) ℤ := !![1, -1; 0, 1]

-- Closed `ZMod 3` `SampleRight` witness: `flattenTrapdoor_neg_unflattenTrapdoor`, non-empty
-- `pptSampleRight` support satisfying the exact `[A | A * R + G] * k = ![1]` syndrome equation,
-- and concrete `IntTable` / `encodeModVec` bit-length bounds.
example :
    flattenTrapdoor (-unflattenTrapdoor (mA := 2) (n := 1) (w := 2) bggTrapR) =
        (!![-1, 1; 0, -1] : _root_.Matrix (Fin 2) (Fin (1 * 2)) ℤ) ∧
      (∃ k ∈ (ProbComp.eval (pptSampleRight
        ⟨3, 1, 2, 2, encodeModMatrix bggA,
          encodeModMatrix (bggA * bggTrapR.map (Int.cast : ℤ → ZMod 3) + flatGadget 1 3 2),
          RowTable.ofMatrix (-bggTrapR), List.ofFn fun i => ((![1] : Fin 1 → ZMod 3) i).val,
          100, 10, 2, 8, 4⟩)).support,
        k.length = 2 + 1 * 2 ∧
          hcatModMatrix bggA (bggA * bggTrapR.map (Int.cast : ℤ → ZMod 3) + flatGadget 1 3 2) *ᵥ
            (Int.cast ∘ fun i : Fin (2 + 1 * 2) => k.getD i.val 0) = ![1]) ∧
      (IntTable.enc (encodeModMatrix bggA)).length ≤ tableMaxLen 1 2 (Nat.size 3 + 1) ∧
      (IntTable.enc (RowTable.ofMatrix bggTrapR)).length ≤ tableMaxLen 2 (1 * 2) (Nat.size 1 + 1) ∧
      (encList encNat (encodeModVec (![2, 1] : Fin 2 → ZMod 3))).length ≤
        2 * (2 * Nat.size 3 + 1) := by
  have hflat : flattenTrapdoor (-unflattenTrapdoor (mA := 2) (n := 1) (w := 2) bggTrapR) =
      (!![-1, 1; 0, -1] : _root_.Matrix (Fin 2) (Fin (1 * 2)) ℤ) := by
    rw [flattenTrapdoor_neg_unflattenTrapdoor]
    decide
  have hRbd : ∀ i j, (bggTrapR i j).natAbs ≤ 1 := by decide
  refine ⟨hflat, ?_, length_enc_encodeModMatrix_le bggA, length_enc_ofMatrix_le bggTrapR hRbd,
    length_enc_encodeModVec_le (![2, 1] : Fin 2 → ZMod 3)⟩
  let inp : SampleRightInput :=
    ⟨3, 1, 2, 2, encodeModMatrix bggA,
      encodeModMatrix (bggA * bggTrapR.map (Int.cast : ℤ → ZMod 3) + flatGadget 1 3 2),
      RowTable.ofMatrix (-bggTrapR), List.ofFn fun i => ((![1] : Fin 1 → ZMod 3) i).val,
      100, 10, 2, 8, 4⟩
  obtain ⟨k, hk⟩ := PMF.support_nonempty (ProbComp.eval (pptSampleRight inp))
  exact ⟨k, hk, mem_support_pptSampleRight_syndrome (by omega) (by norm_num) bggA bggTrapR
    ![1] 100 10 2 8 4 hk⟩

/-! ### Concrete BGG+14 static selective security (`Hybrids`) and negative boundary witnesses -/

open Cslib.ForMathlib.ZLattice

private theorem concreteParams_statErr_lt_one :
    (bgg14StatErr concreteParams 1 1 0 ((1 / 2 : ℝ) ^ 20) : ℝ) < 1 := by
  have hmp12 : mp12SamplePreError concreteParams.n concreteParams.mA concreteParams.width
      concreteParams.tail concreteParams.prec concreteParams.maxTrials
      ((1 / 2 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20) ≤ 1 / 8 := by
    have hlin := mp12SamplePreError_le_linear (n := concreteParams.n) (mbar := concreteParams.mA)
      (w := concreteParams.width) (tail := concreteParams.tail) (prec := concreteParams.prec)
      (maxTrials := concreteParams.maxTrials) (κ := 20)
      (by decide) (by norm_num [concreteParams]) (by decide)
      (by norm_num [concreteParams])
    exact hlin.trans (by simp only [concreteParams, BGG14Params.mA]; norm_num)
  have hmp12_nn : (Real.toNNReal (mp12SamplePreError concreteParams.n concreteParams.mA
      concreteParams.width concreteParams.tail concreteParams.prec concreteParams.maxTrials
      ((1 / 2 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20) ((1 / 2 : ℝ) ^ 20)) : ℝ) ≤ 1 / 8 := by
    rw [Real.coe_toNNReal']; exact max_le hmp12 (by norm_num)
  have hlhl : (primeLhlBound concreteParams.n concreteParams.mbar concreteParams.mG
      concreteParams.modulus : ℝ) ≤ 1 / 64 := by
    have hnn : primeLhlBound concreteParams.n concreteParams.mbar concreteParams.mG
        concreteParams.modulus ≤ 1 / 64 := by
      have hsq : NNReal.sqrt ((concretePrime : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 76) ≤ 1 / 2048 := by
        rw [← NNReal.sqrt_sq (1 / 2048 : ℝ≥0), NNReal.sqrt_le_sqrt, ← NNReal.coe_le_coe]
        push_cast; norm_num [concretePrime]
      simp only [primeLhlBound, concreteParams, BGG14Params.mG]
      calc ((1 * 53 : ℕ) : ℝ≥0) * NNReal.sqrt ((concretePrime : ℝ≥0) ^ 1 / (2 : ℝ≥0) ^ 76) / 2
          ≤ ((1 * 53 : ℕ) : ℝ≥0) * (1 / 2048) / 2 := by gcongr
        _ ≤ 1 / 64 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    exact_mod_cast hnn
  have hlhl1 : (primeLhlBound concreteParams.n concreteParams.mbar
      (concreteParams.attrLen * concreteParams.mG) concreteParams.modulus : ℝ) ≤ 1 / 64 := by
    simpa only [concreteParams, one_mul] using hlhl
  simp only [bgg14StatErr, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, mul_zero, add_zero]
  have hrest :
      ((concreteParams.n * concreteParams.mbar +
          concreteParams.attrLen * (concreteParams.n * concreteParams.mG) +
          concreteParams.n + concreteParams.n : ℕ) : ℝ) *
        ((concreteParams.modulus : ℝ) /
          (2 : ℝ) ^ (concreteParams.width + concreteParams.uniformPrec)) +
      ((concreteParams.attrLen * concreteParams.mG : ℕ) : ℝ) *
        (((2 * concreteParams.smudgeBound + 1 : ℕ) : ℝ) / (2 : ℝ) ^ concreteParams.smudgeWidth) +
      ((concreteParams.attrLen * concreteParams.mG : ℕ) : ℝ) *
        (((concreteParams.mbar * 1 : ℕ) : ℝ) / ((2 * concreteParams.smudgeBound + 1 : ℕ) : ℝ)) <
      1 / 2 := by
    simp only [concreteParams, BGG14Params.mG, concretePrime]; norm_num
  linarith

-- Non-vacuous simultaneous witness on the 53-bit prime `concreteParams` with centered-binomial
-- noise `B_1`: zero-error `toKPABE_correct` holds, `staticSelectiveINDCPA_concrete_stat_closeTo`
-- bounds the 5-hop distance `H0 -> H5` by `bgg14StatErr < 1`, `bgg14StatErr_le_mul_one` holds at
-- `Q = 0` and `Q = 5`, and `hybrid6` hides the challenge bit.
example (msg : Bool) :
    (toKPABE concreteParams concreteNoise).Correct
        (fun C x => C.val.eval Boolean.interpretation x 0) ∧
      CloseTo
        (ProbComp.eval (selectiveViewReal concreteParams concreteNoise ![true] [notCircuit] msg))
        (hybrid5 concreteParams (ProbComp.eval concreteNoise) ![true] [notCircuit] msg)
        (bgg14StatErr concreteParams 1 1 0 ((1 / 2 : ℝ) ^ 20)) ∧
      (bgg14StatErr concreteParams 1 1 0 ((1 / 2 : ℝ) ^ 20) : ℝ) < 1 ∧
      bgg14StatErr concreteParams 0 1 0 ((1 / 2 : ℝ) ^ 20) ≤
        ((0 + 1 : ℕ) : ℝ≥0) * bgg14StatErr concreteParams 1 1 0 ((1 / 2 : ℝ) ^ 20) ∧
      bgg14StatErr concreteParams 5 1 0 ((1 / 2 : ℝ) ^ 20) ≤
        ((5 + 1 : ℕ) : ℝ≥0) * bgg14StatErr concreteParams 1 1 0 ((1 / 2 : ℝ) ^ 20) ∧
      hybrid6 concreteParams ![true] [notCircuit] false =
        hybrid6 concreteParams ![true] [notCircuit] true := by
  have hcorr : (toKPABE concreteParams concreteNoise).Correct
      (fun C x => C.val.eval Boolean.interpretation x 0) :=
    toKPABE_correct (P := concreteParams) (sampleNoise := concreteNoise) (noiseBound := 1)
      (keyBound := 6000000) (s := 80000) (sG := 12) (by decide) concreteNoise_support_bounded
      (by norm_num) (by norm_num) (by norm_num [concreteParams]) (by norm_num [concreteParams])
      concreteParams_keyGap (by decide)
  have hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 20) ≤
      Real.sqrt (concreteParams.sGSq : ℝ) := by
    have hsm : ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 20) ≤ 24 / 5 :=
      (smoothingParameter_intLatticeReal_halfPow_le 20).trans
        ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
    have hs5 : Real.sqrt 5 ≤ 5 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have h12 : Real.sqrt (concreteParams.sGSq : ℝ) = 12 := by
      simp only [concreteParams]; rw [show ((144 : ℚ) : ℝ) = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h12]
    exact (mul_le_mul hs5 hsm (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  have hreg : BGG14GaussianRegime concreteParams ((1 / 2 : ℝ) ^ 20) :=
    { hqw := by decide
      hη := by decide
      htb := by decide
      hprec := by norm_num [concreteParams]
      hε0 := by positivity
      hε_half := by norm_num
      hδG := by simp only [concreteParams]; norm_num
      hsG5 := by norm_num [concreteParams]
      hηG := hηG
      hdouble := by simp only [concreteParams, BGG14Params.mA, BGG14Params.mG]; norm_num }
  have hstat := staticSelectiveINDCPA_concrete_stat_closeTo (P := concreteParams)
    (εG := (1 / 2 : ℝ) ^ 20) (noiseBound := 1) (noiseTvErr := 0) hreg (CloseTo.refl _)
    concreteNoise_support_bounded ![true] [notCircuit]
    (fun C hC => by rcases List.mem_singleton.mp hC with rfl; exact ⟨by decide, by decide⟩) msg
  exact ⟨hcorr, hstat, concreteParams_statErr_lt_one,
    bgg14StatErr_le_mul_one concreteParams 0 1 0 ((1 / 2 : ℝ) ^ 20),
    bgg14StatErr_le_mul_one concreteParams 5 1 0 ((1 / 2 : ℝ) ^ 20),
    hybrid6_false_eq_true concreteParams ![true] [notCircuit]⟩

-- Negative boundary witness for `bgg14StatErr`: shrinking `smudgeBound` to `10` makes the
-- smudging term exceed `1`, so `1 <= (bgg14StatErr badParams 1 1 0 (2 ^ -20) : ℝ)`.
example :
    let badParams : BGG14Params := { concreteParams with smudgeBound := 10 }
    (1 : ℝ) ≤ (bgg14StatErr badParams 1 1 0 ((1 / 2 : ℝ) ^ 20) : ℝ) := by
  intro badParams
  have hsm : (1 : ℝ) ≤ ((badParams.attrLen * badParams.mG : ℕ) : ℝ) *
      (((badParams.mbar * 1 : ℕ) : ℝ) / ((2 * badParams.smudgeBound + 1 : ℕ) : ℝ)) := by
    simp only [badParams, concreteParams, BGG14Params.mG]; norm_num
  have hle : (((badParams.attrLen * badParams.mG : ℕ) : ℝ≥0) *
      (((badParams.mbar * 1 : ℕ) : ℝ≥0) / ((2 * badParams.smudgeBound + 1 : ℕ) : ℝ≥0))) ≤
      bgg14StatErr badParams 1 1 0 ((1 / 2 : ℝ) ^ 20) := le_add_of_nonneg_left zero_le
  exact hsm.trans (by exact_mod_cast hle)

/-! ### `PMF.piFin_succ_last`, `LWE.publicMatrixLaw_succ_split`, and `WithExp` usability -/

-- Smoke test for `PMF.piFin_succ_last` (non-constant family on an infinite type) and
-- `LWE.publicMatrixLaw_succ_split`.
example (f : Fin 3 → PMF ℕ) (ν : PMF (ZMod 5)) :
    (PMF.piFin f =
      (PMF.piFin fun i : Fin 2 => f i.castSucc).bind fun v =>
        (f (Fin.last 2)).map (Fin.snoc v)) ∧
    LWE.publicMatrixLaw 1 3 ν =
      (PMF.uniformOfFintype (_root_.Matrix (Fin 1) (Fin 2) (ZMod 5))).bind fun A =>
        (PMF.uniformOfFintype (Fin 1 → ZMod 5)).bind fun u =>
          (PMF.uniformOfFintype (Fin 1 → ZMod 5)).bind fun s =>
            (PMF.piFin fun _ : Fin 2 => ν).bind fun e0 =>
              ν.map fun eu =>
                LWE.publicMatrix ((LWE.splitPubRowEquiv 1 2 (ZMod 5)).symm (A, u)) s
                  (Fin.lastCases eu e0) :=
  ⟨PMF.piFin_succ_last 2 f, LWE.publicMatrixLaw_succ_split 1 2 ν⟩

-- Visibility and usability check for the explicit-exponent `WithExp` BGG+14 bridge: exercises
-- `polynomiallyBounded_mA_succ`, `subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE`,
-- `staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE`, and
-- `staticSelectiveINDCPA_uniform_subExpWithExp_of_subExpPrimeDecisionLWE`.
example (P : ℕ → BGG14Params) [∀ κ, Fact (Nat.Prime (P κ).modulus)]
    (noise : PrimeLWE.BoundedPrimeNoise fun κ => (P κ).modulus)
    (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    {εG : ℕ → ℝ} (hreg : ∀ κ, BGG14GaussianRegime (P κ) (εG κ))
    {dLWE : ℕ} {wIn : ℕ → ℕ} (hwIn : PolynomiallyBounded wIn)
    (hLWE : SubExpCircuitIndistinguishableWithExp dLWE wIn
      (PrimeLWE.realEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus) noise.law)
      (PrimeLWE.uniformEnsemble (fun κ => (P κ).n) (fun κ => (P κ).mA + 1)
        (fun κ => (P κ).modulus)))
    {εLWE : ℝ}
    (hLWEFull : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    {dStat : ℕ}
    (hstat : ∀ᶠ κ in Filter.atTop, ∀ m : ℕ, m ^ dStat ≤ κ →
      bgg14StatErr (P κ) 1 (noise.bound κ) (noise.tvErr κ) (εG κ) ≤ ((2 : ℝ≥0) ^ m)⁻¹) :
    PolynomiallyBounded (fun κ => (P κ).mA + 1) ∧
      (∀ (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
        (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1)),
        PolynomiallyBounded (fun κ =>
          (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length) →
        (∀ κ, ∀ C ∈ circuits κ,
          C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false) →
        SubExpCircuitIndistinguishableWithExp (dLWE + 1)
          (fun κ => viewMaxLen (P κ)
            (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
          (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) false).map
            SelectiveView.enc)
          (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) false).map SelectiveView.enc)) ∧
      (∀ (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
        (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1)),
        PolynomiallyBounded (fun κ =>
          (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length) →
        (∀ κ, ∀ C ∈ circuits κ,
          C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false) →
        SubExpCircuitIndistinguishableWithExp (max (dStat + 1) (dLWE + 1) + 2)
          (fun κ => viewMaxLen (P κ)
            (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
          (selectiveEnsemble P noise.sample xStar circuits false)
          (selectiveEnsemble P noise.sample xStar circuits true)) ∧
      (∃ dBGG : ℕ, 0 < dBGG ∧
        ∀ (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
          (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1)),
          PolynomiallyBounded (fun κ =>
            (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length) →
          (∀ κ, ∀ C ∈ circuits κ,
            C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false) →
          SubExpCircuitIndistinguishableWithExp dBGG
            (fun κ => viewMaxLen (P κ)
              (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
            (selectiveEnsemble P noise.sample xStar circuits false)
            (selectiveEnsemble P noise.sample xStar circuits true)) :=
  ⟨polynomiallyBounded_mA_succ hP_poly,
   fun xStar circuits hC_poly hC_valid =>
     subExpWithExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE hwIn hLWE xStar circuits hP_poly
       hC_poly hC_valid (fun κ => (hreg κ).hqw) (fun κ => (hreg κ).hsG5) (fun κ => (hreg κ).hdouble)
       false,
   fun xStar circuits hC_poly hC_valid =>
     staticSelectiveINDCPA_subExpWithExp_of_subExpPrimeDecisionLWE P noise xStar circuits hP_poly
       hC_poly hC_valid hreg hwIn hLWE hstat,
   staticSelectiveINDCPA_uniform_subExpWithExp_of_subExpPrimeDecisionLWE P noise hP_poly hreg
     hLWEFull hstat⟩

-- Smoke test for `staticSelectiveINDCPA_subExp_of_subExpPrimeDecisionLWE` without `0 < dStat`
-- (exercising `dStat = 0`) and `subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE`.
example (P : ℕ → BGG14Params) [∀ κ, Fact (Nat.Prime (P κ).modulus)]
    (noise : PrimeLWE.BoundedPrimeNoise fun κ => (P κ).modulus)
    (xStar : (κ : ℕ) → Fin (P κ).attrLen → Bool)
    (circuits : (κ : ℕ) → List (Circuit Boolean.signature (P κ).attrLen 1))
    (hP_poly : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ)).length)
    (hC_poly : PolynomiallyBounded fun κ =>
      (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
    (hC_valid : ∀ κ, ∀ C ∈ circuits κ,
      C.depth ≤ (P κ).maxDepth ∧ C.eval Boolean.interpretation (xStar κ) 0 = false)
    {εG : ℕ → ℝ} (hreg : ∀ κ, BGG14GaussianRegime (P κ) (εG κ))
    {εLWE : ℝ}
    (hLWE : PrimeLWE.SubExpPrimeDecisionLWE (fun κ => (P κ).modulus) (fun κ => (P κ).n)
      noise εLWE)
    (hstat0 : ∀ᶠ κ in Filter.atTop, ∀ m : ℕ, m ^ 0 ≤ κ →
      bgg14StatErr (P κ) (circuits κ).length (noise.bound κ) (noise.tvErr κ) (εG κ) ≤
        ((2 : ℝ≥0) ^ m)⁻¹) :
    SubExpCircuitIndistinguishable
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (selectiveEnsemble P noise.sample xStar circuits false)
      (selectiveEnsemble P noise.sample xStar circuits true) ∧
    SubExpCircuitIndistinguishable
      (fun κ => viewMaxLen (P κ)
        (encList boolCircuit1Enc ((circuits κ).map fun C => ⟨(P κ).attrLen, C⟩)).length)
      (fun κ => (hybrid5 (P κ) (noise.law κ) (xStar κ) (circuits κ) false).map SelectiveView.enc)
      (fun κ => (hybrid6 (P κ) (xStar κ) (circuits κ) false).map SelectiveView.enc) :=
  ⟨staticSelectiveINDCPA_subExp_of_subExpPrimeDecisionLWE P noise xStar circuits hP_poly hC_poly
      hC_valid hreg hLWE hstat0,
   subExp_hybrid5_hybrid6_of_subExpPrimeDecisionLWE hLWE xStar circuits hP_poly hC_poly hC_valid
      (fun κ => (hreg κ).hqw) (fun κ => (hreg κ).hsG5) (fun κ => (hreg κ).hdouble) false⟩

end BGG14

end CslibFrontierTests.Crypto.AdvancedEnc
