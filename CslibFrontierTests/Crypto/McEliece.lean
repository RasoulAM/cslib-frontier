/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.McEliece
public import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.McEliece.NiederreiterKEM
import CslibFrontier.Crypto.Protocols.McEliece.WordEquivalence
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.PMF.Option
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# McEliece and Niederreiter Algebraic Core and OW-CPA Security Tests

Executable and boundary tests for `CslibFrontier.Crypto.Protocols.McEliece` (algebraic core,
`GF2LinAlg`, `FiniteOW`, and `WordEquivalence`) instantiated on the systematic `[7, 4, 3]` binary
Hamming code over `ZMod 2` (`t = 1`) and a growing-dimension randomized multi-code family
`blockMixWordParams` (`dim κ = κ + 1`, `blockLen κ = 4 * (κ + 1)`, `trapdoorLen κ = κ + 1`,
`2^(κ + 1)` secret codes including non-permutation-equivalent codes), covering masked
orthogonality, completeness, beyond-radius coset collision/mis-decryption, singular-scrambler
collisions, `isFullRankBits` exact bit-length and rank regressions, `hamming7Code` /
`hamming7WordParams` instantiations, constant-parameter OW-CPA falsification
(`not_wordMcElieceOWCPA_hamming7`, `not_wordNiederreiterOWCPA_hamming7`), randomized multi-code
secret variation and trapdoor-dependent decoding witnesses, fail-closed zero-fuel and
dimension-dependent uniform-cap sampler/key-generation witnesses, and weight-`> t` sampler-support
exclusion.
-/

public section

namespace CslibFrontierTests.Crypto.McEliece

open Cslib.Code Cslib.Crypto.Protocols.McEliece Matrix

/-- Systematic `[7, 4, 3]` Hamming generator matrix over `ZMod 2`. -/
def G7 : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1]
  ]

/-- Dual `[7, 4, 3]` Hamming parity-check matrix over `ZMod 2`. -/
def H7 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of ![
    ![0, 1, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 1, 0],
    ![1, 1, 0, 1, 0, 0, 1]
  ]

/-- Weight-`≤ 1` syndrome decoder for `H7`. -/
def hamming7SynDecode (s : Fin 3 → ZMod 2) : Option (Fin 7 → ZMod 2) :=
  if s 0 == 0 && s 1 == 0 && s 2 == 0 then some 0
  else
    ((List.finRange 7).find? fun j : Fin 7 =>
      H7 0 j == s 0 && H7 1 j == s 1 && H7 2 j == s 2).map (Pi.single · 1)

/-- Bounded-distance decoder for the systematic generator `G7` up to weight `1`. -/
def hamming7Decode (r : Fin 7 → ZMod 2) : Option (Fin 4 → ZMod 2) :=
  (hamming7SynDecode (Cslib.Code.syndrome H7 r)).map (fun e i => (r - e) (i.castAdd 3))

/-- Invertible `4 × 4` scrambling matrix over `ZMod 2`. -/
def S7 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1],
    ![0, 0, 0, 1]
  ]

/-- Invertible `3 × 3` syndrome scrambling matrix over `ZMod 2`. -/
def M7 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 1],
    ![0, 1, 1],
    ![1, 1, 1]
  ]

/-- Nontrivial coordinate permutation mixing information and parity positions. -/
def P7 : Equiv.Perm (Fin 7) :=
  Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6

/-- Singular `4 × 4` scrambler over `ZMod 2` (`det = 0`) for collision boundary testing. -/
def S7Sing : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 1, 0, 0],
    ![1, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]
  ]

theorem G7_mul_H7_transpose : G7 * H7ᵀ = 0 := by
  decide

theorem isUnit_S7_det : IsUnit S7.det := by
  have hdet : S7.det = 1 := by decide
  rw [hdet]
  exact isUnit_one

theorem isUnit_M7_det : IsUnit M7.det := by
  have hdet : M7.det = 1 := by decide
  rw [hdet]
  exact isUnit_one

private theorem vecMul_G7_castAdd (m : Fin 4 → ZMod 2) (i : Fin 4) :
    (m ᵥ* G7) (i.castAdd 3) = m i := by
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_four, G7]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem hamming7SynDecode_spec : IsSyndromeDecoder H7 1 hamming7SynDecode := by
  intro e he
  by_cases he0 : e = 0
  · subst he0
    simp [Cslib.Code.syndrome_eq, hamming7SynDecode]
  · have hpos : 0 < (Finset.univ.filter fun j : Fin 7 => e j ≠ 0).card := by
      rw [Finset.card_pos]
      have hne : ∃ j, e j ≠ 0 := Function.ne_iff.mp he0
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hcard : (Finset.univ.filter fun j : Fin 7 => e j ≠ 0).card = 1 :=
      Nat.le_antisymm he hpos
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    have he_eq : e = Pi.single j₀ 1 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        have hmem : j ∈ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]
          exact Finset.mem_singleton_self j
        have hne : e j ≠ 0 := (Finset.mem_filter.mp hmem).right
        rcases zmod2_eq_zero_or_one (e j) with h0 | h1
        · exact absurd h0 hne
        · simpa using h1
      · have hnot : j ∉ Finset.univ.filter (fun x : Fin 7 => e x ≠ 0) := by
          rw [hj₀]
          simp [hj]
        have hzero : e j = 0 := by
          simpa using hnot
        simp [hzero, hj]
    subst he_eq
    rw [Cslib.Code.syndrome_eq]
    fin_cases j₀ <;> decide

theorem hamming7Decode_spec : IsBoundedDecoder G7 1 hamming7Decode := by
  intro m e he
  have hsyn : Cslib.Code.syndrome H7 (m ᵥ* G7 + e) = Cslib.Code.syndrome H7 e :=
    syndrome_mcElieceEncrypt G7_mul_H7_transpose m e
  rw [hamming7Decode, hsyn, hamming7SynDecode_spec e he, Option.map_some]
  congr 1
  ext i
  simp [vecMul_G7_castAdd]

private def unitErr3 : Fin 7 → ZMod 2 := Pi.single 3 1

example :
    hamming7SynDecode (H7 *ᵥ unitErr3) = some unitErr3 ∧
      ((hamming7SynDecode (H7 *ᵥ mcElieceEncrypt G7 ![1, 0, 1, 1] unitErr3)).map
          (fun e i => (mcElieceEncrypt G7 ![1, 0, 1, 1] unitErr3 - e) (i.castAdd 3))) =
        some ![1, 0, 1, 1] := by
  decide

example : mcEliecePubKey S7 G7 P7 * (niederreiterPubKey M7 H7 P7)ᵀ = 0 := by
  decide

example :
    mcElieceDecrypt S7 P7 hamming7Decode
        (mcElieceEncrypt (mcEliecePubKey S7 G7 P7) ![1, 0, 1, 1] unitErr3) =
      some ![1, 0, 1, 1] := by
  refine mcElieceDecrypt_encrypt isUnit_S7_det hamming7Decode_spec ?_
  decide

example :
    niederreiterDecrypt M7 P7 hamming7SynDecode
        (Cslib.Code.syndrome (niederreiterPubKey M7 H7 P7) unitErr3) =
      some unitErr3 := by
  have hwt : hammingNorm unitErr3 ≤ 1 := by decide
  exact niederreiterDecrypt_isSyndromeDecoder (P := P7) isUnit_M7_det hamming7SynDecode_spec
    unitErr3 hwt

-- Negative boundary 1: a weight-2 (`t + 1`) error collides into another plaintext's coset
-- and silently mis-decrypts to a wrong plaintext.
theorem coset_collision_witness :
    hammingNorm (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) = 2 ∧
      mcElieceEncrypt (mcEliecePubKey S7 G7 P7) 0 ![1, 1, 0, 0, 0, 0, 0] =
        mcElieceEncrypt (mcEliecePubKey S7 G7 P7) ![0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 1] := by
  decide

example :
    mcElieceDecrypt S7 P7 hamming7Decode
        (mcElieceEncrypt (mcEliecePubKey S7 G7 P7) 0 ![1, 1, 0, 0, 0, 0, 0]) =
      some ![0, 0, 1, 1] ∧ some (![0, 0, 1, 1] : Fin 4 → ZMod 2) ≠ some 0 := by
  have hdec := coset_collision_witness.right ▸
    mcElieceDecrypt_encrypt isUnit_S7_det hamming7Decode_spec
      (by decide : hammingNorm (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → ZMod 2) ≤ 1)
  exact ⟨hdec, by decide⟩

-- Negative boundary 2: singular scrambler (`S7Sing.det = 0`) causes distinct plaintexts
-- to produce identical McEliece ciphertexts.
example : S7Sing.det = 0 ∧
    (![1, 1, 0, 0] : Fin 4 → ZMod 2) ≠ 0 ∧
    mcElieceEncrypt (mcEliecePubKey S7Sing G7 P7) ![1, 1, 0, 0] 0 =
      mcElieceEncrypt (mcEliecePubKey S7Sing G7 P7) 0 0 := by
  decide

/-! ### FiniteCode, WordCodeParams, and OW-CPA falsification witnesses -/

section OWCPAWitnesses

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped ENNReal NNReal

private def R7 : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]
  ]

private def Q7 : Matrix (Fin 7) (Fin 3) (ZMod 2) :=
  Matrix.of ![
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1]
  ]

private theorem rank_eq_of_right_inv {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin n) (Fin r) (ZMod 2)) (hAB : A * B = 1) : A.rank = r := by
  refine le_antisymm (A.rank_le_card_height.trans (by simp)) ?_
  simpa [hAB, Matrix.rank_one] using Matrix.rank_mul_le_left A B

/-- Packaged `[7, 4, 3]` Hamming code instance for `FiniteOW`. -/
private def hamming7Code : FiniteCode 4 3 7 where
  G := G7
  H := H7
  t := 1
  decode := hamming7Decode
  synDecode := hamming7SynDecode
  orth := G7_mul_H7_transpose
  rankH := rank_eq_of_right_inv H7 Q7 (by decide)
  dim_add := rfl
  hdec := hamming7Decode_spec
  hsyn := hamming7SynDecode_spec

private def hamming7SynTable : List (List Bool × List Bool) :=
  [ ([false, false, false], [false, false, false, false, false, false, false]),
    ([false, true, true],   [true, false, false, false, false, false, false]),
    ([true, false, true],   [false, true, false, false, false, false, false]),
    ([true, true, false],   [false, false, true, false, false, false, false]),
    ([true, true, true],    [false, false, false, true, false, false, false]),
    ([true, false, false],  [false, false, false, false, true, false, false]),
    ([false, true, false],  [false, false, false, false, false, true, false]),
    ([false, false, true],  [false, false, false, false, false, false, true]) ]

private theorem hamming7SynTable_spec (s : Fin 3 → ZMod 2) :
    (hamming7SynTable.lookup (Cslib.BitString.zmodToBits s)).map
      (Cslib.BitString.bitsToZMod 7) = hamming7SynDecode s := by
  decide +revert

private theorem hamming7SynTable_len (s : Fin 3 → ZMod 2) :
    ∃ ebits, hamming7SynTable.lookup (Cslib.BitString.zmodToBits s) = some ebits ∧
      ebits.length = 7 := by
  fin_cases s <;> decide

private def hamming7SynDecodeWord (_ : ℕ) (_ : List Bool) (sbits : List Bool) :
    Option (List Bool) :=
  hamming7SynTable.lookup sbits

private def hamming7DecodeWord (_ : ℕ) (_ : List Bool) (ybits : List Bool) : Option (List Bool) :=
  (hamming7SynTable.lookup (wordHash 3 (matToBits H7) ybits)).map fun ebits =>
    vecMatBits 7 4 (matToBits R7) (vecXorBits ybits ebits)

private theorem hamming7SynDecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, s⟩ => hamming7SynDecodeWord κ td s)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have _ := @ComputableInPolyTime.listLookup
  unfold hamming7SynDecodeWord
  realize_ppt

private theorem hamming7DecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, y⟩ => hamming7DecodeWord κ td y)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have hy : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
      (encKeyedInput encBits) encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
  have hs : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => wordHash 3 (matToBits H7) x.2.2)
      (encKeyedInput encBits) encBits :=
    computableInPolyTime_wordHash (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (matToBits H7)) hy
  have hsyn : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        hamming7SynTable.lookup (wordHash 3 (matToBits H7) x.2.2))
      (encKeyedInput encBits) (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (hs.prod (ComputableInPolyTime.const hamming7SynTable))
  have hmap : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool =>
        vecMatBits 7 4 (matToBits R7) (vecXorBits q.1.2.2 q.2))
      (encProd (encKeyedInput encBits) encBits) encBits :=
    computableInPolyTime_vecMatBits (ComputableInPolyTime.const 7)
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.const (matToBits R7))
      (computableInPolyTime_vecXorBits (hy.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.optionMapWithInput hsyn hmap

private theorem hamming7DecodeWord_spec (y : Fin 7 → ZMod 2) :
    (hamming7DecodeWord 0 [] (Cslib.BitString.zmodToBits y)).map (Cslib.BitString.bitsToZMod 4) =
      hamming7Decode y := by
  dsimp only [hamming7DecodeWord, hamming7Decode]
  have hs : wordHash 3 (matToBits H7) (Cslib.BitString.zmodToBits y) =
      Cslib.BitString.zmodToBits (Cslib.Code.syndrome H7 y) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := 3) (length_wordHash 3 _ _),
      wordHash_eq (Cslib.BitString.length_zmodToBits y), Cslib.BitString.bitsToZMod_zmodToBits,
      matFromBits_matToBits, Cslib.BitString.bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
  obtain ⟨ebits, hfind, he_len⟩ := hamming7SynTable_len (Cslib.Code.syndrome H7 y)
  have htab := hamming7SynTable_spec (Cslib.Code.syndrome H7 y)
  rw [hfind, Option.map_some] at htab
  rw [hs, hfind]
  simp only [Option.map_some]
  have hy_len : (vecXorBits (Cslib.BitString.zmodToBits y) ebits).length = 7 := by
    simp [length_vecXorBits, he_len]
  have hR7 : ∀ v : Fin 7 → ZMod 2, Matrix.vecMul v R7 = fun i : Fin 4 => v (i.castAdd 3) := by
    intro v
    ext i
    fin_cases i <;> simp [Matrix.vecMul, R7, dotProduct, Fin.sum_univ_succ]
  have hsub : ∀ a b : Fin 7 → ZMod 2, a + b = a - b := fun a b => by
    ext i
    have h : ∀ x y : ZMod 2, x + y = x - y := by decide
    exact h (a i) (b i)
  rw [vecMatBits_eq hy_len, Cslib.BitString.bitsToZMod_zmodToBits, matFromBits_matToBits,
    bitsToZMod_vecXorBits (Cslib.BitString.length_zmodToBits y) he_len,
    Cslib.BitString.bitsToZMod_zmodToBits, hsub, hR7, ← htab, Option.map_some]

/-- Constant-dimension `[7, 4, 3]` Hamming `WordCodeParams` instantiation. -/
private def hamming7WordParams : WordCodeParams where
  dim _ := 4
  codim _ := 3
  blockLen _ := 7
  weight _ := 1
  trapdoorLen _ := 0
  codeGen _ := pure ⟨matToBits G7, matToBits H7, []⟩
  decodeWord := hamming7DecodeWord
  synDecodeWord := hamming7SynDecodeWord
  weight_le_blockLen _ := by decide
  dim_poly := ComputableInPolyTime.const 4
  blockLen_poly := ComputableInPolyTime.const 7
  weight_poly := ComputableInPolyTime.const 1
  trapdoorLen_poly := ComputableInPolyTime.const 0
  codeGen_ppt :=
    (ComputableInPolyTime.const (⟨matToBits G7, matToBits H7, []⟩ : WordCodeSample)).isPPTOn
  decodeWord_poly := hamming7DecodeWord_poly
  synDecodeWord_poly := hamming7SynDecodeWord_poly
  codeGen_valid _ sample hsample := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsample
    subst hsample
    exact ⟨rfl, hamming7Code, le_rfl, rfl, rfl, hamming7DecodeWord_spec, hamming7SynTable_spec⟩

/-- Constant finite dimension `k = 4` yields non-negligible guessing advantage `2⁻⁴`, falsifying
`WordMcElieceOWCPA`. -/
private theorem not_wordMcElieceOWCPA_hamming7 : ¬ WordMcElieceOWCPA hamming7WordParams := by
  intro hM
  exact not_negligible_const (by positivity : (2⁻¹ : ℝ≥0) ^ 4 ≠ 0)
    (negligible_inv_two_pow_dim_of_wordMcElieceOWCPA hamming7WordParams hM)

/-- By `wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`, `WordNiederreiterOWCPA` also fails at
constant dimension `k = 4`. -/
private theorem not_wordNiederreiterOWCPA_hamming7 :
    ¬ WordNiederreiterOWCPA hamming7WordParams := by
  intro hN
  exact not_wordMcElieceOWCPA_hamming7
    ((wordMcElieceOWCPA_iff_wordNiederreiterOWCPA hamming7WordParams).mpr hN)

-- Negative boundary 3: weight-2 (`> t = 1`) errors lie outside the weight-1 uniform sampler
-- support.
example :
    (uniformWeightVecPMF 7 1 (by decide : 1 ≤ 7)) ![1, 1, 0, 0, 0, 0, 0] = 0 := by
  by_contra h0
  have hwt := hammingNorm_eq_of_mem_uniformWeightVecPMF (by decide : 1 ≤ 7)
    ((PMF.mem_support_iff _ _).mpr h0)
  exact (by decide : hammingNorm (![1, 1, 0, 0, 0, 0, 0] : Fin 7 → ZMod 2) ≠ 1) hwt

private theorem card_gl_zmod2 (k : ℕ) :
    Fintype.card (GL (Fin k) (ZMod 2)) = ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
  classical
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field]
  simp [ZMod.card]

-- Negative boundary 4: zero-fuel `sampleGLBits`, `samplePermList`, `mcElieceWordKeyGen`, and
-- `niederreiterWordKeyGen` fail closed to `none` (never emitting unmasked identity keys), and
-- `decrypt none` always rejects.
private example :
    ProbComp.eval (sampleGLBits 4 0) = PMF.pure none ∧
    some (permMatBits 4 (List.range 4)) ∉ (ProbComp.eval (sampleGLBits 4 0)).support ∧
    ProbComp.eval (samplePermList 7 0) = PMF.pure none ∧
    some (List.range 7) ∉ (ProbComp.eval (samplePermList 7 0)).support ∧
    ProbComp.eval (mcElieceWordKeyGen hamming7WordParams 0) = PMF.pure none ∧
    ProbComp.eval (niederreiterWordKeyGen hamming7WordParams 0) = PMF.pure none ∧
    (mcElieceWordPKE hamming7WordParams 0).decrypt none none = none ∧
    (mcElieceWordPKE hamming7WordParams 0).decrypt none (some []) = none ∧
    (niederreiterWordPKE hamming7WordParams 0).decrypt none none = none ∧
    (niederreiterWordPKE hamming7WordParams 0).decrypt none (some []) = none := by
  refine ⟨sampleGLBits_zero 4, ?_, samplePermList_zero_of_pos (by decide), ?_,
    mcElieceWordKeyGen_zero hamming7WordParams, niederreiterWordKeyGen_zero hamming7WordParams,
    rfl, rfl, rfl, rfl⟩
  · simp
  · rw [samplePermList_zero_of_pos (by decide)]; simp

-- Negative boundary 5: dimension-dependent identity caps separate the fail-closed samplers and key
-- generators from the old identity-fallback versions: `< 2⁻¹` and `< (2⁻¹) ^ (4 * 1)` beat the
-- `≥ (2⁻¹) ^ fuel` singular-matrix fallback floor on `sampleGLBits` and keygen, while `≤ 6⁻¹`
-- beats the `> 6⁻¹` (`1 / 6 + Pr[st.1 = 0] > 1 / 6`) mass the old `List.range 3` fallback put on
-- `[0, 1, 2]`.
private example :
    (ProbComp.eval (sampleGLBits 2 1) (some (permMatBits 2 (List.range 2)))).toNNReal <
      (2⁻¹ : ℝ≥0) ∧
    (ProbComp.eval (samplePermList 3 1) (some (List.range 3))).toNNReal ≤ (6 : ℝ≥0)⁻¹ ∧
    ((ProbComp.eval (mcElieceWordKeyGen hamming7WordParams 1)).toOuterMeasure
        {o | ∃ pk sk, o = some (pk, sk) ∧
          Cslib.BitString.listRow (4 * 4) 0 sk = permMatBits 4 (List.range 4)}).toNNReal <
        (2⁻¹ : ℝ≥0) ^ (4 * 1) ∧
    ((ProbComp.eval (niederreiterWordKeyGen hamming7WordParams 1)).toOuterMeasure
        {o | ∃ pk sk, o = some (pk, sk) ∧
          Cslib.BitString.listRow (3 * 3) 0 sk = permMatBits 3 (List.range 3)}).toNNReal <
        (2⁻¹ : ℝ≥0) ^ (4 * 1) := by
  have hid2 : permMatBits 2 (List.range 2) = matToBits (1 : GL (Fin 2) (ZMod 2)).val := by
    rw [← matToBits_matFromBits (length_permMatBits 2 (List.range 2)), ← permOfEquiv_one 2,
      matFromBits_permMatBits, Matrix.permMatrix_one]
    rfl
  have hgl2 :
      (ProbComp.eval (sampleGLBits 2 1) (some (permMatBits 2 (List.range 2)))).toNNReal < 2⁻¹ := by
    rw [hid2, eval_sampleGLBits_some_eq 2 1 1]
    refine (mul_le_of_le_one_left zero_le tsub_le_self).trans_lt ?_
    rw [card_gl_zmod2 2, show (∏ i : Fin 2, (2 ^ 2 - 2 ^ (i : ℕ))) = 6 by decide]
    norm_num
  have hperm3 :
      (ProbComp.eval (samplePermList 3 1) (some (List.range 3))).toNNReal ≤ (6 : ℝ≥0)⁻¹ := by
    rw [← permOfEquiv_one 3]
    refine (eval_samplePermList_some_le 3 1 1).trans_eq ?_
    rw [Fintype.card_perm, Fintype.card_fin, show Nat.factorial 3 = 6 by decide]
    norm_num
  have hmc : ((ProbComp.eval (mcElieceWordKeyGen hamming7WordParams 1)).toOuterMeasure
      {o | ∃ pk sk, o = some (pk, sk) ∧
        Cslib.BitString.listRow (4 * 4) 0 sk = permMatBits 4 (List.range 4)}).toNNReal <
      (2⁻¹ : ℝ≥0) ^ (4 * 1) := by
    refine (toOuterMeasure_mcElieceWordKeyGen_unmasked_scrambler_le hamming7WordParams
      1).trans_lt ?_
    change ((Fintype.card (GL (Fin 4) (ZMod 2)) : ℝ≥0))⁻¹ < _
    rw [card_gl_zmod2 4, show (∏ i : Fin 4, (2 ^ 4 - 2 ^ (i : ℕ))) = 20160 by decide]
    norm_num
  have hnied : ((ProbComp.eval (niederreiterWordKeyGen hamming7WordParams 1)).toOuterMeasure
      {o | ∃ pk sk, o = some (pk, sk) ∧
        Cslib.BitString.listRow (3 * 3) 0 sk = permMatBits 3 (List.range 3)}).toNNReal <
      (2⁻¹ : ℝ≥0) ^ (4 * 1) := by
    refine (toOuterMeasure_niederreiterWordKeyGen_unmasked_scrambler_le hamming7WordParams
      1).trans_lt ?_
    change ((Fintype.card (GL (Fin 3) (ZMod 2)) : ℝ≥0))⁻¹ < _
    rw [card_gl_zmod2 3, show (∏ i : Fin 3, (2 ^ 3 - 2 ^ (i : ℕ))) = 168 by decide]
    norm_num
  exact ⟨hgl2, hperm3, hmc, hnied⟩

private theorem exists_some_of_none_lt_one {α : Type} (μ : PMF (Option α))
    (h : (μ none).toNNReal < 1) : ∃ a, some a ∈ μ.support := by
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_one] at h
  exact (PMF.exists_some_ne_zero_of_none_lt_one μ h).imp fun _ => (PMF.mem_support_iff _ _).mpr

-- Positive witness: at `κ = 1`, both `mcElieceWordKeyGen` and `niederreiterWordKeyGen` emit
-- valid key pairs with positive probability (`Pr[none] ≤ 209/256 < 1`), and emitted key pairs
-- decrypt honestly encrypted messages and weight-1 errors via `mcElieceWordPKE_correct` and
-- `niederreiterWordPKE_correct`.
private example :
    (∃ pk sk, some (pk, sk) ∈ (ProbComp.eval (mcElieceWordKeyGen hamming7WordParams 1)).support ∧
      ∃ c ∈ (ProbComp.eval ((mcElieceWordPKE hamming7WordParams 1).encrypt (some pk)
        [true, false, true, true])).support,
        (mcElieceWordPKE hamming7WordParams 1).decrypt (some sk) c =
          some [true, false, true, true]) ∧
    (∃ pk sk, some (pk, sk) ∈
        (ProbComp.eval (niederreiterWordKeyGen hamming7WordParams 1)).support ∧
      ∃ s ∈ (ProbComp.eval ((niederreiterWordPKE hamming7WordParams 1).encrypt (some pk)
        [false, false, false, true, false, false, false])).support,
        (niederreiterWordPKE hamming7WordParams 1).decrypt (some sk) s =
          some [false, false, false, true, false, false, false]) := by
  have hlt1 : (3 / 4 : ℝ≥0) ^ (4 * 1) + (2⁻¹ : ℝ≥0) ^ 1 < 1 := by norm_num
  obtain ⟨⟨pkM, skM⟩, hM⟩ := exists_some_of_none_lt_one _
    ((eval_mcElieceWordKeyGen_none_le hamming7WordParams 1).trans_lt hlt1)
  obtain ⟨c, hc⟩ := (ProbComp.eval ((mcElieceWordPKE hamming7WordParams 1).encrypt (some pkM)
    [true, false, true, true])).support_nonempty
  have hM_pke : (some pkM, some skM) ∈
      (ProbComp.eval (mcElieceWordPKE hamming7WordParams 1).keyGen).support := by
    rw [mcElieceWordPKE, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨some (pkM, skM), hM, rfl⟩
  obtain ⟨⟨pkN, skN⟩, hN⟩ := exists_some_of_none_lt_one _
    ((eval_niederreiterWordKeyGen_none_le hamming7WordParams 1).trans_lt hlt1)
  obtain ⟨s, hs⟩ := (ProbComp.eval ((niederreiterWordPKE hamming7WordParams 1).encrypt (some pkN)
    [false, false, false, true, false, false, false])).support_nonempty
  have hN_pke : (some pkN, some skN) ∈
      (ProbComp.eval (niederreiterWordPKE hamming7WordParams 1).keyGen).support := by
    rw [niederreiterWordPKE, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨some (pkN, skN), hN, rfl⟩
  exact ⟨⟨pkM, skM, hM, c, hc, mcElieceWordPKE_correct hamming7WordParams 1 hM_pke rfl hc⟩,
    ⟨pkN, skN, hN, s, hs, niederreiterWordPKE_correct hamming7WordParams 1 hN_pke rfl rfl hs⟩⟩

-- Concrete `[7, 4, 3]` Hamming word-level boundary checks: exact-length/exact-weight acceptance
-- for `niederreiterWordEncrypt`, and rejection of truncated/suffixed keys, stride-confusion
-- oversized ciphertexts/messages/syndromes, empty inputs, and wrong Hamming weights (`0` and `2`).
private example :
    let pkM := matToBits (mcEliecePubKey S7 G7 P7)
    let skM := rightInverseBits 4 4 (matToBits S7) ++ permMatBits 7 (permOfEquiv P7)
    let ctM := vecXorBits (vecMatBits 4 7 pkM [true, false, true, true])
      [false, false, false, true, false, false, false]
    let pkN := matToBits (niederreiterPubKey M7 H7 P7)
    let skN := rightInverseBits 3 3 (matToBits M7) ++ permMatBits 7 (permOfEquiv P7)
    let synN := wordHash 3 pkN [false, false, false, true, false, false, false]
    mcElieceWordEncrypt hamming7WordParams 1 (pkM ++ [false]) [true, false, true, true] =
      pure none ∧
    mcElieceWordEncrypt hamming7WordParams 1 pkM (List.replicate 28 false ++ [true]) = pure none ∧
    mcElieceWordDecrypt hamming7WordParams 1 (skM ++ [false]) ctM = none ∧
    mcElieceWordDecrypt hamming7WordParams 1 (skM.take 64) ctM = none ∧
    mcElieceWordDecrypt hamming7WordParams 1 skM [] = none ∧
    mcElieceWordDecrypt hamming7WordParams 1 skM (List.replicate 49 false ++ [true]) = none ∧
    niederreiterWordEncrypt hamming7WordParams 1 pkN
        [false, false, false, true, false, false, false] = pure (some synN) ∧
    niederreiterWordEncrypt hamming7WordParams 1 (pkN ++ [false])
        [false, false, false, true, false, false, false] = pure none ∧
    niederreiterWordEncrypt hamming7WordParams 1 pkN [] = pure none ∧
    niederreiterWordEncrypt hamming7WordParams 1 pkN (List.replicate 7 false) = pure none ∧
    niederreiterWordEncrypt hamming7WordParams 1 pkN
        [true, true, false, false, false, false, false] = pure none ∧
    niederreiterWordEncrypt hamming7WordParams 1 pkN (List.replicate 21 false ++ [true]) =
      pure none ∧
    niederreiterWordDecrypt hamming7WordParams 1 (skN ++ [false]) synN = none ∧
    niederreiterWordDecrypt hamming7WordParams 1 (skN.take 57) synN = none ∧
    niederreiterWordDecrypt hamming7WordParams 1 skN [] = none ∧
    niederreiterWordDecrypt hamming7WordParams 1 skN (List.replicate 3 false) = none ∧
    niederreiterWordDecrypt hamming7WordParams 1 skN (List.replicate 9 false ++ [true]) = none := by
  intro pkM skM ctM pkN skN synN
  have hpkM : pkM.length = 28 := length_matToBits _
  have hskM : skM.length = 65 := by
    simp only [skM, List.length_append, length_rightInverseBits, length_permMatBits]
  have hpkN : pkN.length = 21 := length_matToBits _
  have hskN : skN.length = 58 := by
    simp only [skN, List.length_append, length_rightInverseBits, length_permMatBits]
  have hzeroN :
      niederreiterWordDecrypt hamming7WordParams 1 skN (List.replicate 3 false) = none := by
    have hwh : wordHash 3 (Cslib.BitString.listRow (3 * 3) 0 skN) (List.replicate 3 false) =
        [false, false, false] := wordHash_replicate_false 3 3 _
    have hrow : Cslib.BitString.listRow 7 0 [false, false, false, false, false, false, false] =
        List.replicate 7 false := by decide
    simp only [niederreiterWordDecrypt, hamming7WordParams, hskN, List.length_replicate,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, hwh, hamming7SynDecodeWord, hamming7SynTable,
      List.lookup, Option.bind_some, hrow, vecMatBits_replicate_false, List.count_replicate]
    rfl
  exact ⟨by simp [mcElieceWordEncrypt, hamming7WordParams, hpkM],
    by simp [mcElieceWordEncrypt, hamming7WordParams],
    by simp [mcElieceWordDecrypt, hamming7WordParams, hskM],
    by simp [mcElieceWordDecrypt, hamming7WordParams, hskM],
    by simp [mcElieceWordDecrypt, hamming7WordParams],
    by simp [mcElieceWordDecrypt, hamming7WordParams],
    by simp [niederreiterWordEncrypt, hamming7WordParams, hpkN, synN],
    by simp [niederreiterWordEncrypt, hamming7WordParams, hpkN],
    by simp [niederreiterWordEncrypt, hamming7WordParams],
    by simp [niederreiterWordEncrypt, hamming7WordParams],
    by simp [niederreiterWordEncrypt, hamming7WordParams],
    by simp [niederreiterWordEncrypt, hamming7WordParams],
    by simp [niederreiterWordDecrypt, hamming7WordParams, hskN],
    by simp [niederreiterWordDecrypt, hamming7WordParams, hskN],
    by simp [niederreiterWordDecrypt, hamming7WordParams],
    hzeroN,
    by simp [niederreiterWordDecrypt, hamming7WordParams]⟩

end OWCPAWitnesses

/-! ### Growing-dimension randomized multi-code `WordCodeParams` witness -/

section RandomizedMultiCodeWitness

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped ENNReal NNReal

private def blockMixGenRow (m : ℕ) (td : List Bool) (i : ℕ) : List Bool :=
  (List.range m).flatMap fun b =>
    if b == i then [true, true, true, td.getD i false] else [false, false, false, false]

private def blockMixGenBits (m : ℕ) (td : List Bool) : List Bool :=
  (List.range m).flatMap (blockMixGenRow m td)

private def blockMixParityRow0 (m blk : ℕ) : List Bool :=
  (List.range m).flatMap fun b =>
    if b == blk then [true, true, false, false] else [false, false, false, false]

private def blockMixParityRow1 (m blk : ℕ) : List Bool :=
  (List.range m).flatMap fun b =>
    if b == blk then [true, false, true, false] else [false, false, false, false]

private def blockMixParityRow2 (m : ℕ) (td : List Bool) (blk : ℕ) : List Bool :=
  (List.range m).flatMap fun b =>
    if b == blk then [td.getD blk false, false, false, true] else [false, false, false, false]

private def blockMixParityBits (m : ℕ) (td : List Bool) : List Bool :=
  (List.range m).flatMap fun blk =>
    blockMixParityRow0 m blk ++ blockMixParityRow1 m blk ++ blockMixParityRow2 m td blk

private def blockMixDecodeWord (κ : ℕ) (td y : List Bool) : Option (List Bool) :=
  some <| (List.range (κ + 1)).map fun i =>
    let v0 := y.getD (4 * i) false
    let v1 := y.getD (4 * i + 1) false
    let v2 := y.getD (4 * i + 2) false
    let v3 := y.getD (4 * i + 3) false
    if td.getD i false then (if v0 == v3 then v0 else v1)
    else (if v0 == v1 then v0 else v2)

private def blockMixSynDecodeWord (κ : ℕ) (td s : List Bool) : Option (List Bool) :=
  some <| (List.range (κ + 1)).flatMap fun blk =>
    let s0 := s.getD (3 * blk) false
    let s1 := s.getD (3 * blk + 1) false
    let s2 := s.getD (3 * blk + 2) false
    let b := td.getD blk false
    [ s0 && s1 && (if b then s2 else !s2),
      s0 && !s1 && !s2,
      !s0 && s1 && !s2,
      !s0 && !s1 && s2 ]

private noncomputable def blockMixCodeGen (κ : ℕ) : ProbComp WordCodeSample := do
  let td ← Cslib.BitString.sampleList (κ + 1)
  return ⟨blockMixGenBits (κ + 1) td, blockMixParityBits (κ + 1) td, td⟩

private theorem length_flatMap_const {α : Type} (l : List α) (f : α → List Bool) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih fun x hx => hf x (List.mem_cons_of_mem _ hx)]
    ring

private theorem length_blockMixGenRow (m : ℕ) (td : List Bool) (i : ℕ) :
    (blockMixGenRow m td i).length = 4 * m := by
  rw [blockMixGenRow, length_flatMap_const _ _ 4 (fun b _ => by by_cases hb : b == i <;> simp [hb]),
    List.length_range, Nat.mul_comm]

private theorem length_blockMixGenBits (m : ℕ) (td : List Bool) :
    (blockMixGenBits m td).length = m * (4 * m) := by
  rw [blockMixGenBits, length_flatMap_const _ _ (4 * m) (fun i _ => length_blockMixGenRow m td i),
    List.length_range]

private theorem length_blockMixParityRow0 (m blk : ℕ) :
    (blockMixParityRow0 m blk).length = 4 * m := by
  rw [blockMixParityRow0,
    length_flatMap_const _ _ 4 (fun b _ => by by_cases hb : b == blk <;> simp [hb]),
    List.length_range, Nat.mul_comm]

private theorem length_blockMixParityRow1 (m blk : ℕ) :
    (blockMixParityRow1 m blk).length = 4 * m := by
  rw [blockMixParityRow1,
    length_flatMap_const _ _ 4 (fun b _ => by by_cases hb : b == blk <;> simp [hb]),
    List.length_range, Nat.mul_comm]

private theorem length_blockMixParityRow2 (m : ℕ) (td : List Bool) (blk : ℕ) :
    (blockMixParityRow2 m td blk).length = 4 * m := by
  rw [blockMixParityRow2,
    length_flatMap_const _ _ 4 (fun b _ => by by_cases hb : b == blk <;> simp [hb]),
    List.length_range, Nat.mul_comm]

private theorem length_blockMixParityBits (m : ℕ) (td : List Bool) :
    (blockMixParityBits m td).length = 3 * m * (4 * m) := by
  rw [blockMixParityBits, length_flatMap_const _ _ (3 * (4 * m)) (fun blk _ => by
    simp only [List.length_append, length_blockMixParityRow0, length_blockMixParityRow1,
      length_blockMixParityRow2]
    ring), List.length_range]
  ring

private theorem getD_flatMap_const4 {m : ℕ} (f : ℕ → List Bool)
    (hf : ∀ b < m, (f b).length = 4) {j : ℕ} (hj : j < 4 * m) :
    ((List.range m).flatMap f).getD j false = (f (j / 4)).getD (j % 4) false := by
  have hdiv : j / 4 < m := by omega
  have hmod : j % 4 < 4 := by omega
  have hrow : Cslib.BitString.listRow 4 (j / 4) ((List.range m).flatMap f) = f (j / 4) := by
    simpa [hdiv] using Cslib.BitString.listRow_flatMap_append (α := ℕ) (width := 4) f
      (List.range m) (fun b hb => hf b (List.mem_range.mp hb)) [] (j / 4) (by simpa using hdiv)
  have hget := Cslib.BitString.getD_listRow (width := 4) (row := j / 4)
    (word := (List.range m).flatMap f) hmod
  rw [hrow, show (j / 4) * 4 + j % 4 = j by omega] at hget
  exact hget.symm

private theorem matFromBits_apply_test {r c : ℕ} (w : List Bool) (i : Fin r) (j : Fin c) :
    matFromBits r c w i j = if w.getD (i.val * c + j.val) false then 1 else 0 := by
  rw [matFromBits, Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry,
    Cslib.BitString.listRow_eq_ofFn 1 (⟨i.val * c + j.val, Nat.lt_succ_self _⟩ : Fin _),
    List.ofFn_succ, List.ofFn_zero]
  simp only [Cslib.BitString.block, Cslib.BitString.ofList, finProdFinEquiv, Equiv.coe_fn_mk,
    Fin.val_mk, Fin.val_zero, zero_add, one_mul]
  cases w.getD (i.val * c + j.val) false
  · decide
  · decide

private theorem blockMixG_apply (m : ℕ) (td : List Bool) (i : Fin m) (j : Fin (4 * m)) :
    matFromBits m (4 * m) (blockMixGenBits m td) i j =
      if j.val / 4 = i.val ∧ (j.val % 4 ≠ 3 ∨ td.getD i.val false = true) then 1 else 0 := by
  rw [matFromBits_apply_test]
  have hrow : Cslib.BitString.listRow (4 * m) i.val (blockMixGenBits m td) =
      blockMixGenRow m td i.val := by
    simpa [blockMixGenBits] using Cslib.BitString.listRow_flatMap_append (α := ℕ) (width := 4 * m)
      (blockMixGenRow m td) (List.range m)
      (fun b _ => length_blockMixGenRow m td b) [] i.val (by simp)
  have hget := Cslib.BitString.getD_listRow (width := 4 * m) (row := i.val)
    (word := blockMixGenBits m td) j.isLt
  rw [hrow] at hget
  rw [← hget, blockMixGenRow, getD_flatMap_const4 _ (fun b _ => by by_cases h : b == i.val <;>
    simp [h]) j.isLt]
  have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  by_cases hq : j.val / 4 = i.val
  · simp only [hq, beq_self_eq_true, ↓reduceIte, true_and]
    rcases hm with h | h | h | h <;> simp [h]
  · rcases hm with h | h | h | h <;> simp [hq, h]

private theorem blockMixH_apply (m : ℕ) (td : List Bool) (a : Fin (3 * m)) (j : Fin (4 * m)) :
    matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j =
      if j.val / 4 = a.val / 3 ∧
        ((a.val % 3 = 0 ∧ (j.val % 4 = 0 ∨ j.val % 4 = 1)) ∨
         (a.val % 3 = 1 ∧ (j.val % 4 = 0 ∨ j.val % 4 = 2)) ∨
         (a.val % 3 = 2 ∧ (j.val % 4 = 3 ∨
           (td.getD (a.val / 3) false = true ∧ j.val % 4 = 0)))) then 1 else 0 := by
  rw [matFromBits_apply_test]
  have hlen0 := length_blockMixParityRow0 m (a.val / 3)
  have hlen1 := length_blockMixParityRow1 m (a.val / 3)
  have hblk_lt : a.val / 3 < m := by omega
  have hblk_row : Cslib.BitString.listRow (3 * (4 * m)) (a.val / 3) (blockMixParityBits m td) =
      blockMixParityRow0 m (a.val / 3) ++ blockMixParityRow1 m (a.val / 3) ++
        blockMixParityRow2 m td (a.val / 3) := by
    simpa [blockMixParityBits, hblk_lt] using Cslib.BitString.listRow_flatMap_append
      (α := ℕ) (width := 3 * (4 * m))
      (fun blk => blockMixParityRow0 m blk ++ blockMixParityRow1 m blk ++
        blockMixParityRow2 m td blk) (List.range m)
      (fun blk _ => by
        simp only [List.length_append, length_blockMixParityRow0, length_blockMixParityRow1,
          length_blockMixParityRow2]
        ring) [] (a.val / 3) (by simpa using hblk_lt)
  have hoff : a.val * (4 * m) + j.val =
      (a.val / 3) * (3 * (4 * m)) + (a.val % 3 * (4 * m) + j.val) := by
    have := (Nat.div_add_mod a.val 3).symm
    nlinarith
  have hrem_lt : a.val % 3 * (4 * m) + j.val < 3 * (4 * m) := by
    have : a.val % 3 ≤ 2 := by omega
    nlinarith [j.isLt]
  have hget := Cslib.BitString.getD_listRow (width := 3 * (4 * m)) (row := a.val / 3)
    (word := blockMixParityBits m td) hrem_lt
  rw [hblk_row] at hget
  rw [hoff, ← hget]
  have hmod3 : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
  have hmod4 : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  have hrow4 (p : List Bool) (hp : p.length = 4) :
      ((List.range m).flatMap fun b => if b == a.val / 3 then p else
        [false, false, false, false]).getD j.val false =
        if j.val / 4 = a.val / 3 then p.getD (j.val % 4) false else false := by
    rw [getD_flatMap_const4 _ (fun b _ => by by_cases h : b == a.val / 3 <;> simp [h, hp]) j.isLt]
    by_cases hq : j.val / 4 = a.val / 3
    · simp [hq]
    · rcases hmod4 with h | h | h | h <;> simp [hq, h]
  rcases hmod3 with hr | hr | hr
  · rw [hr, zero_mul, zero_add, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (Nat.lt_of_lt_of_eq j.isLt hlen0.symm),
      ← List.getD_eq_getElem?_getD, blockMixParityRow0, hrow4 _ rfl]
    by_cases hq : j.val / 4 = a.val / 3 <;> rcases hmod4 with h | h | h | h <;> simp [hq, h]
  · rw [hr, one_mul, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega), hlen0, Nat.add_sub_cancel_left,
      List.getElem?_append_left (Nat.lt_of_lt_of_eq j.isLt hlen1.symm),
      ← List.getD_eq_getElem?_getD, blockMixParityRow1, hrow4 _ rfl]
    by_cases hq : j.val / 4 = a.val / 3 <;> rcases hmod4 with h | h | h | h <;> simp [hq, h]
  · have hlen01 : (blockMixParityRow0 m (a.val / 3) ++
        blockMixParityRow1 m (a.val / 3)).length = 4 * m + 4 * m := by
      rw [List.length_append, hlen0, hlen1]
    rw [hr, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen01,
      show 2 * (4 * m) + j.val - (4 * m + 4 * m) = j.val by omega,
      ← List.getD_eq_getElem?_getD, blockMixParityRow2, hrow4 _ rfl]
    by_cases hq : j.val / 4 = a.val / 3 <;> rcases hmod4 with h | h | h | h <;> simp [hq, h]

private theorem sum_blockMixH_row (m : ℕ) (td : List Bool) (a : Fin (3 * m))
    (v : Fin (4 * m) → ZMod 2) :
    ∑ j : Fin (4 * m), matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j * v j =
      let blk := a.val / 3
      let v0 := v ⟨4 * blk, by omega⟩
      if a.val % 3 = 0 then v0 + v ⟨4 * blk + 1, by omega⟩
      else if a.val % 3 = 1 then v0 + v ⟨4 * blk + 2, by omega⟩
      else (if td.getD blk false = true then v0 else 0) + v ⟨4 * blk + 3, by omega⟩ := by
  let blk := a.val / 3
  let j0 : Fin (4 * m) := ⟨4 * blk, by omega⟩
  let j1 : Fin (4 * m) := ⟨4 * blk + 1, by omega⟩
  let j2 : Fin (4 * m) := ⟨4 * blk + 2, by omega⟩
  let j3 : Fin (4 * m) := ⟨4 * blk + 3, by omega⟩
  let S : Finset (Fin (4 * m)) := {j0, j1, j2, j3}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · have hsum4 : ∑ j ∈ S, matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j * v j =
        matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j0 * v j0 +
        matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j1 * v j1 +
        matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j2 * v j2 +
        matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j3 * v j3 := by
      have h01 : j0 ≠ j1 := Fin.ne_of_val_ne (show 4 * blk ≠ 4 * blk + 1 by omega)
      have h02 : j0 ≠ j2 := Fin.ne_of_val_ne (show 4 * blk ≠ 4 * blk + 2 by omega)
      have h03 : j0 ≠ j3 := Fin.ne_of_val_ne (show 4 * blk ≠ 4 * blk + 3 by omega)
      have h12 : j1 ≠ j2 := Fin.ne_of_val_ne (show 4 * blk + 1 ≠ 4 * blk + 2 by omega)
      have h13 : j1 ≠ j3 := Fin.ne_of_val_ne (show 4 * blk + 1 ≠ 4 * blk + 3 by omega)
      have h23 : j2 ≠ j3 := Fin.ne_of_val_ne (show 4 * blk + 2 ≠ 4 * blk + 3 by omega)
      simp [S, Finset.sum_insert, h01, h02, h03, h12, h13, h23, add_assoc]
    rw [hsum4]
    have hj0d : j0.val / 4 = blk ∧ j0.val % 4 = 0 :=
      ⟨show (4 * blk) / 4 = blk by omega, show (4 * blk) % 4 = 0 by omega⟩
    have hj1d : j1.val / 4 = blk ∧ j1.val % 4 = 1 :=
      ⟨show (4 * blk + 1) / 4 = blk by omega, show (4 * blk + 1) % 4 = 1 by omega⟩
    have hj2d : j2.val / 4 = blk ∧ j2.val % 4 = 2 :=
      ⟨show (4 * blk + 2) / 4 = blk by omega, show (4 * blk + 2) % 4 = 2 by omega⟩
    have hj3d : j3.val / 4 = blk ∧ j3.val % 4 = 3 :=
      ⟨show (4 * blk + 3) / 4 = blk by omega, show (4 * blk + 3) % 4 = 3 by omega⟩
    have hmod3 : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
    rcases hmod3 with hr | hr | hr <;>
      simp [blockMixH_apply, blk, hj0d.1, hj0d.2, hj1d.1, hj1d.2, hj2d.1, hj2d.2, hj3d.1, hj3d.2,
        hr, j0, j1, j2, j3]
  · intro j _ hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne : j.val / 4 ≠ blk := by
      intro hdiv
      have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
      rcases hm with h0 | h1 | h2 | h3
      · exact hj.1 (Fin.ext (show j.val = 4 * blk by omega))
      · exact hj.2.1 (Fin.ext (show j.val = 4 * blk + 1 by omega))
      · exact hj.2.2.1 (Fin.ext (show j.val = 4 * blk + 2 by omega))
      · exact hj.2.2.2 (Fin.ext (show j.val = 4 * blk + 3 by omega))
    simp [blockMixH_apply, blk, hne]

private theorem blockMix_orth (m : ℕ) (td : List Bool) :
    matFromBits m (4 * m) (blockMixGenBits m td) *
      (matFromBits (3 * m) (4 * m) (blockMixParityBits m td)).transpose = 0 := by
  ext i a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hswap : ∑ j : Fin (4 * m),
      matFromBits m (4 * m) (blockMixGenBits m td) i j *
        (matFromBits (3 * m) (4 * m) (blockMixParityBits m td)).transpose j a =
      ∑ j : Fin (4 * m),
        matFromBits (3 * m) (4 * m) (blockMixParityBits m td) a j *
          matFromBits m (4 * m) (blockMixGenBits m td) i j :=
    Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [hswap, sum_blockMixH_row]
  dsimp only
  have hdiv0 : (4 * (a.val / 3)) / 4 = a.val / 3 := by omega
  have hdiv1 : (4 * (a.val / 3) + 1) / 4 = a.val / 3 := by omega
  have hdiv2 : (4 * (a.val / 3) + 2) / 4 = a.val / 3 := by omega
  have hdiv3 : (4 * (a.val / 3) + 3) / 4 = a.val / 3 := by omega
  have hmod0 : (4 * (a.val / 3)) % 4 = 0 := by omega
  have hmod1 : (4 * (a.val / 3) + 1) % 4 = 1 := by omega
  have hmod2 : (4 * (a.val / 3) + 2) % 4 = 2 := by omega
  have hmod3 : (4 * (a.val / 3) + 3) % 4 = 3 := by omega
  have hmod : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · simp only [hr, ↓reduceIte, blockMixG_apply, hdiv0, hdiv1, hmod0, hmod1,
      eq_true (by decide : (0 : ℕ) ≠ 3), eq_true (by decide : (1 : ℕ) ≠ 3), true_or, and_true]
    exact CharTwo.add_self_eq_zero (if a.val / 3 = i.val then (1 : ZMod 2) else 0)
  · simp only [hr, one_ne_zero, ↓reduceIte, blockMixG_apply, hdiv0, hdiv2, hmod0, hmod2,
      eq_true (by decide : (0 : ℕ) ≠ 3), eq_true (by decide : (2 : ℕ) ≠ 3), true_or, and_true]
    exact CharTwo.add_self_eq_zero (if a.val / 3 = i.val then (1 : ZMod 2) else 0)
  · simp only [hr, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      blockMixG_apply, hdiv0, hdiv3, hmod0, hmod3, eq_true (by decide : (0 : ℕ) ≠ 3),
      ne_eq, not_true_eq_false, true_or, false_or, and_true]
    by_cases hq : a.val / 3 = i.val
    · rw [hq]
      simp only [true_and]
      exact CharTwo.add_self_eq_zero (if td.getD i.val false = true then (1 : ZMod 2) else 0)
    · simp [hq]

private theorem blockMix_rankH (m : ℕ) (td : List Bool) :
    (matFromBits (3 * m) (4 * m) (blockMixParityBits m td)).rank = 3 * m := by
  let Q : Matrix (Fin (4 * m)) (Fin (3 * m)) (ZMod 2) :=
    Matrix.of fun j b => if j.val = 4 * (b.val / 3) + 1 + b.val % 3 then 1 else 0
  refine rank_eq_of_right_inv _ Q ?_
  ext a b
  rw [Matrix.mul_apply, sum_blockMixH_row, Matrix.one_apply]
  dsimp only
  have h0 : 4 * (a.val / 3) ≠ 4 * (b.val / 3) + 1 + b.val % 3 := by omega
  have hmod : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · have h1 : 4 * (a.val / 3) + 1 = 4 * (b.val / 3) + 1 + b.val % 3 ↔ a = b :=
      ⟨fun h => Fin.ext (by omega), fun h => h ▸ by omega⟩
    simp [Q, hr, h0, h1]
  · have h2 : 4 * (a.val / 3) + 2 = 4 * (b.val / 3) + 1 + b.val % 3 ↔ a = b :=
      ⟨fun h => Fin.ext (by omega), fun h => h ▸ by omega⟩
    simp [Q, hr, h0, h2]
  · have h3 : 4 * (a.val / 3) + 3 = 4 * (b.val / 3) + 1 + b.val % 3 ↔ a = b :=
      ⟨fun h => Fin.ext (by omega), fun h => h ▸ by omega⟩
    simp [Q, hr, h0, h3]

private def blockMixDecode (κ : ℕ) (td : List Bool) (y : Fin (4 * (κ + 1)) → ZMod 2) :
    Option (Fin (κ + 1) → ZMod 2) :=
  (blockMixDecodeWord κ td (Cslib.BitString.zmodToBits y)).map
    (Cslib.BitString.bitsToZMod (κ + 1))

private def blockMixSynDecode (κ : ℕ) (td : List Bool) (s : Fin (3 * (κ + 1)) → ZMod 2) :
    Option (Fin (4 * (κ + 1)) → ZMod 2) :=
  (blockMixSynDecodeWord κ td (Cslib.BitString.zmodToBits s)).map
    (Cslib.BitString.bitsToZMod (4 * (κ + 1)))

private theorem getD_zmodToBits {n : ℕ} (v : Fin n → ZMod 2) {j : ℕ} (hj : j < n) :
    (Cslib.BitString.zmodToBits v).getD j false = decide (v ⟨j, hj⟩ = 1) := by
  have h1 := congrFun (Cslib.BitString.bitsToZMod_zmodToBits v) ⟨j, hj⟩
  dsimp only [Cslib.BitString.bitsToZMod] at h1
  cases hb : (Cslib.BitString.zmodToBits v).getD j false
  · rw [hb, Cslib.BitString.bitEquiv_symm_false] at h1
    rw [← h1]
    rfl
  · rw [hb, Cslib.BitString.bitEquiv_symm_true] at h1
    rw [← h1]
    rfl

private theorem bitsToZMod_map_range {n : ℕ} (f : ℕ → Bool) (i : Fin n) :
    Cslib.BitString.bitsToZMod n ((List.range n).map f) i = if f i.val then 1 else 0 := by
  simp only [Cslib.BitString.bitsToZMod, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  cases f i.val
  · exact Cslib.BitString.bitEquiv_symm_false
  · exact Cslib.BitString.bitEquiv_symm_true

private theorem blockMix_err_pair {κ : ℕ} {e : Fin (4 * (κ + 1)) → ZMod 2}
    (he : hammingNorm e ≤ 1) {blk : ℕ} (hblk : blk < κ + 1) (p q : Fin 4) (hpq : p ≠ q) :
    e ⟨4 * blk + p.val, by omega⟩ = 0 ∨ e ⟨4 * blk + q.val, by omega⟩ = 0 := by
  have hij : (⟨4 * blk + p.val, by omega⟩ : Fin (4 * (κ + 1))) ≠ ⟨4 * blk + q.val, by omega⟩ :=
    Fin.ne_of_val_ne (show 4 * blk + p.val ≠ 4 * blk + q.val by
      have : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      omega)
  exact or_iff_not_imp_left.mpr fun hi => not_not.mp fun hj =>
    hij (Finset.card_le_one.mp he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))

private theorem blockMix_hdec (κ : ℕ) (td : List Bool) :
    IsBoundedDecoder (matFromBits (κ + 1) (4 * (κ + 1)) (blockMixGenBits (κ + 1) td)) 1
      (blockMixDecode κ td) := by
  intro m e he
  let G := matFromBits (κ + 1) (4 * (κ + 1)) (blockMixGenBits (κ + 1) td)
  have hmul (j : Fin (4 * (κ + 1))) :
      (Matrix.vecMul m G) j =
        if j.val % 4 ≠ 3 ∨ td.getD (j.val / 4) false = true then
          m ⟨j.val / 4, by omega⟩
        else 0 := by
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single ⟨j.val / 4, by omega⟩]
    · simp only [G, blockMixG_apply, true_and]
      split_ifs <;> simp
    · intro i _ hi
      have hne : j.val / 4 ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [G, blockMixG_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [blockMixDecode, blockMixDecodeWord, Option.map_some]
  apply congrArg some
  funext i
  rw [bitsToZMod_map_range]
  have hv (p : ℕ) (hp : p < 4) :
      (Cslib.BitString.zmodToBits (Matrix.vecMul m G + e)).getD (4 * i.val + p) false =
        decide ((if p ≠ 3 ∨ td.getD i.val false = true then m i else 0) +
          e ⟨4 * i.val + p, by omega⟩ = 1) := by
    rw [getD_zmodToBits _ (by omega : 4 * i.val + p < 4 * (κ + 1)), Pi.add_apply, hmul]
    simp [show (4 * i.val + p) / 4 = i.val by omega, show (4 * i.val + p) % 4 = p by omega]
  have hv0 := hv 0 (by decide)
  have hv1 := hv 1 (by decide)
  have hv2 := hv 2 (by decide)
  have hv3 := hv 3 (by decide)
  simp only [Nat.add_zero, show (0 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 3 by decide,
    show (2 : ℕ) ≠ 3 by decide, ne_eq, not_true_eq_false, false_or] at hv0 hv1 hv2 hv3
  dsimp only
  rw [hv0, hv1, hv2, hv3]
  have hdec4 : ∀ (b : Bool) (x e0 e1 e2 e3 : ZMod 2),
      (e0 = 0 ∨ e1 = 0) → (e0 = 0 ∨ e2 = 0) → (e0 = 0 ∨ e3 = 0) → (e1 = 0 ∨ e2 = 0) →
      (e1 = 0 ∨ e3 = 0) →
      (if (if b then
          (if (decide (x + e0 = 1) == decide ((if b = true then x else 0) + e3 = 1)) then
            decide (x + e0 = 1) else decide (x + e1 = 1))
        else (if (decide (x + e0 = 1) == decide (x + e1 = 1)) then
          decide (x + e0 = 1) else decide (x + e2 = 1))) then (1 : ZMod 2) else 0) = x := by
    decide
  exact hdec4 (td.getD i.val false) (m i) _ _ _ _
    (blockMix_err_pair he i.isLt 0 1 (by decide)) (blockMix_err_pair he i.isLt 0 2 (by decide))
    (blockMix_err_pair he i.isLt 0 3 (by decide)) (blockMix_err_pair he i.isLt 1 2 (by decide))
    (blockMix_err_pair he i.isLt 1 3 (by decide))

private theorem blockMix_hsyn (κ : ℕ) (td : List Bool) :
    IsSyndromeDecoder (matFromBits (3 * (κ + 1)) (4 * (κ + 1)) (blockMixParityBits (κ + 1) td)) 1
      (blockMixSynDecode κ td) := by
  intro e he
  let H := matFromBits (3 * (κ + 1)) (4 * (κ + 1)) (blockMixParityBits (κ + 1) td)
  rw [blockMixSynDecode, blockMixSynDecodeWord, Option.map_some]
  apply congrArg some
  funext j
  let blk := j.val / 4
  have hblk : blk < κ + 1 := by omega
  have hs0 : Cslib.Code.syndrome H e ⟨3 * blk, by omega⟩ =
      e ⟨4 * blk, by omega⟩ + e ⟨4 * blk + 1, by omega⟩ := by
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, sum_blockMixH_row]
    simp [show (3 * blk) / 3 = blk by omega, show (3 * blk) % 3 = 0 by omega]
  have hs1 : Cslib.Code.syndrome H e ⟨3 * blk + 1, by omega⟩ =
      e ⟨4 * blk, by omega⟩ + e ⟨4 * blk + 2, by omega⟩ := by
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, sum_blockMixH_row]
    simp [show (3 * blk + 1) / 3 = blk by omega, show (3 * blk + 1) % 3 = 1 by omega]
  have hs2 : Cslib.Code.syndrome H e ⟨3 * blk + 2, by omega⟩ =
      (if td.getD blk false = true then e ⟨4 * blk, by omega⟩ else 0) +
        e ⟨4 * blk + 3, by omega⟩ := by
    rw [Cslib.Code.syndrome_eq, Matrix.mulVec, dotProduct, sum_blockMixH_row]
    simp [show (3 * blk + 2) / 3 = blk by omega, show (3 * blk + 2) % 3 = 2 by omega]
  rw [Cslib.BitString.bitsToZMod, getD_flatMap_const4 _ (fun _ _ => rfl) j.isLt]
  dsimp only [H] at hs0 hs1 hs2
  simp only [show j.val / 4 = blk from rfl, getD_zmodToBits _ (by omega : 3 * blk < 3 * (κ + 1)),
    getD_zmodToBits _ (by omega : 3 * blk + 1 < 3 * (κ + 1)),
    getD_zmodToBits _ (by omega : 3 * blk + 2 < 3 * (κ + 1)), hs0, hs1, hs2]
  have hbit : ∀ b : Bool, Cslib.BitString.bitEquiv.symm b = if b then (1 : ZMod 2) else 0 := by
    decide
  rw [hbit]
  have hsyn4 : ∀ (tb : Bool) (r : Fin 4) (e0 e1 e2 e3 : ZMod 2),
      (e0 = 0 ∨ e1 = 0) → (e0 = 0 ∨ e2 = 0) → (e0 = 0 ∨ e3 = 0) →
      (e1 = 0 ∨ e2 = 0) → (e1 = 0 ∨ e3 = 0) → (e2 = 0 ∨ e3 = 0) →
      (if (let s0 := decide (e0 + e1 = 1)
           let s1 := decide (e0 + e2 = 1)
           let s2 := decide ((if tb = true then e0 else 0) + e3 = 1)
           [ s0 && s1 && (if tb then s2 else !s2), s0 && !s1 && !s2, !s0 && s1 && !s2,
             !s0 && !s1 && s2 ].getD r.val false) then (1 : ZMod 2) else 0) =
        if r.val = 0 then e0 else if r.val = 1 then e1 else if r.val = 2 then e2 else e3 := by
    decide
  rw [hsyn4 (td.getD blk false) ⟨j.val % 4, by omega⟩
    (e ⟨4 * blk, by omega⟩) (e ⟨4 * blk + 1, by omega⟩)
    (e ⟨4 * blk + 2, by omega⟩) (e ⟨4 * blk + 3, by omega⟩)
    (blockMix_err_pair he hblk 0 1 (by decide)) (blockMix_err_pair he hblk 0 2 (by decide))
    (blockMix_err_pair he hblk 0 3 (by decide)) (blockMix_err_pair he hblk 1 2 (by decide))
    (blockMix_err_pair he hblk 1 3 (by decide)) (blockMix_err_pair he hblk 2 3 (by decide))]
  have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simpa [h0] using congrArg e (Fin.ext (show 4 * blk = j.val by omega))
  · simpa [h1] using congrArg e (Fin.ext (show 4 * blk + 1 = j.val by omega))
  · simpa [h2] using congrArg e (Fin.ext (show 4 * blk + 2 = j.val by omega))
  · simpa [h3] using congrArg e (Fin.ext (show 4 * blk + 3 = j.val by omega))

private def blockMixFiniteCode (κ : ℕ) (td : List Bool) :
    FiniteCode (κ + 1) (3 * (κ + 1)) (4 * (κ + 1)) where
  G := matFromBits (κ + 1) (4 * (κ + 1)) (blockMixGenBits (κ + 1) td)
  H := matFromBits (3 * (κ + 1)) (4 * (κ + 1)) (blockMixParityBits (κ + 1) td)
  t := 1
  decode := blockMixDecode κ td
  synDecode := blockMixSynDecode κ td
  orth := blockMix_orth (κ + 1) td
  rankH := blockMix_rankH (κ + 1) td
  dim_add := by omega
  hdec := blockMix_hdec κ td
  hsyn := blockMix_hsyn κ td

private theorem blockMixCodeGen_ppt :
    IsPPTOn encUnary encWordCodeSample blockMixCodeGen := by
  unfold blockMixCodeGen blockMixGenBits blockMixGenRow blockMixParityBits
    blockMixParityRow0 blockMixParityRow1 blockMixParityRow2
  realize_ppt

private theorem blockMixDecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, y⟩ => blockMixDecodeWord κ td y)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold blockMixDecodeWord
  realize_ppt

private theorem blockMixSynDecodeWord_poly :
    ComputableInPolyTime (fun ⟨κ, td, s⟩ => blockMixSynDecodeWord κ td s)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold blockMixSynDecodeWord
  realize_ppt

private theorem blockMixCodeGen_valid (κ : ℕ) (sample : WordCodeSample)
    (hsample : sample ∈ (ProbComp.eval (blockMixCodeGen κ)).support) :
    sample.trapdoor.length = κ + 1 ∧
      ∃ code : FiniteCode (κ + 1) (3 * (κ + 1)) (4 * (κ + 1)),
        1 ≤ code.t ∧
        sample.genMat = matToBits code.G ∧
        sample.parityMat = matToBits code.H ∧
        (∀ y : Fin (4 * (κ + 1)) → ZMod 2,
          (blockMixDecodeWord κ sample.trapdoor (Cslib.BitString.zmodToBits y)).map
              (Cslib.BitString.bitsToZMod (κ + 1)) = code.decode y) ∧
        (∀ s : Fin (3 * (κ + 1)) → ZMod 2,
          (blockMixSynDecodeWord κ sample.trapdoor (Cslib.BitString.zmodToBits s)).map
              (Cslib.BitString.bitsToZMod (4 * (κ + 1))) = code.synDecode s) := by
  simp only [blockMixCodeGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsample
  rcases hsample with ⟨td, htd, rfl⟩
  have htd_len : td.length = κ + 1 := by
    rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList, PMF.mem_support_map_iff]
      at htd
    rcases htd with ⟨b, _, rfl⟩
    exact List.length_ofFn
  refine ⟨htd_len, blockMixFiniteCode κ td, le_rfl,
    (matToBits_matFromBits (length_blockMixGenBits (κ + 1) td)).symm,
    (matToBits_matFromBits (length_blockMixParityBits (κ + 1) td)).symm,
    fun _ => rfl, fun _ => rfl⟩

/-- Growing-dimension randomized multi-code `WordCodeParams` instantiation (`dim κ = κ + 1`,
`codim κ = 3 * (κ + 1)`, `blockLen κ = 4 * (κ + 1)`, `weight κ = 1`, `trapdoorLen κ = κ + 1`):
`codeGen κ` samples `td ← {0, 1}^{κ+1}` uniformly and constructs `κ + 1` independent `[4, 1, ≥ 3]`
blocks choosing between weight-`3` and weight-`4` non-permutation-equivalent block codes. -/
private noncomputable def blockMixWordParams : WordCodeParams where
  dim κ := κ + 1
  codim κ := 3 * (κ + 1)
  blockLen κ := 4 * (κ + 1)
  weight _ := 1
  trapdoorLen κ := κ + 1
  codeGen := blockMixCodeGen
  decodeWord := blockMixDecodeWord
  synDecodeWord := blockMixSynDecodeWord
  weight_le_blockLen κ := by omega
  dim_poly := by realize_ppt
  blockLen_poly := by realize_ppt
  weight_poly := ComputableInPolyTime.const 1
  trapdoorLen_poly := by realize_ppt
  codeGen_ppt := blockMixCodeGen_ppt
  decodeWord_poly := blockMixDecodeWord_poly
  synDecodeWord_poly := blockMixSynDecodeWord_poly
  codeGen_valid := blockMixCodeGen_valid

-- Growing-dimension witness: unlike constant-dimension `hamming7WordParams`, `blockMixWordParams`
-- has negligible guessing floor `(2⁻¹) ^ (dim κ)`, samples strictly distinct non-permutation-
-- equivalent secret codes in `codeGen 1` (generator weights 6 vs. 8), genuinely depends on the
-- secret trapdoor in both `decodeWord` and `synDecodeWord`, emits valid key pairs with 2-bit
-- trapdoors that decrypt via `mcElieceWordPKE_correct` / `niederreiterWordPKE_correct`, rejects
-- malformed secret-key lengths, and instantiates `wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`.
private example :
    Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ blockMixWordParams.dim κ) ∧
    (let s0 : WordCodeSample :=
        ⟨blockMixGenBits 2 [false, false], blockMixParityBits 2 [false, false], [false, false]⟩
     let s1 : WordCodeSample :=
        ⟨blockMixGenBits 2 [true, true], blockMixParityBits 2 [true, true], [true, true]⟩
     s0 ∈ (ProbComp.eval (blockMixWordParams.codeGen 1)).support ∧
     s1 ∈ (ProbComp.eval (blockMixWordParams.codeGen 1)).support ∧
     s0.genMat ≠ s1.genMat ∧ s0.parityMat ≠ s1.parityMat ∧
     s0.genMat.count true ≠ s1.genMat.count true ∧
     blockMixWordParams.decodeWord 1 s0.trapdoor
       [true, false, false, true, false, false, false, false] ≠
       blockMixWordParams.decodeWord 1 s1.trapdoor
         [true, false, false, true, false, false, false, false] ∧
     blockMixWordParams.synDecodeWord 1 s0.trapdoor [true, true, false, false, false, false] ≠
       blockMixWordParams.synDecodeWord 1 s1.trapdoor [true, true, false, false, false, false]) ∧
    (∃ pk sk, some (pk, sk) ∈ (ProbComp.eval (mcElieceWordKeyGen blockMixWordParams 1)).support ∧
      sk.length = 2 * 2 + 8 * 8 + 2 ∧
      ∃ c ∈ (ProbComp.eval ((mcElieceWordPKE blockMixWordParams 1).encrypt (some pk)
        [true, false])).support,
        (mcElieceWordPKE blockMixWordParams 1).decrypt (some sk) c = some [true, false]) ∧
    (∃ pk sk, some (pk, sk) ∈
        (ProbComp.eval (niederreiterWordKeyGen blockMixWordParams 1)).support ∧
      sk.length = 6 * 6 + 8 * 8 + 2 ∧
      ∃ s ∈ (ProbComp.eval ((niederreiterWordPKE blockMixWordParams 1).encrypt (some pk)
        [true, false, false, false, false, false, false, false])).support,
        (niederreiterWordPKE blockMixWordParams 1).decrypt (some sk) s =
          some [true, false, false, false, false, false, false, false]) ∧
    mcElieceWordDecrypt blockMixWordParams 1 (List.replicate 68 false)
      (List.replicate 8 false) = none ∧
    niederreiterWordDecrypt blockMixWordParams 1 (List.replicate 100 false)
      (List.replicate 6 false) = none ∧
    (WordMcElieceOWCPA blockMixWordParams ↔ WordNiederreiterOWCPA blockMixWordParams) := by
  have hneg : Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ blockMixWordParams.dim κ) := by
    have hle : ∀ κ, (2⁻¹ : ℝ≥0) ^ blockMixWordParams.dim κ ≤ (2⁻¹ : ℝ≥0) ^ κ := fun κ =>
      pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_succ κ)
    negligible using hle
  have hmem_codeGen : ∀ td : List Bool, td.length = 2 →
      (⟨blockMixGenBits 2 td, blockMixParityBits 2 td, td⟩ : WordCodeSample) ∈
        (ProbComp.eval (blockMixWordParams.codeGen 1)).support := fun td hlen => by
    simp only [blockMixWordParams, blockMixCodeGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨td, ?_, rfl⟩
    rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList, PMF.mem_support_map_iff]
    exact ⟨Cslib.BitString.ofList 2 td, Probability.PMF.mem_support_uniformOfFintype _,
      Cslib.BitString.ofFn_ofList hlen⟩
  have hlt1 : (3 / 4 : ℝ≥0) ^ (4 * 1) + (2⁻¹ : ℝ≥0) ^ 1 < 1 := by norm_num
  obtain ⟨⟨pkM, skM⟩, hM⟩ := exists_some_of_none_lt_one _
    ((eval_mcElieceWordKeyGen_none_le blockMixWordParams 1).trans_lt hlt1)
  have hM_len : skM.length = 2 * 2 + 8 * 8 + 2 := by
    simp only [mcElieceWordKeyGen, blockMixWordParams, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hM
    rcases hM with ⟨sample, hsample, Sopt, _, Popt, _, hite⟩
    cases Sopt <;> cases Popt <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hite
    obtain ⟨htd, _⟩ := blockMixWordParams.codeGen_valid 1 sample hsample
    simp only [hite.2, List.length_append, length_rightInverseBits, length_permMatBits, htd]
    rfl
  obtain ⟨c, hc⟩ := (ProbComp.eval ((mcElieceWordPKE blockMixWordParams 1).encrypt (some pkM)
    [true, false])).support_nonempty
  have hM_pke : (some pkM, some skM) ∈
      (ProbComp.eval (mcElieceWordPKE blockMixWordParams 1).keyGen).support := by
    rw [mcElieceWordPKE, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨some (pkM, skM), hM, rfl⟩
  obtain ⟨⟨pkN, skN⟩, hN⟩ := exists_some_of_none_lt_one _
    ((eval_niederreiterWordKeyGen_none_le blockMixWordParams 1).trans_lt hlt1)
  have hN_len : skN.length = 6 * 6 + 8 * 8 + 2 := by
    simp only [niederreiterWordKeyGen, blockMixWordParams, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hN
    rcases hN with ⟨sample, hsample, Mopt, _, Popt, _, hite⟩
    cases Mopt <;> cases Popt <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at hite
    obtain ⟨htd, _⟩ := blockMixWordParams.codeGen_valid 1 sample hsample
    simp only [hite.2, List.length_append, length_rightInverseBits, length_permMatBits, htd]
    rfl
  obtain ⟨s, hs⟩ := (ProbComp.eval ((niederreiterWordPKE blockMixWordParams 1).encrypt (some pkN)
    [true, false, false, false, false, false, false, false])).support_nonempty
  have hN_pke : (some pkN, some skN) ∈
      (ProbComp.eval (niederreiterWordPKE blockMixWordParams 1).keyGen).support := by
    rw [niederreiterWordPKE, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨some (pkN, skN), hN, rfl⟩
  exact ⟨hneg, ⟨hmem_codeGen [false, false] rfl, hmem_codeGen [true, true] rfl,
      by decide, by decide, by decide, by decide, by decide⟩,
    ⟨pkM, skM, hM, hM_len, c, hc, mcElieceWordPKE_correct blockMixWordParams 1 hM_pke rfl hc⟩,
    ⟨pkN, skN, hN, hN_len, s, hs,
      niederreiterWordPKE_correct blockMixWordParams 1 hN_pke rfl rfl hs⟩,
    by simp [mcElieceWordDecrypt, blockMixWordParams],
    by simp [niederreiterWordDecrypt, blockMixWordParams],
    wordMcElieceOWCPA_iff_wordNiederreiterOWCPA blockMixWordParams⟩

end RandomizedMultiCodeWitness

/-! ### Classic McEliece parameters and multi-error (`t = 2`) Goppa Niederreiter witnesses -/

section GoppaAndNiederreiter

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.FujisakiOkamoto.QROM Cslib.Crypto.QROM
open Cslib.Crypto.Protocols.McEliece.Goppa Cslib.Quantum Polynomial

/-- Parameter table entry for Classic McEliece (unverified against primary Round 4 specification
PDFs; records algebraic invariants `codim = m * t`, `dim = n - m * t`, `minDistLower = 2 * t + 1`,
byte alignment, and rate `> 1/2`). -/
private structure ClassicMcElieceParams where
  m : ℕ
  n : ℕ
  t : ℕ
  n_le_two_pow : n ≤ 2 ^ m
  codim_lt_n : m * t < n

private def ClassicMcElieceParams.codim (p : ClassicMcElieceParams) : ℕ := p.m * p.t
private def ClassicMcElieceParams.dim (p : ClassicMcElieceParams) : ℕ := p.n - p.codim
private def ClassicMcElieceParams.minDistLower (p : ClassicMcElieceParams) : ℕ := 2 * p.t + 1

private def mceliece348864 : ClassicMcElieceParams :=
  ⟨12, 3488, 64, by decide, by decide⟩

private def mceliece460896 : ClassicMcElieceParams :=
  ⟨13, 4608, 96, by decide, by decide⟩

private def mceliece6688128 : ClassicMcElieceParams :=
  ⟨13, 6688, 128, by decide, by decide⟩

/-- Kernel-checked Classic McEliece parameter invariants (`mceliece348864`, `mceliece460896`,
`mceliece6688128`). -/
private theorem classicMcEliece_parameters_verified :
    mceliece348864.codim = 768 ∧
    mceliece348864.dim = 2720 ∧
    mceliece348864.minDistLower = 129 ∧
    8 ∣ mceliece348864.n ∧ 8 ∣ mceliece348864.codim ∧
    mceliece348864.n < 2 * mceliece348864.dim ∧
    mceliece460896.codim = 1248 ∧
    mceliece460896.dim = 3360 ∧
    mceliece460896.minDistLower = 193 ∧
    8 ∣ mceliece460896.n ∧ 8 ∣ mceliece460896.codim ∧
    mceliece460896.n < 2 * mceliece460896.dim ∧
    mceliece6688128.codim = 1664 ∧
    mceliece6688128.dim = 5024 ∧
    mceliece6688128.minDistLower = 257 ∧
    8 ∣ mceliece6688128.n ∧ 8 ∣ mceliece6688128.codim ∧
    mceliece6688128.n < 2 * mceliece6688128.dim := by
  decide

/-- `X^2 + X + 1` has no roots in `BinaryField 3` (`𝔽₈`): any root has multiplicative order
dividing `3` and `7`, forcing `x = 1`, impossible in characteristic `2`. -/
private theorem eval_quad_ne_zero_gf8 (x : BinaryField 3) :
    (X ^ 2 + X + 1 : (BinaryField 3)[X]).eval x ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  intro h
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), zero_add, zero_add] at h
    exact one_ne_zero h
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, one_pow, CharTwo.add_self_eq_zero, zero_add] at h
    exact one_ne_zero h
  have hx3 : x ^ 3 = 1 := by
    have hmul : (x + 1) * (x ^ 2 + x + 1) = x ^ 3 + 1 := by
      have hring : (x + 1) * (x ^ 2 + x + 1) =
          x ^ 3 + (x ^ 2 + x ^ 2) + (x + x) + 1 := by ring
      rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [h, mul_zero] at hmul
    exact CharTwo.add_eq_zero.mp hmul.symm
  have hx7 : x ^ 7 = 1 := by
    have hcard : Fintype.card (BinaryField 3) - 1 = 7 := by
      rw [BinaryField.card (by decide : (3 : ℕ) ≠ 0)]
      decide
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx0
  have heq : x = 1 := by
    calc
      x = x * (x ^ 3) ^ 2 := by rw [hx3, one_pow, mul_one]
      _ = x ^ 7 := by ring
      _ = 1 := hx7
  exact hx1 heq

private theorem natDegree_quad_gf8 :
    (X ^ 2 + X + 1 : (BinaryField 3)[X]).natDegree = 2 := by
  have hlt : (X + 1 : (BinaryField 3)[X]).natDegree < (X ^ 2 : (BinaryField 3)[X]).natDegree := by
    have h1 : (X + 1 : (BinaryField 3)[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_X, Polynomial.natDegree_one]
      decide
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- `X^2 + X + 1` is irreducible over `BinaryField 3` (`𝔽₈`). -/
private theorem irreducible_quad_gf8 :
    Irreducible (X ^ 2 + X + 1 : (BinaryField 3)[X]) :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_quad_gf8]; decide)
    (fun x hx => eval_quad_ne_zero_gf8 x hx)

/-- Concrete multi-error (`t = 2`) binary irreducible Goppa code `Γ(𝔽₈, X² + X + 1)` over
`BinaryField 3` (`n = 8`, `m = 3`, `t = 2`). -/
private noncomputable def goppa8Params : GoppaParams (BinaryField 3) 8 where
  support := (BinaryField.equivFin (by decide : (3 : ℕ) ≠ 0)).symm.toEmbedding
  poly := X ^ 2 + X + 1
  poly_ne_zero := irreducible_quad_gf8.ne_zero
  eval_ne_zero i := eval_quad_ne_zero_gf8 _

/-- Binary Goppa distance doubling gives `d_min(Γ(𝔽₈, X² + X + 1)) ≥ 5 = 2 * 2 + 1`. -/
private theorem five_le_minDist_goppa8Code :
    (5 : ℕ∞) ≤ minDist (goppaCode goppa8Params : Set (Fin 8 → ZMod 2)) := by
  have h := le_minDist_goppaCode_of_irreducible goppa8Params irreducible_quad_gf8
  have hdeg : goppa8Params.poly.natDegree = 2 := natDegree_quad_gf8
  have h5 : ((2 * 2 + 1 : ℕ) : ℕ∞) = 5 := by decide
  rw [hdeg, h5] at h
  exact h

/-- Classic Goppa dimension bound gives `dim_{𝔽₂}(Γ(𝔽₈, X² + X + 1)) ≥ 8 - 2 * 3 = 2`, certifying
a non-degenerate multi-error binary irreducible Goppa code. -/
private theorem two_le_goppaDim_goppa8Code : 2 ≤ goppaDim goppa8Params := by
  have h := le_goppaDim_add_mul goppa8Params (BinaryField.basis (by decide : (3 : ℕ) ≠ 0))
  have hdeg : goppa8Params.poly.natDegree = 2 := natDegree_quad_gf8
  rw [hdeg] at h
  omega

/-- Genuine full-RHS `< 1` witness for `goppaNiederreiter_foQrom_advantage_le_semiclassical` and
`goppaNiederreiter_foQrom_advantage_le_owCpa` on the `[8, ≥ 2, ≥ 5]` binary irreducible Goppa code
`goppa8Params` (`t = 2`, `8.choose 2 = 28`): for a `1`-query adversary querying only
`FOQromQuery.decaps 0`, `foQromFindProb = 0` and `foQromOwCpaExtractProb = 0`, so both full QROM
RHS bounds equal `4 / √28 < 1`. -/
private example :
    have ht : goppa8Params.poly.natDegree ≤ 8 := by
      change (X ^ 2 + X + 1 : (BinaryField 3)[X]).natDegree ≤ 8
      rw [natDegree_quad_gf8]
      decide
    let S := goppaNiederreiterFOScheme goppa8Params irreducible_quad_gf8 ht Bool
    let step : FOQromResp Unit Bool → (EuclideanSpace ℂ Unit ≃ₗᵢ[ℂ] EuclideanSpace ℂ Unit) :=
      fun _ => LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Unit)
    let A : FOQromAdversary (NiederreiterPK (goppaCodim goppa8Params) 8)
        (McElieceError 8 goppa8Params.poly.natDegree)
        (Fin (goppaCodim goppa8Params) → ZMod 2) Unit Unit Bool :=
      { alg := fun _ =>
          { queries := 1
            init := ket (FOQromQuery.decaps (0 : Fin (goppaCodim goppa8Params) → ZMod 2), (), ())
            unitary := fun _ => LinearIsometry.id }
        acc := fun _ => ∅
        queryBound := 1
        queries_le := fun _ => le_rfl
        norm_init := fun _ => norm_ket _ }
    let rhsSC :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((8 : ℕ).choose goppa8Params.poly.natDegree : ℝ) +
        2 * Real.sqrt ((A.queryBound : ℝ) * foQromFindProb S step A)
    let rhsOW :=
      4 * (A.queryBound : ℝ) / Real.sqrt ((8 : ℕ).choose goppa8Params.poly.natDegree : ℝ) +
        4 * (A.queryBound : ℝ) * Real.sqrt (foQromOwCpaExtractProb S step A)
    ((Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ rhsSC ∧
      rhsSC = 4 / Real.sqrt 28 ∧ rhsSC < 1) ∧
    ((Game.advantage (foQromRealGame S step A) (foQromIdealGame S step A) : ℝ) ≤ rhsOW ∧
      rhsOW = 4 / Real.sqrt 28 ∧ rhsOW < 1) := by
  intro ht S step A rhsSC rhsOW
  have hleSC := goppaNiederreiter_foQrom_advantage_le_semiclassical goppa8Params
    irreducible_quad_gf8 ht step A
  have hleOW := goppaNiederreiter_foQrom_advantage_le_owCpa goppa8Params
    irreducible_quad_gf8 ht step A
  have hproj (e : McElieceError 8 goppa8Params.poly.natDegree) :
      ‖setQueryProj (foTargetSet (CT := Fin (goppaCodim goppa8Params) → ZMod 2) e)
        (ket (FOQromQuery.decaps (0 : Fin (goppaCodim goppa8Params) → ZMod 2), (), ()))‖ ^ 2 =
      0 := by
    rw [norm_sq_setQueryProj_eq_measureProb, measureProb_ket]
    simp
  have hsc (ch) (O) (e : McElieceError 8 goppa8Params.poly.natDegree) :
      semiClassicalFindProb step (A.alg ch) O (foTargetSet e) = 0 := by
    simp only [semiClassicalFindProb, A, Finset.range_one, Finset.sum_singleton, runPunctured,
      LinearIsometry.id_apply, hproj]
  have hext (ch) (O) (e : McElieceError 8 goppa8Params.poly.natDegree) :
      extractProb step (A.alg ch) O (foTargetSet e) = 0 := by
    simp only [extractProb, A, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton, QuantumOracleAlg.runAt, runValue,
      LinearIsometry.id_apply, hproj]
  have hfind : foQromFindProb S step A = 0 := by
    unfold foQromFindProb foQromKeylessFindProbAt
    simp_rw [hsc]
    simp only [mul_zero, Finset.sum_const_zero]
  have how : foQromOwCpaExtractProb S step A = 0 := by
    unfold foQromOwCpaExtractProb
    simp_rw [hext]
    simp only [mul_zero, Finset.sum_const_zero]
  have hchoose : (8 : ℕ).choose goppa8Params.poly.natDegree = 28 := by
    change (8 : ℕ).choose (X ^ 2 + X + 1 : (BinaryField 3)[X]).natDegree = 28
    rw [natDegree_quad_gf8]
    decide
  have hrhsSC : rhsSC = 4 / Real.sqrt 28 := by
    simp only [rhsSC, A, hfind, hchoose, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero,
      Real.sqrt_zero, add_zero]
  have hrhsOW : rhsOW = 4 / Real.sqrt 28 := by
    simp only [rhsOW, A, how, hchoose, Nat.cast_one, Nat.cast_ofNat, mul_one, mul_zero,
      Real.sqrt_zero, add_zero]
  have hlt : 4 / Real.sqrt 28 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨⟨hleSC, hrhsSC, hrhsSC ▸ hlt⟩, ⟨hleOW, hrhsOW, hrhsOW ▸ hlt⟩⟩

end GoppaAndNiederreiter

/-! ### Exact bit-length framing and rank regression tests for `isFullRankBits` -/

section FullRankBitsRegressions

private theorem isFullRankBits_of_right_inv {r c : ℕ} {Mbits : List Bool}
    (R : Matrix (Fin c) (Fin r) (ZMod 2)) (hlen : Mbits.length = r * c)
    (hR : matFromBits r c Mbits * R = 1) : isFullRankBits r c Mbits = true :=
  (isFullRankBits_eq_true_iff r c Mbits).mpr ⟨hlen, rank_eq_of_right_inv _ R hR⟩

private theorem isFullRankBits_of_det_eq_one {k : ℕ} {Mbits : List Bool}
    (hlen : Mbits.length = k * k) (hdet : (matFromBits k k Mbits).det = 1) :
    isFullRankBits k k Mbits = true :=
  isFullRankBits_of_right_inv (matFromBits k k Mbits)⁻¹ hlen
    (Matrix.mul_nonsing_inv _ (hdet.symm ▸ isUnit_one))

private theorem isFullRankBits_eq_false_of_gt {r c : ℕ} (hgt : c < r) (Mbits : List Bool) :
    isFullRankBits r c Mbits = false :=
  Bool.eq_false_iff.mpr fun h => Nat.ne_of_lt
    (((matFromBits r c Mbits).rank_le_card_width.trans_eq (Fintype.card_fin c)).trans_lt hgt)
    ((isFullRankBits_eq_true_iff r c Mbits).mp h).2

private theorem isFullRankBits_eq_false_of_left_ker {r c : ℕ} {Mbits : List Bool}
    (u : Fin r → ZMod 2) (hu0 : u ≠ 0) (hker : u ᵥ* matFromBits r c Mbits = 0) :
    isFullRankBits r c Mbits = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hrank := ((isFullRankBits_eq_true_iff r c Mbits).mp h).2
  have hli : LinearIndependent (ZMod 2) (matFromBits r c Mbits) :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      ((Fintype.card_fin r).trans (hrank.symm.trans
        (Matrix.finrank_span_range_row (matFromBits r c Mbits)).symm))
  exact hu0 (funext (Fintype.linearIndependent_iff.mp hli u
    (by simpa only [← Matrix.vecMul_eq_sum] using hker)))

/-- Exact-length (`Mbits.length = r * c`) full-row-rank matrices are accepted by `isFullRankBits`,
including zero-row boundary dimensions, rectangular generators/parity-check matrices, and
invertible square scramblers. -/
theorem isFullRankBits_exact_length_positive_regressions :
    isFullRankBits 0 0 [] = true ∧
    isFullRankBits 0 3 [] = true ∧
    isFullRankBits 1 1 [true] = true ∧
    isFullRankBits 1 2 [true, false] = true ∧
    isFullRankBits 1 2 [false, true] = true ∧
    isFullRankBits 2 2 [true, false, false, true] = true ∧
    isFullRankBits 2 2 [false, true, true, false] = true ∧
    isFullRankBits 2 3 [true, false, false, false, true, false] = true ∧
    isFullRankBits 3 3 (matToBits M7) = true ∧
    isFullRankBits 4 4 (matToBits S7) = true ∧
    isFullRankBits 4 7 (matToBits G7) = true ∧
    isFullRankBits 3 7 (matToBits H7) = true :=
  ⟨isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_right_inv 0 (by decide) (by decide),
   isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_right_inv !![1; 0] (by decide) (by decide),
   isFullRankBits_of_right_inv !![0; 1] (by decide) (by decide),
   isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_right_inv !![1, 0; 0, 1; 0, 0] (by decide) (by decide),
   isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_det_eq_one (by decide) (by decide),
   isFullRankBits_of_right_inv R7 (by decide) (by decide),
   isFullRankBits_of_right_inv Q7 (by decide) (by decide)⟩

/-- Exact-length (`Mbits.length = r * c`) rank-deficient matrices (including `r > c`, zero rows,
repeated rows, and `S7Sing`) are rejected by `isFullRankBits`. -/
theorem isFullRankBits_exact_length_rank_deficient_regressions :
    isFullRankBits 2 0 [] = false ∧
    isFullRankBits 1 1 [false] = false ∧
    isFullRankBits 1 2 [false, false] = false ∧
    isFullRankBits 2 2 [false, false, false, false] = false ∧
    isFullRankBits 2 2 [false, true, false, true] = false ∧
    isFullRankBits 2 2 [true, true, true, true] = false ∧
    isFullRankBits 2 3 [true, false, true, true, false, true] = false ∧
    isFullRankBits 3 2 [true, false, false, true, true, true] = false ∧
    isFullRankBits 4 4 (matToBits S7Sing) = false :=
  ⟨isFullRankBits_eq_false_of_gt (by decide) [],
   isFullRankBits_eq_false_of_left_ker ![1] (by decide) (by decide),
   isFullRankBits_eq_false_of_left_ker ![1] (by decide) (by decide),
   isFullRankBits_eq_false_of_left_ker ![1, 0] (by decide) (by decide),
   isFullRankBits_eq_false_of_left_ker ![1, 1] (by decide) (by decide),
   isFullRankBits_eq_false_of_left_ker ![1, 1] (by decide) (by decide),
   isFullRankBits_eq_false_of_left_ker ![1, 1] (by decide) (by decide),
   isFullRankBits_eq_false_of_gt (by decide) [true, false, false, true, true, true],
   isFullRankBits_eq_false_of_left_ker ![1, 1, 0, 0] (by decide) (by decide)⟩

/-- Truncated (`Mbits.length < r * c`) and oversized (`Mbits.length > r * c`) bitstrings are
rejected by `isFullRankBits`, even when zero-padding or prefix truncation yields a full-rank
matrix under `matFromBits`. -/
theorem isFullRankBits_malformed_length_regressions :
    isFullRankBits 1 1 [] = false ∧
    isFullRankBits 1 2 [true] = false ∧
    isFullRankBits 2 2 [false, true, true] = false ∧
    isFullRankBits 2 3 [true, false, false, false, true] = false ∧
    isFullRankBits 3 3 [false, false, true, false, true, false, true] = false ∧
    isFullRankBits 4 4 ((matToBits S7).take 15) = false ∧
    isFullRankBits 0 0 [true] = false ∧
    isFullRankBits 0 2 [false, true] = false ∧
    isFullRankBits 1 1 [true, false] = false ∧
    isFullRankBits 2 2 [true, false, false, true, true] = false ∧
    isFullRankBits 2 2 [true, false, false, true, true, true] = false ∧
    isFullRankBits 2 2 [true, true, false, true, false, false] = false ∧
    isFullRankBits 3 3
      [true, false, false, false, true, false, false, false, true, false] = false ∧
    isFullRankBits 4 4 (matToBits S7 ++ [false]) = false :=
  ⟨isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide),
   isFullRankBits_eq_false_of_length_ne (by decide)⟩

/-- Non-redundancy of the `Mbits.length = r * c` clause in `isFullRankBits_eq_true_iff`:
both the truncated `3`-bit word `[false, true, true]` (zero-padded by `matFromBits 2 2` to the
anti-identity matrix) and the oversized `5`-bit word `[true, false, false, true, true]` (whose
trailing bit is ignored by `matFromBits 2 2`) decode to rank-`2` matrices, yet neither round-trips
through `matToBits` and both are rejected by `isFullRankBits 2 2`. -/
theorem isFullRankBits_length_clause_nonredundant :
    (matFromBits 2 2 [false, true, true]).rank = 2 ∧
    matToBits (matFromBits 2 2 [false, true, true]) ≠ [false, true, true] ∧
    isFullRankBits 2 2 [false, true, true] = false ∧
    (matFromBits 2 2 [true, false, false, true, true]).rank = 2 ∧
    matToBits (matFromBits 2 2 [true, false, false, true, true]) ≠
      [true, false, false, true, true] ∧
    isFullRankBits 2 2 [true, false, false, true, true] = false := by
  have htrunc_rank : (matFromBits 2 2 [false, true, true]).rank = 2 :=
    rank_eq_of_right_inv (matFromBits 2 2 [false, true, true])
      (matFromBits 2 2 [false, true, true, false]) (by decide)
  have hover_rank : (matFromBits 2 2 [true, false, false, true, true]).rank = 2 :=
    rank_eq_of_right_inv (matFromBits 2 2 [true, false, false, true, true])
      (matFromBits 2 2 [true, false, false, true]) (by decide)
  exact ⟨htrunc_rank, by decide, isFullRankBits_eq_false_of_length_ne (by decide),
    hover_rank, by decide, isFullRankBits_eq_false_of_length_ne (by decide)⟩

end FullRankBitsRegressions

end CslibFrontierTests.Crypto.McEliece
