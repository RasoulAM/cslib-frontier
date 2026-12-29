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
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# McEliece and Niederreiter Algebraic Core and OW-CPA Security Tests

Executable and boundary tests for `CslibFrontier.Crypto.Protocols.McEliece` (algebraic core,
`GF2LinAlg`, `FiniteOW`, and `WordEquivalence`) instantiated on the systematic `[7, 4, 3]` binary
Hamming code over `ZMod 2` (`t = 1`), covering masked orthogonality, completeness, beyond-radius
coset collision/mis-decryption, singular-scrambler collisions, `isFullRankBits` exact bit-length
and rank regressions, `hamming7Code` / `hamming7WordParams` instantiations, constant-parameter
OW-CPA falsification (`not_wordMcElieceOWCPA_hamming7`, `not_wordNiederreiterOWCPA_hamming7`),
fail-closed zero-fuel and dimension-dependent uniform-cap sampler/key-generation witnesses, and
weight-`> t` sampler-support exclusion.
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

private def hamming7SynDecodeWord (_ : ℕ) (sbits : List Bool) : Option (List Bool) :=
  hamming7SynTable.lookup sbits

private def hamming7DecodeWord (_ : ℕ) (ybits : List Bool) : Option (List Bool) :=
  (hamming7SynTable.lookup (wordHash 3 (matToBits H7) ybits)).map fun ebits =>
    vecMatBits 7 4 (matToBits R7) (vecXorBits ybits ebits)

private theorem hamming7SynDecodeWord_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => hamming7SynDecodeWord p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) :=
  (ComputableInPolyTime.listLookup encBits encBits).comp
    ((ComputableInPolyTime.snd encUnary encBits).prod
      (ComputableInPolyTime.const hamming7SynTable))

private theorem hamming7DecodeWord_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => hamming7DecodeWord p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encBits) := by
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => wordHash 3 (matToBits H7) p.2)
      (encProd encUnary encBits) encBits :=
    computableInPolyTime_wordHash (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (matToBits H7)) (ComputableInPolyTime.snd encUnary encBits)
  have hsyn : ComputableInPolyTime
      (fun p : ℕ × List Bool => hamming7SynTable.lookup (wordHash 3 (matToBits H7) p.2))
      (encProd encUnary encBits) (encSilentOption encBits) :=
    (ComputableInPolyTime.listLookup encBits encBits).comp
      (hs.prod (ComputableInPolyTime.const hamming7SynTable))
  have hmap : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        vecMatBits 7 4 (matToBits R7) (vecXorBits q.1.2 q.2))
      (encProd (encProd encUnary encBits) encBits) encBits := by
    refine computableInPolyTime_vecMatBits (ComputableInPolyTime.const 7)
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.const (matToBits R7)) ?_
    exact computableInPolyTime_vecXorBits
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.optionMapWithInput hsyn hmap

private theorem hamming7DecodeWord_spec (y : Fin 7 → ZMod 2) :
    (hamming7DecodeWord 0 (Cslib.BitString.zmodToBits y)).map (Cslib.BitString.bitsToZMod 4) =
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
    intro v; ext i; fin_cases i <;> simp [Matrix.vecMul, R7, dotProduct, Fin.sum_univ_succ]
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
  code _ := hamming7Code
  weight_le _ := le_rfl
  weight_le_blockLen _ := by decide
  genMatWord _ := matToBits G7
  parityMatWord _ := matToBits H7
  decodeWord := hamming7DecodeWord
  synDecodeWord := hamming7SynDecodeWord
  dim_poly := ComputableInPolyTime.const 4
  blockLen_poly := ComputableInPolyTime.const 7
  weight_poly := ComputableInPolyTime.const 1
  genMatWord_poly := ComputableInPolyTime.const (matToBits G7)
  parityMatWord_poly := ComputableInPolyTime.const (matToBits H7)
  decodeWord_poly := hamming7DecodeWord_poly
  synDecodeWord_poly := hamming7SynDecodeWord_poly
  genMatWord_eq _ := rfl
  parityMatWord_eq _ := rfl
  decodeWord_eq _ y := hamming7DecodeWord_spec y
  synDecodeWord_eq _ s := hamming7SynTable_spec s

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
  have hex_some {α : Type} (μ : PMF (Option α)) (h : (μ none).toNNReal < 1) :
      ∃ a, some a ∈ μ.support := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_one] at h
    exact (PMF.exists_some_ne_zero_of_none_lt_one μ h).imp fun _ => (PMF.mem_support_iff _ _).mpr
  obtain ⟨⟨pkM, skM⟩, hM⟩ := hex_some _ ((eval_mcElieceWordKeyGen_none_le hamming7WordParams
    1).trans_lt hlt1)
  obtain ⟨c, hc⟩ := (ProbComp.eval ((mcElieceWordPKE hamming7WordParams 1).encrypt (some pkM)
    [true, false, true, true])).support_nonempty
  have hM_pke : (some pkM, some skM) ∈
      (ProbComp.eval (mcElieceWordPKE hamming7WordParams 1).keyGen).support := by
    rw [mcElieceWordPKE, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨some (pkM, skM), hM, rfl⟩
  obtain ⟨⟨pkN, skN⟩, hN⟩ := hex_some _ ((eval_niederreiterWordKeyGen_none_le hamming7WordParams
    1).trans_lt hlt1)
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
