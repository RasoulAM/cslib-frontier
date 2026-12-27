/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word.Basic
public import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Regularity
import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word.Internal.Bridge
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Micciancio–Peikert trapdoor encryption and certified Decision-LWE reduction

Instantiates the Gaussian-free Micciancio–Peikert tag-based public-key bit encryption scheme of
`CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA` on canonical binary bit-words
(`WordTagPKE`), certifies all honest scheme algorithms (`isEfficient_wordTagPKE`) and the explicit
word-level Decision-LWE reduction (`isPPT_wordReduction`) as uniform strict PPT / polynomial-time
Turing machines, discharges leftover-hash and dyadic smudging error terms, and proves asymptotic
`WordTagPKE.SelTagCCA` and CHK-transformed `Encryption.INDCCA2` security under the library's
`DecisionLWE` predicate in the superpolynomial modulus-to-noise regime.

## Scope

* Unlike [MicciancioPeikert2012], Section 6.3, Theorem 6.3 (which uses discrete Gaussians and
  polynomial-modulus LWE), dyadic-box interval smudging
  (`Negligible (fun κ => (1 : ℝ≥0) / 2 ^ b1 κ)`) together with
  `4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ` and unary polynomial-time `η` forces a
  superpolynomial modulus `q = 2 ^ w κ > 4 * 2 ^ b1 κ` and superpolynomial modulus-to-noise ratio
  `q / η`. Under quasipolynomial smudging (e.g. `b1 κ = (Nat.log 2 (κ + 2)) ^ 2`), `q / η` is
  quasipolynomial in `κ`; under linear smudging (`κ ≤ b1 κ`), `2 ^ w κ ≥ 2 ^ (κ + 3)` forces
  `q / η = 2 ^ Ω(κ)`, requiring `n κ = ω(κ)` (e.g. `n κ = Θ(κ ^ 2)` for subexponential-in-`n` LWE
  `q / η = 2 ^ O(√n)`) because `n κ = O(κ)` is vulnerable to polynomial-time lattice reduction
  (LLL/BKZ).

* As library-hardening guards on serialized bit words beyond the typed presentation in
  `MicciancioPeikertCCA.lean`: `wordKeyGen` applies a deterministic nonzero fallback to each
  uniform draw (`Abar`, `R`, `uvec`) so degenerate all-zero keys are excluded from honest support
  (incurring at most `3 / 2 ^ (n κ * w κ)` statistical distance in `word_selTagAdvantage_le`,
  absorbed by `hSmudge` in `selTagCCA_of_decisionLWE`); `wordEncrypt` validates positive width,
  canonical `pkWord` length, nonzero `uvec`, and (when `0 < mbar κ`) nonzero `Abar` in addition
  to `isValidTagWord`, returning `pure []` otherwise; and `wordDecrypt` validates positive width,
  canonical `rWord`/`pkWord`/`ctWord` lengths, nonzero `rWord` (when `0 < mbar κ * (n κ * w κ)`),
  nonzero `uvec`, and (when `0 < mbar κ`) nonzero `Abar`, returning `none` otherwise.

## Organization

* `MicciancioPeikertCCA.Word.Basic`: `polyOfBits` and `isValidTagWord` (re-exported here).
* `MicciancioPeikertCCA.Word.Internal.Arithmetic`: binary codecs, Galois-ring FRD arithmetic and
  inversion, public-key builder, gadget scalar inversion, and `wordDecryptWithCore`.
* `MicciancioPeikertCCA.Word.Internal.Bridge`: LWE word extraction, smudged challenge ciphertext,
  unified decryption oracle / phase runner, and typed oracle-simulation bridge.

## Main definitions

* `Cslib.Crypto.Protocols.MP12.polyOfBits`, `Cslib.Crypto.Protocols.MP12.isValidTagWord`:
  monic `𝔽₂[X]` polynomial from bit-coefficients and canonical nonzero tag predicate.
* `Cslib.Crypto.Protocols.MP12.wordKeyGen`, `Cslib.Crypto.Protocols.MP12.wordEncrypt`,
  `Cslib.Crypto.Protocols.MP12.wordDecrypt`, `Cslib.Crypto.Protocols.MP12.wordTagPKE`:
  word-level MP12 tag-based bit encryption family.
* `Cslib.Crypto.Protocols.MP12.wordReduction`: uniform strict-PPT word-level `DecisionLWE`
  distinguisher built from any `WordSelTagAdversary`.

## Main results

* `Cslib.Crypto.Protocols.MP12.wordTagPKE_correct_valid`,
  `Cslib.Crypto.Protocols.MP12.word_cca2_correct_valid`: exact decryption correctness on valid tags
  for `wordTagPKE` and its CHK-transformed IND-CCA2 scheme.
* `Cslib.Crypto.Protocols.MP12.isEfficient_wordTagPKE`,
  `Cslib.Crypto.Protocols.MP12.isPPT_wordReduction`: uniform strict PPT / polynomial-time
  certificates for `wordTagPKE` and `wordReduction`.
* `Cslib.Crypto.Protocols.MP12.word_selTagAdvantage_le`,
  `Cslib.Crypto.Protocols.MP12.selTagCCA_of_decisionLWE`,
  `Cslib.Crypto.Protocols.MP12.indcca2_of_decisionLWE`: concrete selective-tag weak CCA advantage
  bound and asymptotic `SelTagCCA` / `INDCCA2` security under `DecisionLWE` (steps toward
  [MicciancioPeikert2012], Section 6.3, Theorem 6.3; tracked under `#5293`, `#13172`).

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 5, 6.1, and 6.3 (Lemma 6.2 on p. 35 and Theorem 6.3
  on p. 36, proof pp. 36–37 in IACR ePrint 2011/501).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600; Section 3.2 (pp. 586–588) and Section 4.1, Theorem 1 (p. 591).
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.LWE.Trapdoor Cslib.Probability
  Cslib.BitString Polynomial Turing.MultiTapeTM Filter WordInternal
open scoped BigOperators NNReal ENNReal _root_.Matrix WordInternal

/-! ### Word-level key generation, encryption, and decryption -/

/-- Word-level MP12 key generation: samples uniform `Abar`, uniform binary trapdoor `R`, and
uniform `uvec`, applies a deterministic nonzero fallback (`ensureNonzeroBits`) to each draw as a
library-hardening guard excluding all-zero components and `(zeroPK, zeroR)` from honest support,
and outputs `(serializePublicKey ⟨[Abar | -Abar R], uvec⟩, rWord)`. -/
noncomputable def wordKeyGen (n mbar w : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let aBarRaw ← BitString.sampleList (n κ * mbar κ * w κ)
  let rRaw ← BitString.sampleList (mbar κ * (n κ * w κ))
  let uvecRaw ← BitString.sampleList (n κ * w κ)
  let aBarWord := ensureNonzeroBits aBarRaw
  let rWord := ensureNonzeroBits rRaw
  let uvecWord := ensureNonzeroBits uvecRaw
  return (pkBuildWord (n κ) (mbar κ) (w κ) [] uvecWord aBarWord rWord, rWord)

private theorem mem_support_wordKeyGen_decompose {n mbar w : ℕ → ℕ} {κ : ℕ}
    (hn : 1 ≤ n κ) (hw : 1 ≤ w κ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (wordKeyGen n mbar w κ)).support) :
    ∃ (Abar : _root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)))
      (M : _root_.Matrix (Fin (mbar κ)) (Fin (n κ) × Fin (w κ)) Bool)
      (uvec : Fin (n κ) → ZMod (2 ^ w κ)),
      keys.1 = serializePublicKey ⟨taggedMatrix (w κ) Abar
        (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M)) 0, uvec⟩ ∧
      keys.2 = serializeTrapdoorBool M ∧
      isValidPublicKeyWord (n κ) (mbar κ) (w κ) keys.1 = true ∧
      isValidTrapdoorWord (mbar κ) (n κ) (w κ) keys.2 = true ∧
      (1 ≤ mbar κ → true ∈ keys.2) := by
  rw [wordKeyGen] at hkeys
  supp_cases hkeys with ⟨aBarRaw, haBar, rRaw, hrRaw, uvecRaw, huvec, rfl⟩
  rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at haBar hrRaw huvec
  have haLen : (ensureNonzeroBits aBarRaw).length = n κ * mbar κ * w κ :=
    (length_ensureNonzeroBits _).trans haBar
  have hrLen : (ensureNonzeroBits rRaw).length = mbar κ * (n κ * w κ) :=
    (length_ensureNonzeroBits _).trans hrRaw
  have huLen : (ensureNonzeroBits uvecRaw).length = n κ * w κ :=
    (length_ensureNonzeroBits _).trans huvec
  obtain ⟨M, hM⟩ := exists_serializeTrapdoorBool_of_length hrLen
  obtain ⟨Abar, hAbarEq⟩ :
      ∃ Abar : _root_.Matrix (Fin (n κ)) (Fin (mbar κ)) (ZMod (2 ^ w κ)),
        Cslib.Matrix.toBinary Abar = ensureNonzeroBits aBarRaw :=
    ⟨Cslib.Matrix.ofBinary _ _ _ _, Cslib.Matrix.toBinary_ofBinary haLen⟩
  obtain ⟨uvec, huvecEq⟩ :
      ∃ uvec : Fin (n κ) → ZMod (2 ^ w κ),
        Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec) =
          ensureNonzeroBits uvecRaw := by
    refine ⟨fun i => Cslib.Matrix.ofBinary 1 (n κ) (w κ) (ensureNonzeroBits uvecRaw) 0 i, ?_⟩
    have hmat : (_root_.Matrix.of fun (_ : Fin 1) (i : Fin (n κ)) =>
        Cslib.Matrix.ofBinary 1 (n κ) (w κ) (ensureNonzeroBits uvecRaw) 0 i) =
        Cslib.Matrix.ofBinary 1 (n κ) (w κ) (ensureNonzeroBits uvecRaw) := by
      ext i j
      rw [Fin.eq_zero i]
      rfl
    rw [hmat]
    exact Cslib.Matrix.toBinary_ofBinary (by simpa only [Nat.one_mul] using huLen)
  have huvecNe : uvec ≠ 0 := fun h0 =>
    ne_zero_of_mem_toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec)
      (huvecEq ▸ mem_ensureNonzeroBits_of_pos (by rw [huvec]; exact Nat.mul_pos hn hw))
      (by ext i j; simp [h0])
  have hAbarNe : mbar κ = 0 ∨ Abar ≠ 0 := by
    rcases Nat.eq_zero_or_pos (mbar κ) with hm0 | hmpos
    · exact Or.inl hm0
    · exact Or.inr (ne_zero_of_mem_toBinary Abar (hAbarEq ▸ mem_ensureNonzeroBits_of_pos
        (by rw [haBar]; exact Nat.mul_pos (Nat.mul_pos hn hmpos) hw)))
  have hrMem : 1 ≤ mbar κ → true ∈ ensureNonzeroBits rRaw := fun hm =>
    mem_ensureNonzeroBits_of_pos (by rw [hrRaw]; exact Nat.mul_pos hm (Nat.mul_pos hn hw))
  have hrValid : isValidTrapdoorWord (mbar κ) (n κ) (w κ) (ensureNonzeroBits rRaw) = true := by
    rcases Nat.eq_zero_or_pos (mbar κ) with hm0 | hmpos
    · simp [isValidTrapdoorWord, hrLen, hm0]
    · simp [isValidTrapdoorWord, hrLen, hrMem hmpos]
  have hpkEq : pkBuildWord (n κ) (mbar κ) (w κ) [] (ensureNonzeroBits uvecRaw)
      (ensureNonzeroBits aBarRaw) (ensureNonzeroBits rRaw) =
      serializePublicKey ⟨taggedMatrix (w κ) Abar
        (decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M)) 0, uvec⟩ := by
    rw [← huvecEq, ← hAbarEq, ← hM, pkBuildWord_eq, frdMatrixOfCols_nil]
  have hpkValid : isValidPublicKeyWord (n κ) (mbar κ) (w κ)
      (pkBuildWord (n κ) (mbar κ) (w κ) [] (ensureNonzeroBits uvecRaw)
        (ensureNonzeroBits aBarRaw) (ensureNonzeroBits rRaw)) = true := by
    rw [hpkEq]
    refine isValidPublicKeyWord_serializePublicKey hw _ huvecNe ?_
    simpa only [taggedMatrix, _root_.Matrix.toCols₁_fromCols] using hAbarNe
  exact ⟨Abar, M, uvec, hpkEq, hM.symm, hpkValid, hrValid, hrMem⟩

/-- Every key pair in the honest support of `wordKeyGen` at `1 ≤ n κ` and `1 ≤ w κ` has canonical
bit lengths and non-zero public key (and non-zero trapdoor when `1 ≤ mbar κ`), excluding the
all-zero pair `(zeroPK, zeroR)`. -/
theorem wordKeyGen_support_valid {n mbar w : ℕ → ℕ} {κ : ℕ}
    (hn : 1 ≤ n κ) (hw : 1 ≤ w κ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (wordKeyGen n mbar w κ)).support) :
    keys.1.length = n κ * (1 + mbar κ + n κ * w κ) * w κ ∧
      keys.2.length = mbar κ * (n κ * w κ) ∧
      true ∈ keys.1 ∧
      (1 ≤ mbar κ → true ∈ keys.2) := by
  obtain ⟨_, M, _, hpkEq, hrEq, hpkValid, -, hrMem⟩ := mem_support_wordKeyGen_decompose hn hw hkeys
  exact ⟨by rw [hpkEq, length_serializePublicKey]; rfl,
    by rw [hrEq, length_serializeTrapdoorBool],
    mem_true_of_isValidPublicKeyWord hpkValid, hrMem⟩

private structure EncCoins where
  sWord : List Bool
  ebar : List ℤ
  e1Raw : List ℕ
  e0 : ℤ

private enc_structure encEncCoins : EncCoins where
  sWord : encBits, ebar : (encList encIntBin), e1Raw : (encList encNat), e0 : encIntBin

private noncomputable def sampleEncCoins (n mbar w η b1 : ℕ) : ProbComp EncCoins := do
  let sWord ← BitString.sampleList (n * w)
  let ebar ← OracleComp.replicate mbar (ProbComp.sampleCenteredBinomial η)
  let e1Raw ← OracleComp.replicate (n * w) (ProbComp.sampleBinaryNat (b1 + 1))
  let e0 ← ProbComp.sampleCenteredBinomial η
  return ⟨sWord, ebar, e1Raw, e0⟩

private def encryptWithCoinsWord (n mbar w b1 : ℕ) (fBits pkWord tagWord : List Bool)
    (μ : Bool) (coins : EncCoins) : List Bool :=
  let huCols := frdCols w (flLift w fBits) (tagBitsToNat n tagWord)
  Cslib.Matrix.buildBinary 1 (pkCols n mbar w) w fun _ k =>
    let dotPk (col : ℕ) := ((List.range n).map fun i =>
      Cslib.Matrix.binaryEntry n w coins.sWord 0 i *
        Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i col).sum
    if k = 0 then
      signedMod w ((dotPk 0 : ℤ) + coins.e0 + (μ.toNat : ℤ) * ((2 ^ (w - 1) : ℕ) : ℤ))
    else if k - 1 < mbar then
      signedMod w ((dotPk k : ℤ) + coins.ebar.getD (k - 1) 0)
    else
      let off := k - 1 - mbar
      let sHu := ((List.range n).map fun i =>
        Cslib.Matrix.binaryEntry n w coins.sWord 0 i * frdEntry huCols i (off / w)).sum
      modSub w (dotPk k + 2 ^ (off % w) * sHu + coins.e1Raw.getD off 0) (2 ^ b1)

/-- Word-level MP12 encryption: validates `pkWord` (`0 < w κ`, canonical length, nonzero `uvec`,
and nonzero `Abar` when `0 < mbar κ`) and valid tag `tagWord`, returning the empty word `[]`
(independent of `μ`) on malformed, degenerate, or zero-tag inputs. -/
noncomputable def wordEncrypt (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool) : ProbComp (List Bool) :=
  if isValidPublicKeyWord (n κ) (mbar κ) (w κ) pkWord && isValidTagWord (n κ) tagWord then
    encryptWithCoinsWord (n κ) (mbar κ) (w κ) (b1 κ) (fCoeffs κ) pkWord tagWord μ <$>
      sampleEncCoins (n κ) (mbar κ) (w κ) (η κ) (b1 κ)
  else pure []

/-- Malformed or zero tags cause `wordEncrypt` to output the empty word independently of `μ`. -/
theorem wordEncrypt_of_isValidTagWord_eq_false (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool)
    (htag : isValidTagWord (n κ) tagWord = false) :
    wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ = pure [] := by
  simp [wordEncrypt, htag]

/-- Public-key words whose length differs from `n κ * (1 + mbar κ + n κ * w κ) * w κ` cause
`wordEncrypt` to output the empty word independently of `μ`. -/
theorem wordEncrypt_of_pkWord_length_ne (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool)
    (hpk : pkWord.length ≠ n κ * (1 + mbar κ + n κ * w κ) * w κ) :
    wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ = pure [] := by
  simp [wordEncrypt, isValidPublicKeyWord, pkCols, hpk]

/-- All-`false` public-key words (including `[]` and `zeroPK`) cause `wordEncrypt` to output the
empty word independently of `μ`. -/
theorem wordEncrypt_of_allFalse_pkWord (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (pkWord tagWord : List Bool) (μ : Bool) (hall : ∀ b ∈ pkWord, b = false) :
    wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ = pure [] := by
  simp [wordEncrypt, isValidPublicKeyWord_eq_false_of_allFalse _ _ _ hall]

/-- Word-level MP12 decryption with the real trapdoor (`H₀ = 0`): validates positive width,
canonical lengths and non-degeneracy of `rWord` and `pkWord`, valid tag `tagWord`, and canonical
ciphertext length before invoking `wordDecryptWithCore`. -/
def wordDecrypt (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool) : Option Bool :=
  if isValidTrapdoorWord (mbar κ) (n κ) (w κ) rWord &&
      isValidPublicKeyWord (n κ) (mbar κ) (w κ) pkWord then
    let fl := flLift (w κ) (fCoeffs κ)
    wordDecryptWithCore (n κ) (mbar κ) (w κ) (η κ) (2 ^ b1 κ) fl (GaloisRingArith.zero fl)
      rWord pkWord tagWord ctWord
  else none

/-- Malformed or zero tags are rejected by `wordDecrypt`. -/
theorem wordDecrypt_of_isValidTagWord_eq_false (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (htag : isValidTagWord (n κ) tagWord = false) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  unfold wordDecrypt
  split_ifs
  · exact wordDecryptWithCore_of_invalid _ _ _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl htag))
  · rfl

/-- Ciphertext words whose length differs from `(1 + mbar κ + n κ * w κ) * w κ` are rejected by
`wordDecrypt`. -/
theorem wordDecrypt_of_length_ne (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (hct : ctWord.length ≠ (1 + mbar κ + n κ * w κ) * w κ) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  unfold wordDecrypt
  split_ifs
  · exact wordDecryptWithCore_of_invalid _ _ _ _ _ _ _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inr hct))))
  · rfl

/-- Zero modulus width is rejected by `wordDecrypt`. -/
theorem wordDecrypt_of_width_zero (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool) (hw : w κ = 0) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, isValidPublicKeyWord, hw]

/-- Trapdoor words whose length differs from `mbar κ * (n κ * w κ)` are rejected by
`wordDecrypt`. -/
theorem wordDecrypt_of_rWord_length_ne (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (hr : rWord.length ≠ mbar κ * (n κ * w κ)) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, isValidTrapdoorWord, hr]

/-- Public-key words whose length differs from `n κ * (1 + mbar κ + n κ * w κ) * w κ` are rejected
by `wordDecrypt`. -/
theorem wordDecrypt_of_pkWord_length_ne (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (hpk : pkWord.length ≠ n κ * (1 + mbar κ + n κ * w κ) * w κ) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, isValidPublicKeyWord, pkCols, hpk]

/-- All-`false` public-key words (including `[]` and `zeroPK`) are rejected by `wordDecrypt`. -/
theorem wordDecrypt_of_allFalse_pkWord (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool) (hall : ∀ b ∈ pkWord, b = false) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  simp [wordDecrypt, isValidPublicKeyWord_eq_false_of_allFalse _ _ _ hall]

/-- All-`false` trapdoor words (including `[]` and `zeroR`) are rejected by `wordDecrypt` whenever
`1 ≤ mbar κ`, `1 ≤ n κ`, and `1 ≤ w κ`. -/
theorem wordDecrypt_of_allFalse_rWord (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (hmbar : 1 ≤ mbar κ) (hn : 1 ≤ n κ) (hw : 1 ≤ w κ) (hall : ∀ b ∈ rWord, b = false) :
    wordDecrypt n mbar w η b1 fCoeffs κ rWord pkWord tagWord ctWord = none := by
  have hpos : mbar κ * (n κ * w κ) ≠ 0 := (Nat.mul_pos hmbar (Nat.mul_pos hn hw)).ne'
  have hnot : true ∉ rWord := fun h => Bool.false_ne_true (hall true h).symm
  simp [wordDecrypt, isValidTrapdoorWord, hpos, hnot]

/-- The word-level MP12 tag-based public-key bit encryption family (`WordTagPKE`). -/
@[expose] noncomputable def wordTagPKE (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool) :
    WordTagPKE where
  keyGen := wordKeyGen n mbar w
  encrypt := wordEncrypt n mbar w η b1 fCoeffs
  decrypt := wordDecrypt n mbar w η b1 fCoeffs

/-! ### Exact encryption equivalence, correctness, and honest efficiency -/

private theorem encryptWithCoinsWord_eq {n mbar w b1 : ℕ} (hw : 1 ≤ w) {fBits : List Bool}
    (hdeg : fBits.length = n) (pkWord tagWord : List Bool) (μ : Bool)
    (s : Fin n → ZMod (2 ^ w)) (ebar : Fin mbar → ℤ) (e1Raw : List ℕ) (e0 : ℤ) :
    encryptWithCoinsWord n mbar w b1 fBits pkWord tagWord μ
        ⟨Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => s),
          List.ofFn ebar, e1Raw, e0⟩ =
      serializeCtBody (encryptCore (polyOfBits fBits) (decodePublicKey n mbar w pkWord)
        (decodeTag n tagWord) μ s ebar (decodeDyadicBox n w b1 e1Raw) e0) := by
  have hfrd := frdMatrixOfCols_tagBits hw hdeg tagWord
  refine buildBinary_eq_toBinary_packRow _ _ _ (fun _ => ?_) (fun _ j => ?_) (fun _ ⟨r, c⟩ => ?_)
  · have hbit : (((μ.toNat : ℤ) * ((2 ^ (w - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ w)) =
        LWE.encodeBit w μ := by cases μ <;> simp [LWE.encodeBit]
    simp only [↓reduceIte, encryptCore, natCast_signedMod, Int.cast_add, Int.cast_natCast, hbit,
      natCast_sum_range_mul, binaryEntry_toBinary_vec, dotProduct, decodePublicKey,
      Cslib.Matrix.ofBinary_apply]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, Nat.add_sub_cancel_left,
      j.isLt, encryptCore, natCast_signedMod, Int.cast_add, Int.cast_natCast, natCast_sum_range_mul,
      binaryEntry_toBinary_vec, trapdoorLWE, Pi.add_apply, _root_.Matrix.vecMul, dotProduct,
      tagMatrix, _root_.Matrix.fromCols_apply_inl, _root_.Matrix.toCols₁, _root_.Matrix.of_apply,
      decodePublicKey, unpackRowVec, Cslib.Matrix.ofBinary_apply, Function.comp_apply, Sum.elim_inl,
      List.getD_ofFn]
  · have hfrd_pt (i : Fin n) :
        (frdEntry (frdCols w (flLift w fBits) (tagBitsToNat n tagWord)) i.val r.val :
          ZMod (2 ^ w)) = frdMatrix w (polyOfBits fBits) (decodeTag n tagWord) i r :=
      congrFun (congrFun hfrd i) r
    dsimp only [encryptCore]
    rw [trapdoorLWE, Pi.add_apply, Function.comp_apply, Sum.elim_inr, vecMul_tagMatrix_inr]
    simp only [show ¬(1 + mbar + (finProdFinEquiv (r, c)).val = 0) by omega,
      show ¬(1 + mbar + (finProdFinEquiv (r, c)).val - 1 < mbar) by omega, ↓reduceIte,
      show 1 + mbar + (finProdFinEquiv (r, c)).val - 1 - mbar = (finProdFinEquiv (r, c)).val by
        omega,
      natCast_modSub, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub,
      Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, natCast_sum_range_mul,
      binaryEntry_toBinary_vec, _root_.Matrix.vecMul, dotProduct, _root_.Matrix.toCols₂,
      _root_.Matrix.of_apply, decodePublicKey, unpackRowVec, Cslib.Matrix.ofBinary_apply,
      decodeDyadicBox, finProdFinEquiv_val_div, finProdFinEquiv_val_mod, hfrd_pt]
    ring

private theorem eval_wordEncrypt_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ) {pkWord : List Bool}
    (hpk : isValidPublicKeyWord (n κ) (mbar κ) (w κ) pkWord = true) {tagWord : List Bool}
    (htag : isValidTagWord (n κ) tagWord = true) (μ : Bool) :
    ProbComp.eval (wordEncrypt n mbar w η b1 fCoeffs κ pkWord tagWord μ) =
      (ProbComp.eval (mp12Encrypt (wordParams n mbar w η b1 fCoeffs κ)
        (decodePublicKey (n κ) (mbar κ) (w κ) pkWord) (decodeTag (n κ) tagWord) μ)).map
          serializeCtBody := by
  have hebar := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (ProbComp.sampleCenteredBinomial (η κ)))).symm (mbar κ)
  simp only [wordEncrypt, hpk, htag, Bool.and_self, ↓reduceIte, sampleEncCoins, mp12Encrypt,
    wordParams, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    eval_sampleList_vec, hebar, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, id_eq]
  peel_binds s ebar
  rw [← eval_decodeDyadicBox (n κ) (w κ) (b1 κ), PMF.bind_map]
  dsimp only [Function.comp_def]
  peel_binds e1Raw e0
  rw [encryptWithCoinsWord_eq hw hdeg]

/-- Decryption correctness of the word-level Dual-Regev, Gaussian-free, single-bit MP12 variant
`wordTagPKE` on valid tags (step toward [MicciancioPeikert2012], Section 6.3, Lemma 6.2, p. 35 in
IACR ePrint 2011/501): at any valid security parameter, every honestly encrypted bit under any valid
tag decrypts to itself with probability `1`. -/
theorem wordTagPKE_correct_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hmargin_e : 4 * η κ < 2 ^ w κ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (wordKeyGen n mbar w κ)).support)
    {tagWord : List Bool} (htag : isValidTagWord (n κ) tagWord = true) (μ : Bool)
    {ctWord : List Bool}
    (hct : ctWord ∈
      (ProbComp.eval (wordEncrypt n mbar w η b1 fCoeffs κ keys.1 tagWord μ)).support) :
    wordDecrypt n mbar w η b1 fCoeffs κ keys.2 keys.1 tagWord ctWord = some μ := by
  have hw := one_le_of_margin hmargin
  have hn_pos : 1 ≤ n κ := hdeg ▸ pos_length_of_irreducible_polyOfBits hirr
  obtain ⟨Abar, M, uvec, hpkEq, hrEq, hpkValid, hrValid, -⟩ :=
    mem_support_wordKeyGen_decompose hn_pos hw hkeys
  rw [eval_wordEncrypt_valid hw hdeg hpkValid htag μ, hpkEq, decodePublicKey_serializePublicKey,
    PMF.mem_support_map_iff] at hct
  obtain ⟨ct, hct_supp, rfl⟩ := hct
  set R := decodeTrapdoor (mbar κ) (n κ) (w κ) (serializeTrapdoorBool M)
  have hR_mem : R ∈ (ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).trapS).support := by
    simp only [R, decodeTrapdoor_serializeTrapdoorBool, eval_trapS_wordParams,
      PMF.mem_support_map_iff]
    exact ⟨M, PMF.mem_support_uniformOfFintype _, rfl⟩
  have hzero := frdMatrixOfCols_zero hw ((length_flLift (w κ) (fCoeffs κ)).trans hdeg)
  have hdec := wordDecryptWithCore_eq (wordParams n mbar w η b1 fCoeffs κ) hw hdeg rfl hirr
    (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ))) (serializeTrapdoorBool M)
    (serializePublicKey ⟨taggedMatrix (w κ) Abar R 0, uvec⟩)
    tagWord (serializeCtBody ct) htag (length_serializeTrapdoorBool M) (length_serializePublicKey _)
    (length_serializeCtBody ct)
    (by
      simpa only [hzero, zero_add] using frdMatrix_isUnit hirr
        ((polyOfBits_natDegree _).trans hdeg) (decodeTag_ne_zero_of_isValidTagWord htag))
  simp only [hzero, decodePublicKey_serializePublicKey, decodeCtBody_serializeCtBody] at hdec
  rw [wordDecrypt, hrValid, hpkValid]
  simp only [Bool.and_self, ↓reduceIte, hrEq, hpkEq]
  refine hdec.trans ((PMF.mem_support_pure_iff _ _).mp ?_)
  rw [← mp12_correct (wordParams n mbar w η b1 fCoeffs κ)
    (wordParams_valid hdeg hirr hmargin hmargin_e) Abar hR_mem uvec
    (decodeTag_ne_zero_of_isValidTagWord htag) μ, ProbComp.eval_map, PMF.mem_support_map_iff]
  exact ⟨ct, hct_supp, rfl⟩

/-- Decryption correctness of the CHK-transformed word-level Dual-Regev, Gaussian-free, single-bit
MP12 variant: at any valid security parameter, when `encodeVK κ` maps every verification key in the
support of `OTS.keyGen κ` to a valid `n κ`-bit tag word, `TagPKE.wordDecrypt` recovers every
honestly encrypted bit with probability `1`. -/
theorem word_cca2_correct_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {OTS : WordSignatureScheme} {encodeVK : ℕ → List Bool → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hmargin_e : 4 * η κ < 2 ^ w κ)
    (hvk : ∀ keys ∈ (ProbComp.eval (OTS.keyGen κ)).support,
      isValidTagWord (n κ) (encodeVK κ keys.1) = true)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval
      (TagPKE.wordKeyGen (wordTagPKE n mbar w η b1 fCoeffs) κ)).support)
    (μ : Bool) {cWord : List Bool}
    (hc : cWord ∈ (ProbComp.eval
      (TagPKE.wordEncrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK κ keys.1 μ)).support) :
    TagPKE.wordDecrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK κ keys.2 cWord =
      some μ := by
  simp only [TagPKE.wordKeyGen, TagPKE.wordEncrypt, wordTagPKE] at hkeys hc
  supp_cases hkeys with ⟨k, hk, rfl⟩
  supp_cases hc with ⟨kOts, hkOts, ct, hct, σ, hσ, rfl⟩
  simp only [TagPKE.wordDecrypt, wordTagPKE, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, beq_self_eq_true, Bool.true_and,
    OTS.verify_sign κ kOts.1 kOts.2 hkOts ct σ hσ, ↓reduceIte]
  exact wordTagPKE_correct_valid hdeg hirr hmargin hmargin_e hk (hvk kOts hkOts) μ hct

/-- **Uniform strict PPT / polynomial-time efficiency of `wordTagPKE`**: key generation and
encryption are uniform strict PPT and decryption is deterministic polynomial-time for efficient
parameter schedules. -/
theorem isEfficient_wordTagPKE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits) :
    (wordTagPKE n mbar w η b1 fCoeffs).IsEfficient where
  keyGen := by
    have := isPPTOn_sampleList
    realize_ppt [wordTagPKE, wordKeyGen]
  encrypt := by
    have := isPPTOn_sampleList
    have := isPPTOn_sampleCenteredBinomial
    have := ComputableInPolyTime.intBin_natCast
    have hcoins : IsPPTOn TagPKE.encTagEncryptInput encEncCoins
        (fun p => sampleEncCoins (n p.1) (mbar p.1) (w p.1) (η p.1) (b1 p.1)) := by
      realize_ppt [sampleEncCoins]
    have hcore : ComputableInPolyTime
        (fun ((κ, pk, tag, μ), coins) =>
          encryptWithCoinsWord (n κ) (mbar κ) (w κ) (b1 κ) (fCoeffs κ) pk tag μ coins)
        (encProd TagPKE.encTagEncryptInput encEncCoins) encBits := by
      realize_ppt [encryptWithCoinsWord, flLift, tagBitsToNat, pkCols]
    realize_ppt [wordTagPKE, wordEncrypt]
  decrypt := by
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
        η p.1) TagPKE.encTagDecryptInput encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hη.comp (by fun_prop))
    have _ : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
        2 ^ b1 p.1) TagPKE.encTagDecryptInput encNat :=
      ComputableInPolyTime.binary_two_pow.comp (hb1.comp (by fun_prop))
    realize_ppt [wordTagPKE, wordDecrypt, flLift, GaloisRingArith.zero]

/-! ### Certified word-level Decision-LWE reduction (`wordReduction`) -/

/-- Explicit uniform strict-PPT word-level Decision-LWE distinguisher built from any
`WordSelTagAdversary`: commits to `tagWord`, builds the punctured public key `[Abar | -H_{tag} G -
Abar R]` from the `(mbar + 1)`-sample LWE word, answers non-challenge decryption queries via the
Galois-ring trapdoor inverter, embeds the LWE target vector into the smudged challenge ciphertext,
and tests whether the adversary guesses the hidden bit. -/
noncomputable def wordReduction (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) : Distinguisher := fun κ lweWord => do
  let commitOut ← A.commit κ
  if isValidTagWord (n κ) commitOut.1 then
    let rWord ← BitString.sampleList (mbar κ * (n κ * w κ))
    let fl := flLift (w κ) (fCoeffs κ)
    let negH := frdCols (w κ) fl (GaloisRingArith.neg (w κ) fl (tagBitsToNat (n κ) commitOut.1))
    let pkWord := pkBuildWord (n κ) (mbar κ) (w κ) negH
      (lweExtractUvec (n κ) (w κ) lweWord) (lweExtractAbar (n κ) (mbar κ) (w κ) lweWord) rWord
    let st1 ← runRedPhase n mbar w η b1 fCoeffs A.phase1
      ⟨κ, commitOut.1, rWord, pkWord, commitOut.2, pkWord⟩
    let μ ← ProbComp.uniform Bool
    let e1Raw ← OracleComp.replicate (n κ * w κ) (ProbComp.sampleBinaryNat (b1 κ + 1))
    let ctWord := smudgedCtWord (n κ) (mbar κ) (w κ) (b1 κ) lweWord rWord μ e1Raw
    let μ' ← runRedPhase n mbar w η b1 fCoeffs A.phase2
      ⟨κ, commitOut.1, rWord, pkWord, st1.1, ctWord⟩
    return (μ'.1 == μ)
  else
    ProbComp.uniform Bool

/-- **Uniform strict-PPT efficiency witness for `wordReduction`**: for efficient parameter schedules
and any uniform strict oracle-PPT `WordSelTagAdversary`, `wordReduction` is a uniform strict-PPT
word-level Decision-LWE distinguisher. -/
theorem isPPT_wordReduction {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    {A : WordSelTagAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordReduction n mbar w η b1 fCoeffs A) := by
  have := hA.commit
  have := isPPTOn_sampleList
  have := isPPTOn_runRedPhase hn hmbar hw hη hb1 hf hA.phase1
  have := isPPTOn_runRedPhase hn hmbar hw hη hb1 hf hA.phase2
  realize_ppt [wordReduction, flLift, tagBitsToNat, lweExtractUvec, lweExtractAbar,
    smudgedCtWord, trapdoorMaskSum, pkCols]

/-! ### Exact bridge to typed `mp12Scheme` and `mp12Reduction`, concrete bound, and security -/

private theorem eval_wordReduction_toBinary (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ) (hw : 1 ≤ w κ) (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (M : _root_.Matrix (Fin (mbar κ + 1)) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin (mbar κ + 1) → ZMod (2 ^ w κ)) :
    ProbComp.eval (wordReduction n mbar w η b1 fCoeffs A κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b))) =
      ProbComp.eval (mp12Reduction (wordParams n mbar w η b1 fCoeffs κ)
        (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr) M b) := by
  simp only [wordReduction, mp12Reduction, typedSelTagAdv, pmf_norm]
  peel_binds commitOut
  by_cases htag : isValidTagWord (n κ) commitOut.1 = true
  · simp only [htag, ↓reduceIte, ↓reduceDIte, eval_sampleList_trapdoor, eval_trapS_wordParams,
      pmf_norm, Function.comp_def]
    peel_binds Rbool
    have hneg : frdMatrixOfCols (w κ) (n κ) (frdCols (w κ) (flLift (w κ) (fCoeffs κ))
          (GaloisRingArith.neg (w κ) (flLift (w κ) (fCoeffs κ)) (tagBitsToNat (n κ) commitOut.1)))
        = -frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) commitOut.1) := by
      rw [frdMatrixOfCols_neg hw ((length_flLift _ _).trans hdeg), frdMatrixOfCols_tagBits hw hdeg]
    have hunit_ne : ∀ u : Fin (n κ) → ZMod 2, u ≠ 0 → u ≠ decodeTag (n κ) commitOut.1 →
        IsUnit (-frdMatrix (w κ) (polyOfBits (fCoeffs κ)) (decodeTag (n κ) commitOut.1) +
          frdMatrix (w κ) (polyOfBits (fCoeffs κ)) u) := fun u _ hneq => by
      simpa only [neg_add_eq_sub] using
        frdMatrix_sub_isUnit hirr ((polyOfBits_natDegree _).trans hdeg) hneq
    rw [lweExtractUvec_toBinary, lweExtractAbar_toBinary, pkBuildWord_eq, hneg,
      decodeTrapdoor_serializeTrapdoorBool]
    simp only [runRedPhase, ProbComp.eval_uniform,
      show (wordParams n mbar w η b1 fCoeffs κ).f = polyOfBits (fCoeffs κ) from rfl]
    simpa only [PMF.bind_map, Function.comp_def] using
      eval_twoPhaseWordGame_eq hw hdeg hirr htag _ _ hneg hunit_ne Rbool _
        (fun μ => (ProbComp.eval (OracleComp.replicate (n κ * w κ)
          (ProbComp.sampleBinaryNat (b1 κ + 1)))).map fun e1Raw =>
            smudgedCtWord (n κ) (mbar κ) (w κ) (b1 κ)
              (Cslib.Matrix.toBinary (LWE.augmentedMatrix M b)) (serializeTrapdoorBool Rbool) μ
              e1Raw)
        (fun μ => (ProbComp.eval (wordParams n mbar w η b1 fCoeffs κ).e1S).map fun e1 =>
          ⟨Sum.elim (fun j => b j.succ)
            (-((fun j => b j.succ) ᵥ* (Rbool.map fun x => (x.toNat : ℤ)).map Int.cast) +
              fun x => (e1 x : ZMod (2 ^ w κ))), b 0 + LWE.encodeBit (w κ) μ⟩)
        fun μ => by
          rw [show (wordParams n mbar w η b1 fCoeffs κ).e1S =
              sampleDyadicBox (Fin (n κ) × Fin (w κ)) (b1 κ) from rfl,
            ← eval_decodeDyadicBox (n κ) (w κ) (b1 κ), PMF.map_comp, PMF.map_comp]
          exact congrArg (PMF.map · _) (_root_.funext fun e1Raw => by
            simp only [Function.comp_def, smudgedCtWord_toBinary,
              decodeTrapdoor_serializeTrapdoorBool])
  · simp only [htag, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, ProbOracleComp.run_pure,
      ProbOracleComp.run_sample, pmf_norm, ProbComp.eval_uniform,
      uniform_bool_bind_beq _ (fun x => x), PMF.bind_const]

private theorem selTagOracle_eq_wordDecOracle {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {κ : ℕ} {rWord pkWord tagWord : List Bool}
    (hr : isValidTrapdoorWord (mbar κ) (n κ) (w κ) rWord = true)
    (hpk : isValidPublicKeyWord (n κ) (mbar κ) (w κ) pkWord = true) :
    (wordTagPKE n mbar w η b1 fCoeffs).selTagOracle κ rWord pkWord tagWord =
      wordDecOracle n mbar w η b1 fCoeffs κ (GaloisRingArith.zero (flLift (w κ) (fCoeffs κ)))
        tagWord rWord pkWord :=
  funext fun _ => funext fun _ => by
    simp [WordTagPKE.selTagOracle, wordTagPKE, wordDecrypt, wordDecOracle, hr, hpk]

/-- Concrete per-parameter selective-tag weak CCA advantage bound for `wordTagPKE` in terms of
the nonzero key-generation guard (`3 / 2 ^ (n κ * w κ)`), leftover-hash regularity (`lhlBound`),
dyadic smudging, and the Decision-LWE distinguishing advantage of `wordReduction`. -/
theorem word_selTagAdvantage_le (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (A : WordSelTagAdversary) (κ : ℕ)
    (hdeg : (fCoeffs κ).length = n κ)
    (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ) :
    Game.guessingAdvantage (ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ)) ≤
      (3 : ℝ≥0) / (2 ^ (n κ * w κ) : ℕ) +
      2 * lhlBound (n κ) (mbar κ) (w κ) +
        (((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) / (2 ^ (b1 κ + 1) : ℕ)) +
        Game.advantage
          (distinguishingGame
            (LWE.realEnsemble n (fun k => mbar k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) κ)
            (wordReduction n mbar w η b1 fCoeffs A κ))
          (distinguishingGame (LWE.uniformEnsemble n (fun k => mbar k + 1) w κ)
            (wordReduction n mbar w η b1 fCoeffs A κ)) := by
  have hw : 1 ≤ w κ := one_le_of_margin hmargin
  rcases Nat.eq_zero_or_pos (mbar κ) with hmbar0 | hmbar_pos
  · have hn_pos : 1 ≤ n κ := hdeg ▸ pos_length_of_irreducible_polyOfBits hirr
    have hlhl1 : (1 : ℝ≥0) ≤ 2 * lhlBound (n κ) (mbar κ) (w κ) := by
      rw [hmbar0, lhlBound, pow_zero, div_one, mul_div_cancel₀ _ two_ne_zero]
      simpa only [one_mul, NNReal.sqrt_one] using mul_le_mul'
        (by exact_mod_cast Nat.mul_pos hn_pos hw : (1 : ℝ≥0) ≤ ((n κ * w κ : ℕ) : ℝ≥0))
        (NNReal.sqrt_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))
    exact ((Game.advantage_le_one _ _).trans (le_add_of_le_right hlhl1)).trans
      (le_add_of_le_left le_self_add)
  have hmargin_e : 4 * η κ < 2 ^ w κ :=
    (Nat.mul_le_mul_left 4 ((Nat.le_mul_of_pos_left _ hmbar_pos).trans
      (Nat.le_add_left _ _))).trans_lt hmargin
  have hbound := mp12_selTagAdvantage_le (wordParams n mbar w η b1 fCoeffs κ)
    (wordParams_valid hdeg hirr hmargin hmargin_e) (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr)
    (closeTo_lhlReal_of_binaryTrapdoor (wordParams n mbar w η b1 fCoeffs κ) rfl)
    (smudge := ((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) / (2 ^ (b1 κ + 1) : ℕ)) fun t ht => by
      simpa only [wordParams, Fintype.card_prod, Fintype.card_fin, mul_one] using
        dyadicSmudging_closeTo (ι := Fin (n κ) × Fin (w κ)) (b1 κ) t (T := mbar κ * η κ)
          (by simpa [wordParams] using ht)
  have hclose : CloseTo (ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ))
      (ProbComp.eval ((mp12Scheme (wordParams n mbar w η b1 fCoeffs κ)).selTagGame
        (typedSelTagAdv n mbar w fCoeffs A κ hdeg hirr)))
      (((3 : ℝ≥0) / (2 ^ (n κ * w κ) : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    simp only [WordTagPKE.selTagGame, TagPKE.selTagGame, wordTagPKE, mp12Scheme, typedSelTagAdv,
      wordKeyGen, mp12KeyGen, ProbComp.eval_bind, eval_sampleList_matrix, eval_sampleList_trapdoor]
    simp only [eval_sampleList_vec, pmf_norm, ProbComp.eval_uniform, Function.comp_def]
    refine CloseTo.bind_right _ fun commitOut _ => ?_
    by_cases htag : isValidTagWord (n κ) commitOut.1 = true
    · simp only [htag, ↓reduceDIte, eval_trapS_wordParams, pmf_norm, Function.comp_def]
      refine closeTo_nonzeroKeyTriple hmbar_pos _ _ fun Abar Rbool uvec hAne hRne huvec => ?_
      rw [ensureNonzeroBits_toBinary_of_ne_zero hAne, ensureNonzeroBits_serializeTrapdoorBool_of_ne
        hRne, ensureNonzeroBits_toBinary_vec_of_ne_zero huvec, pkBuildWord_eq, frdMatrixOfCols_nil,
        decodeTrapdoor_serializeTrapdoorBool]
      have hpkV := isValidPublicKeyWord_serializePublicKey hw
        ⟨taggedMatrix (w κ) Abar (Rbool.map fun b => (b.toNat : ℤ)) 0, uvec⟩ huvec
        (by simpa only [taggedMatrix, _root_.Matrix.toCols₁_fromCols] using Or.inr hAne)
      rw [← wordTagPKE, selTagOracle_eq_wordDecOracle
        (isValidTrapdoorWord_serializeTrapdoorBool_of_ne hRne) hpkV]
      dsimp only [TagPKE.restrictedDec, mp12Decrypt]
      refine eval_twoPhaseWordGame_eq hw hdeg hirr htag _ 0
        (frdMatrixOfCols_zero hw ((length_flLift (w κ) (fCoeffs κ)).trans hdeg))
        (fun u hu0 _ => by
          simpa only [zero_add] using frdMatrix_isUnit hirr
            ((polyOfBits_natDegree _).trans hdeg) hu0)
        Rbool _ _ _ fun μ => by
        rw [eval_wordEncrypt_valid hw hdeg hpkV htag μ, decodePublicKey_serializePublicKey]
    · simp only [htag, ↓reduceDIte, wordEncrypt, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
        ProbOracleComp.run_pure, ProbOracleComp.run_sample, pmf_norm, ProbComp.eval_uniform,
        uniform_bool_bind_beq _ Prod.fst, uniform_bool_bind_beq _ (fun x => x), PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le
  exact (Game.advantage_triangle _ _ _).trans <| by
    simpa only [add_assoc, TagPKE.selTagAdvantage, LWE.advantage,
      LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble,
      ← eval_mp12ErrS_wordParams n mbar w η b1 fCoeffs κ, LWE.realGame, LWE.eval_realExperiment,
      LWE.randomGame, LWE.eval_randomExperiment, LWE.Distinguisher.ofWords,
      eval_wordReduction_toBinary n mbar w η b1 fCoeffs A κ hw hdeg hirr] using
      add_le_add (ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)) hbound

/-- Intermediate step toward a selective-tag weak CCA ([Kiltz2006], Section 3.2) variant of
[MicciancioPeikert2012], Section 6.3, Theorem 6.3 (p. 36, proof pp. 36–37 in IACR ePrint 2011/501),
formalizing the Dual-Regev, Gaussian-free, single-bit `uvec` variant with uniform `{0, 1}`
trapdoors, centered-binomial LWE noise, and dyadic-box interval smudging in place of coset encoding
and Gaussians (tracked under `#5293`, `#13172`).

For efficient parameter schedules eventually satisfying FRD degree/irreducibility, the inversion
margin `hmargin`, leftover-hash surplus `w κ * n κ + 2 * κ ≤ mbar κ`, and negligible smudging
inverse `Negligible (fun κ => (1 : ℝ≥0) / 2 ^ b1 κ)`, the library's `DecisionLWE` predicate with
`mbar + 1` samples and noise law `LWE.noiseLaw w η` implies
`(wordTagPKE n mbar w η b1 fCoeffs).SelTagCCA`. Because `hSmudge`, `hmargin`, and unary
polynomial-time `η` force a superpolynomial modulus-to-noise ratio `2 ^ w κ / η κ` (at least
quasipolynomial for `b1 κ = Θ((log κ) ^ 2)`, or exponential `2 ^ Ω(κ)` with `2 ^ w κ ≥ 2 ^ (κ + 3)`
under `κ ≤ b1 κ`, requiring `n κ = ω(κ)` to avoid polynomial-time lattice reduction), this assumes
`DecisionLWE` in the superpolynomial/subexponential modulus-to-noise regime rather than
Theorem 6.3's polynomial-modulus LWE. -/
theorem selTagCCA_of_decisionLWE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    (hdeg : ∀ᶠ κ in atTop, (fCoeffs κ).length = n κ)
    (hirr : ∀ᶠ κ in atTop, Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : ∀ᶠ κ in atTop, 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hLHL : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hSmudge : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ b1 κ))
    (hLWE : DecisionLWE n (fun κ => mbar κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    (wordTagPKE n mbar w η b1 fCoeffs).SelTagCCA := by
  intro A hA
  have hsource := hLWE.encoded (wordReduction n mbar w η b1 fCoeffs A)
    (isPPT_wordReduction hn hmbar hw hη hb1 hf hA)
  have hnw : PolynomiallyBounded (fun κ => n κ * w κ) :=
    hn.polynomiallyBounded.mul hw.polynomiallyBounded
  have hlhlNeg := negligible_lhlBound hnw hLHL
  have hsmudgeNeg :=
    hSmudge.polynomiallyBounded_mul
      (hnw.mul (hmbar.polynomiallyBounded.mul hη.polynomiallyBounded))
  have hnzNeg : Negligible (fun κ => (3 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ b1 κ)) :=
    hSmudge.const_mul 3
  have hle : ∀ᶠ κ in atTop,
      Game.guessingAdvantage (ProbComp.eval ((wordTagPKE n mbar w η b1 fCoeffs).selTagGame A κ)) ≤
        (3 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ b1 κ) +
        2 * lhlBound (n κ) (mbar κ) (w κ) +
          ((n κ * w κ * (mbar κ * η κ) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ b1 κ) +
          Game.advantage
            (distinguishingGame
              (LWE.realEnsemble n (fun k => mbar k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) κ)
              (wordReduction n mbar w η b1 fCoeffs A κ))
            (distinguishingGame (LWE.uniformEnsemble n (fun k => mbar k + 1) w κ)
              (wordReduction n mbar w η b1 fCoeffs A κ)) := by
    filter_upwards [hdeg, hirr, hmargin] with κ hd hi hm
    refine (word_selTagAdvantage_le n mbar w η b1 fCoeffs A κ hd hi hm).trans ?_
    have hn_pos : 1 ≤ n κ := hd ▸ pos_length_of_irreducible_polyOfBits hi
    have hb1_lt : 2 ^ b1 κ < 2 ^ w κ := by omega
    have hb1_le_nw : b1 κ ≤ n κ * w κ :=
      ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hb1_lt).le.trans
        (Nat.le_mul_of_pos_left _ hn_pos)
    have hpow_nw : (2 : ℝ≥0) ^ b1 κ ≤ (2 ^ (n κ * w κ) : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb1_le_nw
    have hpow : (2 : ℝ≥0) ^ b1 κ ≤ (2 ^ (b1 κ + 1) : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (b1 κ))
    rw [div_eq_mul_inv (3 : ℝ≥0), div_eq_mul_inv, one_div]
    gcongr
  negligible eventually hle

/-- Intermediate step toward IND-CCA2 security of the CHK-transformed word-level Dual-Regev,
Gaussian-free, single-bit MP12 variant (composing `selTagCCA_of_decisionLWE` with
`TagPKE.word_indcca2`; after [MicciancioPeikert2012], Section 6.3, p. 34 and Theorem 6.3, p. 36;
[CanettiHaleviKatz2004], Section 3, Theorem 1; [Kiltz2006], Section 4.1, Theorem 1; tracked under
`#5293`, `#13172`).

Under the library's `DecisionLWE` predicate in the superpolynomial/subexponential modulus-to-noise
regime forced by `hSmudge`, `hmargin`, and unary polynomial-time `η` (as documented on
`selTagCCA_of_decisionLWE`; unlike Theorem 6.3's polynomial-modulus LWE) and any strongly
unforgeable one-time word signature scheme (`WordSignatureScheme.OneTimeSUFCMA`) with a
polynomial-time injective verification-key-to-tag encoding `encodeVK`, the CHK-transformed scheme
is `Encryption.INDCCA2`-secure. Joint decryption correctness (`word_cca2_correct_valid`)
additionally requires `encodeVK κ` to map supported verification keys into valid `n κ`-bit tags,
which requires `n κ = ω(log κ)` when combined with `OneTimeSUFCMA`. -/
theorem indcca2_of_decisionLWE {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool}
    {OTS : WordSignatureScheme} {encodeVK : ℕ → List Bool → List Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hb1 : ComputableInPolyTime b1 encUnary encUnary)
    (hf : ComputableInPolyTime fCoeffs encUnary encBits)
    (hdeg : ∀ᶠ κ in atTop, (fCoeffs κ).length = n κ)
    (hirr : ∀ᶠ κ in atTop, Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : ∀ᶠ κ in atTop, 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ)
    (hLHL : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hSmudge : Negligible (fun κ => (1 : ℝ≥0) / 2 ^ b1 κ))
    (hLWE : DecisionLWE n (fun κ => mbar κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hOTS : OTS.OneTimeSUFCMA)
    (hencodeVK_poly : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hencodeVK_inj : ∀ κ, Function.Injective (encodeVK κ)) :
    Encryption.INDCCA2
      (TagPKE.wordKeyGen (wordTagPKE n mbar w η b1 fCoeffs))
      (TagPKE.wordEncrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK)
      (TagPKE.wordDecrypt (wordTagPKE n mbar w η b1 fCoeffs) OTS encodeVK) :=
  TagPKE.word_indcca2
    (isEfficient_wordTagPKE hn hmbar hw hη hb1 hf)
    (selTagCCA_of_decisionLWE hn hmbar hw hη hb1 hf hdeg hirr hmargin hLHL hSmudge hLWE)
    hOTS hencodeVK_poly hencodeVK_inj

end Cslib.Crypto.Protocols.MP12
