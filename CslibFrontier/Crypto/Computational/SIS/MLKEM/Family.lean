/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# The word-level K-PKE family

For a K-PKE parameter family `P : ℕ → Params`, `kpke P` is K-PKE as a word-level public-key
encryption family (`FujisakiOkamoto.WordPKE`), with native algorithms built from the residue-list
natives of `CslibFrontier.Crypto.Computational.SIS.MLKEM.Native`. At security parameter `κ`:

* public keys, secret keys and ciphertexts are the words of their residue lists
  (`encodePublicKey`, `encodeSecretKey`, `encodeCiphertext`); messages are words of `n` bits;
* key generation `keyGenWord (P κ) κ` draws every coefficient of the matrix `A` with the bounded
  modular sampler at `q.size + κ` fair bits, draws `s, e ← CBD_{η₁}^k` from fair bits by
  `SamplePolyCBD`, and returns the words of `(A, A s + e)` and `s`;
* deterministic encryption `encDetWord` decodes `coinLength (P κ)` fair coins into
  `r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`, `e₂ ← CBD_{η₂}` and encrypts; decryption `decWord` never
  fails.

The word algorithms realize the typed scheme `toExplicitCoinPKE (P κ)` of
`CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`: encryption with fair coins has exactly the
law of the word of `encrypt` with coins from `sampleCoins` (`eval_encDetWord_sampleList`),
decryption computes `decrypt` (`decWord_encode`), and key generation is K-PKE key generation with
an approximately uniform matrix (`eval_keyGenWord`), within `k * k * n / 2 ^ κ` of the exactly
uniform matrix of `keyGen` (`closeTo_keyGenWord`). With parameters computable in polynomial time
from the unary security parameter, the family is efficient (`kpke_isEfficient`), and its
ciphertexts fit the ciphertext space `ctLength` (`kpke_ciphertextFits`).

This is the family of `indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic`), IND-CPA of K-PKE with ideal coin
expansion. K-PKE itself expands its noise from seeds with a `PRF`; that family is `kpkePRF`
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFExpansion`), which shares the matrix sampler
`sampleMatrixResidues` and the key words `keyWords` with `keyGenWord`. This module makes no
security claim.

## Model differences from FIPS 203

* The matrix is drawn coefficientwise, approximately uniformly, rather than expanded from a seed
  by `SampleNTT`; coins are fair bits rather than `PRF` outputs.
* Polynomials are in coefficient form rather than the NTT domain, and keys and ciphertexts are
  words of residue lists rather than `ByteEncode` outputs.

## Main definitions

* `Cslib.Crypto.MLKEM.encPublicKeyResidues`, `Cslib.Crypto.MLKEM.encodePublicKey`,
  `Cslib.Crypto.MLKEM.encodeSecretKey`, `Cslib.Crypto.MLKEM.encodeCiphertext`: the words of keys
  and ciphertexts.
* `Cslib.Crypto.MLKEM.coinLength`, `Cslib.Crypto.MLKEM.ctLength`: the coin length and the
  ciphertext length bound.
* `Cslib.Crypto.MLKEM.encDetWord`, `Cslib.Crypto.MLKEM.decWord`, `Cslib.Crypto.MLKEM.keyGenWord`:
  the word algorithms, with `Cslib.Crypto.MLKEM.sampleMatrixResidues` and
  `Cslib.Crypto.MLKEM.keyWords` the matrix sampler and the key words of key generation.
* `Cslib.Crypto.MLKEM.kpke`: the word-level K-PKE family.

## Main results

* `Cslib.Crypto.MLKEM.eval_encDetWord_sampleList`, `Cslib.Crypto.MLKEM.decWord_encode`,
  `Cslib.Crypto.MLKEM.eval_keyGenWord`, `Cslib.Crypto.MLKEM.closeTo_keyGenWord`: the word
  algorithms realize K-PKE.
* `Cslib.Crypto.MLKEM.kpke_isEfficient`: `kpke P` is efficient for a polynomial-time family.
* `Cslib.Crypto.MLKEM.kpke_ciphertextFits`: ciphertexts fit their ciphertext space.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203]
-/

@[expose] public section

namespace Cslib.Crypto.MLKEM

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols.FujisakiOkamoto
open scoped ENNReal

/-! ### Words of keys and ciphertexts -/

/-- The layout of public-key words: the residue rows of `A`, framed, then the residue lists of
`b`. -/
abbrev encPublicKeyResidues : List (List (List ℕ)) × List (List ℕ) ↪ List Bool :=
  encProd encMatrixResidues encPolyVecResidues

/-- The word of a public key `(A, b)`: the residue rows of `A`, framed, then the residue lists of
`b` (`encPublicKeyResidues`). -/
def encodePublicKey {P : Params} (pk : PublicKey P) : List Bool :=
  encPublicKeyResidues (matrixResidues pk.1, polyVecResidues pk.2)

/-- The word of a secret key `s`: the residue lists of `s`. -/
def encodeSecretKey {P : Params} (s : SecretKey P) : List Bool :=
  encPolyVecResidues (polyVecResidues s)

/-- The word of a ciphertext `(c₁, c₂)`: the `d_u`-bit residue lists of `c₁`, framed, then the
`d_v`-bit residues of `c₂` (`encCiphertextResidues`). -/
def encodeCiphertext {P : Params} (ct : Ciphertext P) : List Bool :=
  encCiphertextResidues (polyVecResidues ct.1, polyResidues ct.2)

/-- The number of fair coins of one encryption: `2 η₁` bits for each coefficient of `r`, then
`2 η₂` bits for each coefficient of `e₁` and of `e₂`. -/
def coinLength (P : Params) : ℕ :=
  P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)) + P.n * (2 * P.η₂)

/-! ### Word algorithms -/

/-- The decoder of public-key words (`encPublicKeyResidues`). -/
def publicKeyDecoder : Decoder encPublicKeyResidues :=
  Decoder.pair (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))
    (Decoder.list (Decoder.list Decoder.nat))

/-- The decoder of ciphertext words (`encCiphertextResidues`). -/
def ciphertextDecoder : Decoder encCiphertextResidues :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat)) (Decoder.list Decoder.nat)

/-- Deterministic K-PKE encryption on words: decode the public key, decode the coins into
`r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`, `e₂ ← CBD_{η₂}` by `SamplePolyCBD`, and encrypt. -/
def encDetWord (P : Params) (pk m coins : List Bool) : List Bool :=
  let key := publicKeyDecoder.decode pk
  let L₁ := P.k * (P.n * (2 * P.η₁))
  let L₂ := P.k * (P.n * (2 * P.η₂))
  encCiphertextResidues
    (encryptResidues P key.1 key.2 m (cbdVecResidues P.k P.n P.q P.η₁ (coins.take L₁))
      (cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop L₁).take L₂))
      (cbdResidues P.n P.q P.η₂ (coins.drop (L₁ + L₂))))

/-- K-PKE decryption on words. It never fails. -/
def decWord (P : Params) (sk ct : List Bool) : Option (List Bool) :=
  let c := ciphertextDecoder.decode ct
  some (decryptResidues P ((Decoder.list (Decoder.list Decoder.nat)).decode sk) c.1 c.2)

/-- The residue rows of a `k × k` matrix whose coefficients are drawn independently by the
bounded modular sampler at `q.size + precision` fair bits. -/
noncomputable def sampleMatrixResidues (P : Params) (precision : ℕ) :
    ProbComp (List (List (List ℕ))) :=
  OracleComp.replicate P.k (OracleComp.replicate P.k
    (OracleComp.replicate P.n (ProbComp.sampleModNat (P.q.size + precision) P.q)))

/-- The public-key and secret-key words of K-PKE key generation from the residue rows of the
matrix `A` and the bits `sBits`, `eBits` from which `SamplePolyCBD` decodes `s, e ← CBD_{η₁}^k`:
the words of `(A, A s + e)` and of `s`. -/
def keyWords (P : Params) (A : List (List (List ℕ))) (sBits eBits : List Bool) :
    List Bool × List Bool :=
  (encPublicKeyResidues (A, publicKeyResidues P A (cbdVecResidues P.k P.n P.q P.η₁ sBits)
      (cbdVecResidues P.k P.n P.q P.η₁ eBits)),
    encPolyVecResidues (cbdVecResidues P.k P.n P.q P.η₁ sBits))

/-- K-PKE key generation on words with a uniform matrix drawn coefficientwise by the bounded
modular sampler at `q.size + precision` fair bits (`sampleMatrixResidues`), and
`s, e ← CBD_{η₁}^k` by `SamplePolyCBD` from fair bits. It returns the public-key and secret-key
words (`keyWords`). -/
noncomputable def keyGenWord (P : Params) (precision : ℕ) : ProbComp (List Bool × List Bool) := do
  let A ← sampleMatrixResidues P precision
  let sBits ← BitString.sampleList (P.k * (P.n * (2 * P.η₁)))
  let eBits ← BitString.sampleList (P.k * (P.n * (2 * P.η₁)))
  return keyWords P A sBits eBits

/-! ### Polynomial-time certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

attribute [local fun_prop]
  ComputableInPolyTime.cbdVecResidues
  ComputableInPolyTime.cbdResidues
  ComputableInPolyTime.encryptResidues
  ComputableInPolyTime.decryptResidues
  ComputableInPolyTime.publicKeyResidues

/-- Deterministic encryption on words, with computed parameters and inputs. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.encDetWord {P : α → Params}
    {pk m coins : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hpk : ComputableInPolyTime pk input encBits) (hm : ComputableInPolyTime m input encBits)
    (hcoins : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime (fun x => encDetWord (P x) (pk x) (m x) (coins x)) input encBits := by
  realize_ppt [Cslib.Crypto.MLKEM.encDetWord]

/-- Decryption on words, with computed parameters and inputs. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.decWord {P : α → Params}
    {sk ct : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hsk : ComputableInPolyTime sk input encBits) (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun x => decWord (P x) (sk x) (ct x)) input
      (encSilentOption encBits) := by
  realize_ppt [Cslib.Crypto.MLKEM.decWord]

/-- The matrix sampler is uniform strict PPT in the parameters and the unary precision. -/
theorem isPPTOn_sampleMatrixResidues :
    IsPPTOn (encProd encParams encUnary) encMatrixResidues
      (fun x => sampleMatrixResidues x.1 x.2) := by
  have _ : IsPPTOn (encProd encUnary encNat) encNat
      (fun p : ℕ × ℕ => ProbComp.sampleModNat p.1 p.2) :=
    isPPTOn_sampleModNat (.fst _ _) (.snd _ _)
  realize_ppt [sampleMatrixResidues]

/-- The key words, with computed parameters, matrix rows and bits. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.keyWords {P : α → Params}
    {A : α → List (List (List ℕ))} {sBits eBits : α → List Bool}
    (hP : ComputableInPolyTime P input encParams)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (hs : ComputableInPolyTime sBits input encBits)
    (he : ComputableInPolyTime eBits input encBits) :
    ComputableInPolyTime (fun x => keyWords (P x) (A x) (sBits x) (eBits x)) input
      (encProd encBits encBits) := by
  realize_ppt [Cslib.Crypto.MLKEM.keyWords]

attribute [local fun_prop] ComputableInPolyTime.keyWords

/-- Word key generation is uniform strict PPT in the parameters and the unary precision. -/
theorem isPPTOn_keyGenWord :
    IsPPTOn (encProd encParams encUnary) (encProd encBits encBits)
      (fun x => keyGenWord x.1 x.2) := by
  have _ := isPPTOn_sampleMatrixResidues
  realize_ppt [keyGenWord]

end PolyTime

/-! ### Laws of the word algorithms -/

section Laws

variable (P : Params) [NeZero P.q]

/-- **Coins from fair bits.** Decoding `coinLength P` uniform bits as `encDetWord` does gives the
residues of K-PKE's coin law `sampleCoins P`: `r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`,
`e₂ ← CBD_{η₂}`. -/
theorem uniformList_map_coinResidues :
    (BitString.uniformList (coinLength P)).map (fun coins =>
      (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁)))),
        cbdVecResidues P.k P.n P.q P.η₂
          ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take (P.k * (P.n * (2 * P.η₂)))),
        cbdResidues P.n P.q P.η₂
          (coins.drop (P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)))))) =
      (ProbComp.eval (sampleCoins P)).map fun (r, e₁, e₂) =>
        (polyVecResidues r, polyVecResidues e₁, polyResidues e₂) := by
  set L₁ := P.k * (P.n * (2 * P.η₁))
  set L₂ := P.k * (P.n * (2 * P.η₂))
  set L₃ := P.n * (2 * P.η₂)
  have hlen : coinLength P = L₁ + (L₂ + L₃) := by simp only [coinLength, L₁, L₂, L₃]; omega
  have h₁ := uniformList_map_cbdVecResidues P.k P.n P.q P.η₁
  have h₂ := uniformList_map_cbdVecResidues P.k P.n P.q P.η₂
  have h₃ := uniformList_map_cbdResidues P.n P.q P.η₂
  calc _ = (BitString.uniformList L₁).bind fun a => (BitString.uniformList L₂).bind fun b =>
        (BitString.uniformList L₃).bind fun c =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ a, cbdVecResidues P.k P.n P.q P.η₂ b,
            cbdResidues P.n P.q P.η₂ c) := by
        have hB := BitString.uniformList_bind_split L₁ (L₂ + L₃) fun front rest =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ front,
            cbdVecResidues P.k P.n P.q P.η₂ (rest.take L₂), cbdResidues P.n P.q P.η₂ (rest.drop L₂))
        rw [hlen, PMF.map]
        simp only [Function.comp_def, List.drop_drop] at hB ⊢
        rw [hB]
        congr 1 with front : 1
        exact BitString.uniformList_bind_split L₂ L₃ fun b c =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ front, cbdVecResidues P.k P.n P.q P.η₂ b,
            cbdResidues P.n P.q P.η₂ c)
    _ = ((BitString.uniformList L₁).map (cbdVecResidues P.k P.n P.q P.η₁)).bind fun r =>
        ((BitString.uniformList L₂).map (cbdVecResidues P.k P.n P.q P.η₂)).bind fun e₁ =>
          ((BitString.uniformList L₃).map (cbdResidues P.n P.q P.η₂)).bind fun e₂ =>
            PMF.pure (r, e₁, e₂) := by
        simp only [PMF.bind_map, Function.comp_def]
    _ = _ := by
        rw [h₁, h₂, h₃]
        simp only [sampleCoins, pmf_norm]

/-- **Encryption realizes K-PKE.** Encrypting `m` under the word of a public key `pk`, with
`coinLength P` fair coins, has the law of the word of K-PKE's encryption `encrypt P pk` of the
first `n` bits of `m` with coins drawn by `sampleCoins P`. -/
theorem eval_encDetWord_sampleList (pk : PublicKey P) (m : List Bool) :
    ProbComp.eval (do
      let coins ← BitString.sampleList (coinLength P)
      return encDetWord P (encodePublicKey pk) m coins) =
      (ProbComp.eval (sampleCoins P)).map fun coins =>
        encodeCiphertext (encrypt P pk (fun i => m.getD i false) coins) := by
  have hkey : publicKeyDecoder.decode (encodePublicKey pk) =
      (matrixResidues pk.1, polyVecResidues pk.2) :=
    publicKeyDecoder.decode_enc _
  have hlaw := congrArg (PMF.map fun (r, e₁, e₂) =>
      encCiphertextResidues
        (encryptResidues P (matrixResidues pk.1) (polyVecResidues pk.2) m r e₁ e₂))
    (uniformList_map_coinResidues P)
  simp only [PMF.map_comp, Function.comp_def, encryptResidues_eq] at hlaw
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, encDetWord, hkey]
  exact (PMF.bind_pure_comp _ _).trans (hlaw.trans rfl)

/-- **Key generation realizes K-PKE with an approximately uniform matrix.** The word key
generator draws `A` with independent coefficients from the bounded modular sampler at
`q.size + precision` fair bits and `s, e ← CBD_{η₁}^k`, and returns the words of the K-PKE keys
`(A, A s + e)` and `s`. -/
theorem eval_keyGenWord (precision : ℕ) :
    ProbComp.eval (keyGenWord P precision) = (do
      let A ← PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.n =>
        (ProbComp.eval (ProbComp.sampleModNat (P.q.size + precision) P.q)).map
          (Nat.cast : ℕ → ZMod P.q)
      let s ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      let e ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      return (encodePublicKey (P := P) (moduleLWEKeyGen A s e), encodeSecretKey (P := P) s)) := by
  have hA := eval_sampleModNat_coefficients P.k P.k P.n (P.q.size + precision) P.q
  have hs := uniformList_map_cbdVecResidues P.k P.n P.q P.η₁
  calc _ = (ProbComp.eval (OracleComp.replicate P.k (OracleComp.replicate P.k
        (OracleComp.replicate P.n (ProbComp.sampleModNat (P.q.size + precision) P.q))))).bind
          fun A => ((BitString.uniformList (P.k * (P.n * (2 * P.η₁)))).map
            (cbdVecResidues P.k P.n P.q P.η₁)).bind fun s =>
              ((BitString.uniformList (P.k * (P.n * (2 * P.η₁)))).map
                (cbdVecResidues P.k P.n P.q P.η₁)).bind fun e =>
                  PMF.pure (encPublicKeyResidues (A, publicKeyResidues P A s e),
                    encPolyVecResidues s) := by
        simp only [keyGenWord, sampleMatrixResidues, keyWords, BitString.eval_sampleList, pmf_norm]
    _ = _ := by
        rw [hA, hs]
        simp only [pmf_norm]
        congr 1 with A : 1
        congr 1 with s : 1
        congr 1 with e : 1
        have hpk := publicKeyResidues_eq P A s e
        simp only [encodePublicKey, encodeSecretKey, moduleLWEKeyGen, ← hpk]
        rfl

/-- The public key of the word key generator is within `k * k * n / 2 ^ precision` of the word of
the public key of K-PKE's key generation `keyGen P`, whose matrix is exactly uniform. -/
theorem closeTo_keyGenWord (precision : ℕ) :
    CloseTo ((ProbComp.eval (keyGen P)).map fun keys => encodePublicKey (P := P) keys.1)
      ((ProbComp.eval (keyGenWord P precision)).map Prod.fst)
      ((P.k : ℝ≥0∞) * P.k * P.n / 2 ^ precision) := by
  have h := (closeTo_uniform_pi_sampleModNat_precision P.k P.k P.n precision P.q).bind_left
    fun A => (do
      let s ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      let e ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      return encodePublicKey (P := P) (moduleLWEKeyGen A s e))
  rw [eval_keyGenWord]
  convert h using 1
  · simp only [keyGen, ProbComp.eval_uniform, pmf_norm]
  · simp only [pmf_norm]
    rfl

end Laws

/-- The bound on the length of ciphertext words: `k` framed residue lists and one residue list, each
of at most `n` residues of `d_u` and `d_v` bits. -/
def ctLength (P : Params) : ℕ :=
  2 * (P.k * (2 * (P.n * (2 * P.du + 1)) + 1)) + 1 + P.n * (2 * P.dv + 1)

/-- **K-PKE as a word-level public-key encryption family.** At security parameter `κ`, the scheme
uses the parameters `P κ`: messages are words of `n` bits, coins are `coinLength (P κ)` fair bits,
ciphertexts are words of length at most `ctLength (P κ)`, and key generation draws the matrix at
precision `κ`. -/
noncomputable def kpke (P : ℕ → Params) : WordPKE where
  msgLen κ := (P κ).n
  coinLen κ := coinLength (P κ)
  ctLen κ := ctLength (P κ)
  keyGen κ := keyGenWord (P κ) κ
  encDet κ := encDetWord (P κ)
  dec κ := decWord (P κ)

/-- **K-PKE is an efficient word-level family** whenever its parameters are computable in
polynomial time from the unary security parameter. -/
theorem kpke_isEfficient {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams) :
    (kpke P).IsEfficient where
  msgLen := by realize_ppt [kpke]
  coinLen := by realize_ppt [kpke, coinLength]
  ctLen := by realize_ppt [kpke, ctLength]
  keyGen := by
    have _ := isPPTOn_keyGenWord
    realize_ppt [kpke]
  encDet := by
    have _ := @ComputableInPolyTime.encDetWord
    realize_ppt [kpke]
  dec := by
    have _ := @ComputableInPolyTime.decWord
    realize_ppt [kpke]

private theorem length_encList_encNat_le {n d : ℕ} {xs : List ℕ} (hlen : xs.length ≤ n)
    (hx : ∀ x ∈ xs, x < 2 ^ d) : (encList encNat xs).length ≤ n * (2 * d + 1) := by
  rw [length_encList]
  exact (List.sum_map_le_length_mul (c := 2 * d + 1) fun x hxs => by
    have := length_encNat_le_of_lt_two_pow (hx x hxs)
    omega).trans (Nat.mul_le_mul_right _ hlen)

private theorem lt_of_mem_compressResidues {q d x : ℕ} {a : List ℕ}
    (hx : x ∈ compressResidues q d a) : x < 2 ^ d := by
  simp only [compressResidues, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have hp : (0 : ℤ) < ((2 ^ d : ℕ) : ℤ) := by positivity
  rw [ZMod.modulusSwitchResidue]
  have h₁ := Int.emod_nonneg ((2 * ((2 ^ d : ℕ) : ℤ) * y + q) / (2 * (q : ℤ))) hp.ne'
  have h₂ := Int.emod_lt_of_pos ((2 * ((2 ^ d : ℕ) : ℤ) * y + q) / (2 * (q : ℤ))) hp
  omega

/-- Ciphertext words are at most `ctLength P` bits long, for every public-key word, message and
coin word. -/
theorem length_encDetWord_le (P : Params) (pk m coins : List Bool) :
    (encDetWord P pk m coins).length ≤ ctLength P := by
  simp only [encDetWord, encCiphertextResidues, encProd_apply, List.length_append, length_delimit,
    encryptResidues, ctLength]
  have hcomp {d : ℕ} {xs : List ℕ} (hxs : xs.length ≤ P.n) :
      (encList encNat (compressResidues P.q d xs)).length ≤ P.n * (2 * d + 1) :=
    length_encList_encNat_le (by simpa [compressResidues] using hxs)
      fun _ hx => lt_of_mem_compressResidues hx
  have hu : (encPolyVecResidues (((List.range P.k).map fun i =>
      addResidues P.q (negacyclicInnerResidues P.n P.q
        ((publicKeyDecoder.decode pk).1.map fun row => row.getD i [])
        (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁))))))
        ((cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take
          (P.k * (P.n * (2 * P.η₂))))).getD i [])).map (compressResidues P.q P.du))).length ≤
      P.k * (2 * (P.n * (2 * P.du + 1)) + 1) := by
    rw [encPolyVecResidues, length_encList, List.map_map, List.map_map]
    refine (List.sum_map_le_length_mul (c := 2 * (P.n * (2 * P.du + 1)) + 1) fun i _ => ?_).trans_eq
      (by simp)
    have hle : (addResidues P.q (negacyclicInnerResidues P.n P.q
        ((publicKeyDecoder.decode pk).1.map fun row => row.getD i [])
        (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁))))))
        ((cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take
          (P.k * (P.n * (2 * P.η₂))))).getD i [])).length ≤ P.n :=
      ((length_addResidues _ _ _).trans_le (Nat.min_le_left _ _)).trans
        (by simp [negacyclicInnerResidues])
    have := hcomp (d := P.du) hle
    dsimp only [Function.comp_apply]
    omega
  have hv := hcomp (d := P.dv)
    (((length_addResidues P.q _ (messageResidues P.n P.q m)).trans_le (Nat.min_le_left _ _)).trans
    (((length_addResidues P.q _ (cbdResidues P.n P.q P.η₂
      (coins.drop (P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)))))).trans_le
        (Nat.min_le_left _ _)).trans
      (by simp [negacyclicInnerResidues] :
        (negacyclicInnerResidues P.n P.q (publicKeyDecoder.decode pk).2
          (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁)))))).length ≤ P.n)))
  omega

/-- **K-PKE ciphertexts fit their ciphertext space.** -/
theorem kpke_ciphertextFits (P : ℕ → Params) : (kpke P).CiphertextFits :=
  fun κ pk _ _ m r _ _ => length_encDetWord_le (P κ) pk m r

/-- Decrypting the word of a ciphertext under the word of a secret key computes `decrypt`. -/
theorem decWord_encode (P : Params) [NeZero P.q] (s : SecretKey P) (ct : Ciphertext P) :
    decWord P (encodeSecretKey s) (encodeCiphertext ct) = some (List.ofFn (decrypt P s ct)) := by
  simp only [decWord, encodeSecretKey, encodeCiphertext, ciphertextDecoder.decode_enc,
    Decoder.decode_enc, decryptResidues_eq]

end Cslib.Crypto.MLKEM
