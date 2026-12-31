/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.McEliece.FiniteOW
public import CslibFrontier.Crypto.Protocols.McEliece.Samplers
public import CslibFrontier.Crypto.Computational.Encryption.OneWay
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level McEliece and Niederreiter OW-CPA equivalence

This module implements the uniform strict-PPT word-level Li–Deng–Wang (1994) OW-CPA equivalence
over `List Bool` ciphertexts and keys using the dual-code linear algebra and `FiniteCode` package
in `CslibFrontier.Crypto.Protocols.McEliece.FiniteOW`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.WordCodeSample`,
  `Cslib.Crypto.Protocols.McEliece.encWordCodeSample`: sampled secret binary linear code
  `(G, H)` with secret decoding trapdoor `td`, and its canonical `enc_structure` encoding.
* `Cslib.Crypto.Protocols.McEliece.WordCodeParams`: asymptotic randomized secret-code family
  with a strict-PPT per-key code/trapdoor sampler `codeGen` and polynomial-time trapdoor decoders.
* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE`: strict-PPT word-level McEliece and
  Niederreiter PKEs using the certified samplers from `Samplers.lean` and
  `Cslib.Probability.sampleSubsetProgram`.
* `Cslib.Crypto.Protocols.McEliece.WordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.WordNiederreiterOWCPA`: asymptotic uniform strict-PPT OW-CPA
  security predicates (`mcElieceWordOWAdvantage`, `niederreiterWordOWAdvantage`).
* `Cslib.Crypto.Protocols.McEliece.mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterToMcElieceWord`: certified strict-PPT word-level
  OW-CPA reductions in both directions.

## Main results

* `Cslib.Crypto.Protocols.McEliece.eval_mcElieceWordKeyGen_none_le`,
  `Cslib.Crypto.Protocols.McEliece.eval_niederreiterWordKeyGen_none_le`,
  `Cslib.Crypto.Protocols.McEliece.toOuterMeasure_mcElieceWordKeyGen_unmasked_scrambler_le`,
  `Cslib.Crypto.Protocols.McEliece.toOuterMeasure_niederreiterWordKeyGen_unmasked_scrambler_le`:
  exhaustion-probability bounds and uniform `|GL|⁻¹` caps on unmasked scramblers.
* `Cslib.Crypto.Protocols.McEliece.mcElieceWordPKE_correct`,
  `Cslib.Crypto.Protocols.McEliece.niederreiterWordPKE_correct`: word-level decryption
  completeness theorems on emitted key pairs.
* `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_mcElieceWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordKeyGen`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterWordEncrypt`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_niederreiterWordDecrypt`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_mcElieceToNiederreiterWord`,
  `Cslib.Crypto.Protocols.McEliece.isPPTOn_niederreiterToMcElieceWord`: uniform strict-PPT and
  polynomial-time certificates.
* `Cslib.Crypto.Protocols.McEliece.owAdvantage_niederreiter_le_mcElieceWord`,
  `Cslib.Crypto.Protocols.McEliece.owAdvantage_mcEliece_le_niederreiterWord`: concrete TV-distance
  advantage bounds via `CloseTo`.
* `Cslib.Crypto.Protocols.McEliece.wordNiederreiterOWCPA_of_wordMcElieceOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_of_wordNiederreiterOWCPA`,
  `Cslib.Crypto.Protocols.McEliece.wordMcElieceOWCPA_iff_wordNiederreiterOWCPA`: asymptotic
  word-level OW-CPA equivalence (`WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params`).

## Security scope

Only OW-CPA (one-wayness under chosen-plaintext attack) for a given randomized secret-code family
`params` is claimed or proved; IND-CPA, CCA2 (e.g., Fujisaki-Okamoto), and pseudorandomness/key
indistinguishability of structured Goppa matrices are outside scope. Both `mcElieceWordKeyGen` and
`niederreiterWordKeyGen` sample a fresh secret code and decoding trapdoor `(G, H, td)` from
`params.codeGen κ` on every key generation, mask `G` or `H` with fresh `(S, P)` or `(M, P)`, and
store `td` inside `sk` (never exposing `G`, `H`, or `td` in `pk`). Three formal-setting boundaries
apply relative to textbook presentations:

1. **Uniform strict PPT adversaries:** `WordMcElieceOWCPA` and `WordNiederreiterOWCPA` quantify
   over uniform strict-PPT adversaries (`IsPPTOn`) rather than algorithms whose runtime bound may
   fail with negligible probability.
2. **Approximate uniform samplers with explicit failure:** `sampleGLBits`, `samplePermList`, and
   `sampleSubsetProgram` are within `2^(-κ)` total variation distance of exact uniform rather than
   exact uniform; `sampleGLBits` and `samplePermList` return `none` on retry exhaustion (and key
   generation / OW-CPA experiments fail closed rather than substituting unmasked identity keys).
3. **Total per-key code sampler with fixed trapdoor length:** `params.codeGen κ` is a total
   strict-PPT `ProbComp WordCodeSample` sampler supported on valid `FiniteCode` instances whose
   secret trapdoors have fixed polynomial bit-length `params.trapdoorLen κ`.

## References

* `[LiDengWang1994]` Y.-X. Li, R. H. Deng, and X.-M. Wang, *On the Equivalence of McEliece's and
  Niederreiter's Public-Key Cryptosystems*, IEEE Transactions on Information Theory 40(1),
  pp. 271–273, 1994, doi:10.1109/18.272496 (bibliographic metadata verified; internal section and
  theorem locators unverified pending primary-text inspection).
* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 12.6, Attack Game 12.6 and Definition 12.5, p. 495.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Cslib.BitString Cslib.BitString.LinearHash
open scoped ENNReal NNReal

/-! ### 1. Word-level code parameters and polytime projections -/

section Params

/-- Sampled secret binary linear code and decoding trapdoor emitted per key by
`WordCodeParams.codeGen`: row-major encoded generator matrix `genMat` (`k * n` bits),
row-major encoded parity-check matrix `parityMat` (`r * n` bits), and secret decoding trapdoor
`trapdoor`. -/
structure WordCodeSample where
  /-- Row-major encoded generator matrix `G` (`k * n` bits). -/
  genMat : List Bool
  /-- Row-major encoded parity-check matrix `H` (`r * n` bits). -/
  parityMat : List Bool
  /-- Secret decoding trapdoor stored inside the secret key. -/
  trapdoor : List Bool
  deriving DecidableEq, Repr

/-- Bit-string encoding of `WordCodeSample`: frames `genMat` and `parityMat` with `encBits`,
followed by unframed `trapdoor` (`encBits`). -/
enc_structure encWordCodeSample : WordCodeSample where
  genMat : encBits,
  parityMat : encBits,
  trapdoor : encBits

/-- Asymptotic randomized secret-code family `(k, r, n, t, trapdoorLen)` for word-level McEliece
and Niederreiter schemes: `codeGen κ` samples a fresh secret binary linear code `(G, H)` together
with a secret decoding trapdoor `td` in uniform strict PPT, and `decodeWord` / `synDecodeWord`
decode in polynomial time given `(κ, td, ·)`. -/
structure WordCodeParams where
  /-- Code message dimension `k(κ)`. -/
  dim : ℕ → ℕ
  /-- Code co-dimension `r(κ) = n(κ) - k(κ)`. -/
  codim : ℕ → ℕ
  /-- Block length `n(κ)`. -/
  blockLen : ℕ → ℕ
  /-- Error Hamming weight `t(κ)`. -/
  weight : ℕ → ℕ
  /-- Bit length of the secret decoding trapdoor emitted by `codeGen κ`. -/
  trapdoorLen : ℕ → ℕ
  /-- Randomized strict-PPT per-key secret-code and trapdoor sampler. -/
  codeGen : ℕ → ProbComp WordCodeSample
  /-- Polynomial-time bounded-distance word decoder taking `(κ, td, y)`. -/
  decodeWord : ℕ → List Bool → List Bool → Option (List Bool)
  /-- Polynomial-time bounded-weight syndrome decoder taking `(κ, td, s)`. -/
  synDecodeWord : ℕ → List Bool → List Bool → Option (List Bool)
  weight_le_blockLen : ∀ κ, weight κ ≤ blockLen κ
  dim_poly : ComputableInPolyTime dim encUnary encUnary
  blockLen_poly : ComputableInPolyTime blockLen encUnary encUnary
  weight_poly : ComputableInPolyTime weight encUnary encUnary
  trapdoorLen_poly : ComputableInPolyTime trapdoorLen encUnary encUnary
  codeGen_ppt : IsPPTOn encUnary encWordCodeSample codeGen
  decodeWord_poly : ComputableInPolyTime
    (fun ⟨κ, td, y⟩ => decodeWord κ td y) (encKeyedInput encBits) (encSilentOption encBits)
  synDecodeWord_poly : ComputableInPolyTime
    (fun ⟨κ, td, s⟩ => synDecodeWord κ td s) (encKeyedInput encBits) (encSilentOption encBits)
  codeGen_valid : ∀ (κ : ℕ) (sample : WordCodeSample),
    sample ∈ (ProbComp.eval (codeGen κ)).support →
    sample.trapdoor.length = trapdoorLen κ ∧
      ∃ code : FiniteCode (dim κ) (codim κ) (blockLen κ),
        weight κ ≤ code.t ∧
        sample.genMat = matToBits code.G ∧
        sample.parityMat = matToBits code.H ∧
        (∀ y : Fin (blockLen κ) → ZMod 2,
          (decodeWord κ sample.trapdoor (Cslib.BitString.zmodToBits y)).map
              (Cslib.BitString.bitsToZMod (dim κ)) = code.decode y) ∧
        (∀ s : Fin (codim κ) → ZMod 2,
          (synDecodeWord κ sample.trapdoor (Cslib.BitString.zmodToBits s)).map
              (Cslib.BitString.bitsToZMod (blockLen κ)) = code.synDecode s)

/-- Derived polynomial-time computability of `params.codim = params.blockLen - params.dim`. -/
theorem WordCodeParams.codim_poly (params : WordCodeParams) :
    ComputableInPolyTime params.codim encUnary encUnary := by
  have hcod : params.codim = fun κ => params.blockLen κ - params.dim κ := funext fun κ => by
    obtain ⟨sample, hsample⟩ := (ProbComp.eval (params.codeGen κ)).support_nonempty
    obtain ⟨_, code, _⟩ := params.codeGen_valid κ sample hsample
    have := code.dim_add
    omega
  rw [hcod]
  exact params.blockLen_poly.unary_sub' params.dim_poly

section PolyProps

variable {α : Type} {input : α ↪ List Bool} (params : WordCodeParams)

@[fun_prop]
private theorem computableInPolyTime_wordDim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.dim (f a)) input encUnary :=
  params.dim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordCodim {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.codim (f a)) input encUnary :=
  params.codim_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordBlockLen {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.blockLen (f a)) input encUnary :=
  params.blockLen_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordWeight {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.weight (f a)) input encUnary :=
  params.weight_poly.comp hf

@[fun_prop]
private theorem computableInPolyTime_wordTrapdoorLen {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => params.trapdoorLen (f a)) input encUnary :=
  params.trapdoorLen_poly.comp hf

@[fun_prop]
private theorem isPPTOn_wordCodeGen {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    IsPPTOn input encWordCodeSample (fun a => params.codeGen (f a)) :=
  params.codeGen_ppt.preprocess hf

@[fun_prop]
private theorem computableInPolyTime_wordDecode {f : α → ℕ} {td w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary)
    (htd : ComputableInPolyTime td input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.decodeWord (f a) (td a) (w a)) input
      (encSilentOption encBits) := by
  have h : ComputableInPolyTime (fun a => (f a, td a, w a)) input (encKeyedInput encBits) := by
    realize_ppt
  exact params.decodeWord_poly.comp h

@[fun_prop]
private theorem computableInPolyTime_wordSynDecode {f : α → ℕ} {td w : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary)
    (htd : ComputableInPolyTime td input encBits)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => params.synDecodeWord (f a) (td a) (w a)) input
      (encSilentOption encBits) := by
  have h : ComputableInPolyTime (fun a => (f a, td a, w a)) input (encKeyedInput encBits) := by
    realize_ppt
  exact params.synDecodeWord_poly.comp h

@[fun_prop]
private theorem computableInPolyTime_wordReplicateFalse {len : α → ℕ}
    (hlen : ComputableInPolyTime len input encUnary) :
    ComputableInPolyTime (fun a => List.replicate (len a) false) input encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp hlen

end PolyProps

end Params

/-! ### 2. Bitstring / GF(2) helper lemmas -/

section Helpers

private theorem bitsToZMod_wordHash {r c : ℕ} {Mbits vbits : List Bool}
    (hv : vbits.length = c) :
    Cslib.BitString.bitsToZMod r (wordHash r Mbits vbits) =
      Matrix.mulVec (matFromBits r c Mbits) (Cslib.BitString.bitsToZMod c vbits) := by
  rw [wordHash_eq hv, Cslib.BitString.bitsToZMod_zmodToBits]

private theorem bitsToZMod_vecMatBits {r c : ℕ} {Gbits mbits : List Bool}
    (hm : mbits.length = r) :
    Cslib.BitString.bitsToZMod c (vecMatBits r c Gbits mbits) =
      Matrix.vecMul (Cslib.BitString.bitsToZMod r mbits) (matFromBits r c Gbits) := by
  rw [vecMatBits_eq hm, Cslib.BitString.bitsToZMod_zmodToBits]

private theorem bitsToZMod_injective {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n)
    (h : Cslib.BitString.bitsToZMod n u = Cslib.BitString.bitsToZMod n v) : u = v := by
  rw [← Cslib.BitString.zmodToBits_bitsToZMod hu, ← Cslib.BitString.zmodToBits_bitsToZMod hv, h]

private theorem zmodToBits_injective {n : ℕ} :
    Function.Injective (@Cslib.BitString.zmodToBits n) := by
  intro u v huv
  have h := congrArg (Cslib.BitString.bitsToZMod n) huv
  simpa only [Cslib.BitString.bitsToZMod_zmodToBits] using h

private theorem zmod2_add_eq_sub {n : ℕ} (x y : Fin n → ZMod 2) : x + y = x - y := by
  ext i
  have h : ∀ a b : ZMod 2, a + b = a - b := by decide
  exact h (x i) (y i)

private theorem matFromBits_rightInverseBits_eq_inv {m : ℕ} {Mbits : List Bool}
    (hunit : IsUnit (matFromBits m m Mbits).det) :
    matFromBits m m (rightInverseBits m m Mbits) = (matFromBits m m Mbits)⁻¹ := by
  have hM_mul : matFromBits m m Mbits * (matFromBits m m Mbits)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hrank : (matFromBits m m Mbits).rank = m := by
    refine le_antisymm ((matFromBits m m Mbits).rank_le_card_height.trans (by simp)) ?_
    have hle := Matrix.rank_mul_le_left (matFromBits m m Mbits) (matFromBits m m Mbits)⁻¹
    simpa [hM_mul, Matrix.rank_one] using hle
  have hR := rightInverseBits_spec hrank
  calc matFromBits m m (rightInverseBits m m Mbits)
      = 1 * matFromBits m m (rightInverseBits m m Mbits) := (Matrix.one_mul _).symm
    _ = ((matFromBits m m Mbits)⁻¹ * matFromBits m m Mbits) *
          matFromBits m m (rightInverseBits m m Mbits) := by
        rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (matFromBits m m Mbits)⁻¹ := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

private theorem length_mulBinary_one (r m c : ℕ) (A B : List Bool) :
    (Cslib.Matrix.mulBinary r m c 1 A B).length = r * c := by
  simp [Cslib.Matrix.mulBinary]

private theorem matFromBits_mulBinary (r m c : ℕ) (A B : List Bool) :
    matFromBits r c (Cslib.Matrix.mulBinary r m c 1 A B) =
      matFromBits r m A * matFromBits m c B :=
  Cslib.Matrix.ofBinary_mulBinary r m c 1 A B

private theorem mulBinary_reindex_eq {r m n : ℕ} (h : m = r) (Mbits Hbits : List Bool) :
    matFromBits r n (Cslib.Matrix.mulBinary r m n 1 Mbits Hbits) =
      matFromBits r r Mbits *
        Matrix.reindex (finCongr h) (Equiv.refl (Fin n)) (matFromBits m n Hbits) := by
  subst h
  simp [matFromBits_mulBinary]

private theorem permMatBits_permOfEquiv {n : ℕ} (P : Equiv.Perm (Fin n)) :
    permMatBits n (permOfEquiv P) = matToBits (P.permMatrix (ZMod 2)) := by
  rw [← matFromBits_permMatBits P, matToBits_matFromBits (length_permMatBits n (permOfEquiv P))]

private theorem listRow_zero_append {m : ℕ} {a b : List Bool} (ha : a.length = m) :
    listRow m 0 (a ++ b) = a := by
  refine List.ext_getElem (by rw [length_listRow, ha]) fun i hi₁ hi₂ => ?_
  have h : (listRow m 0 (a ++ b)).getD i false = a.getD i false := by
    rw [getD_listRow (width := m) (row := 0) (word := a ++ b) (by omega), zero_mul, zero_add]
    simp [List.getD, List.getElem?_append_left hi₂]
  dsimp only [List.getD] at h
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.getD_some, Option.getD_some] at h
  exact h

private theorem sliceBits_append_mid {m p : ℕ} {a b c : List Bool} (ha : a.length = m)
    (hb : b.length = p) :
    (List.range p).map (fun i => (a ++ b ++ c).getD (m + i) false) = b := by
  apply List.ext_getElem
  · simp [hb]
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem bitsToZMod_wordHash_perm {n : ℕ} {c : List Bool} (hc : c.length = n)
    (P : Equiv.Perm (Fin n)) :
    Cslib.BitString.bitsToZMod n (wordHash n (permMatBits n (permOfEquiv P)) c) =
      Cslib.BitString.bitsToZMod n c ∘ P := by
  rw [bitsToZMod_wordHash hc, matFromBits_permMatBits, Matrix.permMatrix_mulVec]

private theorem eval_sampleList_eq_uniform_zmodToBits (k : ℕ) :
    ProbComp.eval (Cslib.BitString.sampleList k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map Cslib.BitString.zmodToBits := by
  rw [Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList]
  let e : (Fin k → ZMod 2) ≃ Cslib.BitString k := Equiv.piCongrRight fun _ => bitEquiv
  have hunif : PMF.uniformOfFintype (Cslib.BitString k) =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).map e := by
    ext b
    rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (e.symm b)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    · intro x hx
      rw [ite_eq_right]
      intro h
      exact absurd (e.eq_symm_apply.mpr h.symm) hx
  rw [hunif, PMF.map_comp]
  rfl

private theorem eval_sampleList_bind {α : Type*} (k : ℕ) (f : List Bool → PMF α) :
    (ProbComp.eval (Cslib.BitString.sampleList k)).bind f =
      (PMF.uniformOfFintype (Fin k → ZMod 2)).bind (fun x => f (Cslib.BitString.zmodToBits x)) := by
  rw [eval_sampleList_eq_uniform_zmodToBits, PMF.bind_map]
  rfl

private theorem computableInPolyTime_bitsSlice {α : Type} {input : α ↪ List Bool}
    {off len : α → ℕ} {w : α → List Bool}
    (hoff : ComputableInPolyTime off input encUnary)
    (hlen : ComputableInPolyTime len input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime
      (fun a => (List.range (len a)).map fun i => (w a).getD (off a + i) false) input encBits := by
  realize_ppt

private theorem uniformOfFintype_vec_zero {k : ℕ} :
    (PMF.uniformOfFintype (Fin k → ZMod 2)).toOuterMeasure {0} = (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end Helpers

/-! ### 3. Word-level McEliece and Niederreiter PKEs -/

section WordSchemes

/-- Word-level McEliece key generation: draw a fresh secret code and decoding trapdoor
`(G, H, td)` from `params.codeGen κ`, mask `G` with fresh `S ← GL_k(𝔽₂)` (`4κ` trials) and
permutation `P ← Sₙ` (`κ` batches), outputting `some (pk, sk)` with masked public generator
`S * G * P_mat` and packed secret `(S⁻¹, P_mat, td)`, or `none` if either masking sampler
exhausts its retries (never falling back to unmasked `I_k` or `I_n`). -/
@[expose] noncomputable def mcElieceWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (Option (List Bool × List Bool)) := do
  let k := params.dim κ
  let n := params.blockLen κ
  let sample ← params.codeGen κ
  let Sopt ← sampleGLBits k (4 * κ)
  let Popt ← samplePermList n κ
  return if Sopt.isSome && Popt.isSome then
    let Sbits := Sopt.getD []
    let PmatBits := permMatBits n (Popt.getD [])
    let pk := Cslib.Matrix.mulBinary k k n 1 Sbits
      (Cslib.Matrix.mulBinary k n n 1 sample.genMat PmatBits)
    let sk := rightInverseBits k k Sbits ++ PmatBits ++ sample.trapdoor
    some (pk, sk)
  else
    none

/-- Word-level McEliece encryption: validate exact public-key length `k * n` and message length
`k`, sample fixed-weight error `e` of Hamming weight `t` via `sampleSubsetProgram n t (n + κ)`,
and return `some (m ᵥ* G' + e)`, failing closed to `none` on malformed key or message lengths. -/
@[expose] noncomputable def mcElieceWordEncrypt (params : WordCodeParams) (κ : ℕ)
    (pk m : List Bool) : ProbComp (Option (List Bool)) :=
  let k := params.dim κ
  let n := params.blockLen κ
  let t := params.weight κ
  if pk.length == k * n && m.length == k then do
    let e ← sampleSubsetProgram n t (n + κ)
    return some (vecXorBits (vecMatBits k n pk m) e)
  else
    pure none

/-- Word-level McEliece decryption: validate exact secret-key length `k * k + n * n + tdLen` and
ciphertext length `n`, unpack `(S⁻¹, P_mat, td)` from `sk`, unpermute `c ∘ P = P_mat *ᵥ c`,
decode with `params.decodeWord κ td`, normalize to length `k`, and multiply by `S⁻¹`, failing
closed to `none` on malformed key or ciphertext lengths. -/
@[expose] def mcElieceWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk c : List Bool) :
    Option (List Bool) :=
  let k := params.dim κ
  let n := params.blockLen κ
  let tdLen := params.trapdoorLen κ
  if sk.length == k * k + n * n + tdLen && c.length == n then
    let SinvBits := listRow (k * k) 0 sk
    let PmatBits := (List.range (n * n)).map fun i => sk.getD (k * k + i) false
    let td := (List.range tdLen).map fun i => sk.getD (k * k + n * n + i) false
    (params.decodeWord κ td (wordHash n PmatBits c)).map fun u =>
      vecMatBits k k SinvBits (listRow k 0 u)
  else
    none

/-- Word-level McEliece PKE scheme at security parameter `κ` with optional keys and ciphertexts
(`(none, none)` on key-generation retry exhaustion, `encrypt none _ = pure none`,
`decrypt none _ = none`, and `decrypt _ none = none`). -/
@[expose] noncomputable def mcElieceWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (Option (List Bool)) (Option (List Bool)) (List Bool) (Option (List Bool)) where
  keyGen := (·.elim (none, none) fun keys => (some keys.1, some keys.2)) <$>
    mcElieceWordKeyGen params κ
  encrypt pk? m := match pk? with
    | some pk => mcElieceWordEncrypt params κ pk m
    | none => pure none
  decrypt sk? c? := sk?.bind fun sk => c?.bind fun c => mcElieceWordDecrypt params κ sk c

/-- Word-level Niederreiter key generation: draw a fresh secret code and decoding trapdoor
`(G, H, td)` from `params.codeGen κ`, mask `H` with fresh `M ← GL_r(𝔽₂)` (`4κ` trials) and
permutation `P ← Sₙ` (`κ` batches), outputting `some (pk, sk)` with masked parity-check matrix
`M * H * P_mat` and packed secret `(M⁻¹, P_mat, td)`, or `none` if either masking sampler
exhausts its retries (never falling back to unmasked `I_r` or `I_n`). -/
@[expose] noncomputable def niederreiterWordKeyGen (params : WordCodeParams) (κ : ℕ) :
    ProbComp (Option (List Bool × List Bool)) := do
  let r := params.codim κ
  let n := params.blockLen κ
  let sample ← params.codeGen κ
  let Mopt ← sampleGLBits r (4 * κ)
  let Popt ← samplePermList n κ
  return if Mopt.isSome && Popt.isSome then
    let Mbits := Mopt.getD []
    let PmatBits := permMatBits n (Popt.getD [])
    let pk := Cslib.Matrix.mulBinary r r n 1 Mbits
      (Cslib.Matrix.mulBinary r n n 1 sample.parityMat PmatBits)
    let sk := rightInverseBits r r Mbits ++ PmatBits ++ sample.trapdoor
    some (pk, sk)
  else
    none

/-- Word-level Niederreiter encryption: validate exact public-key length `r * n`, error-word
length `n`, and exact Hamming weight `t = params.weight κ`, returning `some (H' *ᵥ e)` or
failing closed to `none` on malformed key, length, or weight. -/
@[expose] def niederreiterWordEncrypt (params : WordCodeParams) (κ : ℕ) (pk e : List Bool) :
    ProbComp (Option (List Bool)) :=
  let r := params.codim κ
  let n := params.blockLen κ
  let t := params.weight κ
  pure (if pk.length == r * n && e.length == n && e.count true == t then
    some (wordHash r pk e)
  else
    none)

/-- Word-level Niederreiter decryption: validate exact secret-key length `r * r + n * n + tdLen`
and syndrome length `r`, unpack `(M⁻¹, P_mat, td)` from `sk`, syndrome-decode `M⁻¹ *ᵥ s` using
`params.synDecodeWord κ td`, normalize to length `n`, unpermute via `e = u ᵥ* P_mat = u ∘ P.symm`,
and verify exact Hamming weight `t = params.weight κ`, failing closed to `none` on malformed key,
syndrome, or decoded weight. -/
@[expose] def niederreiterWordDecrypt (params : WordCodeParams) (κ : ℕ) (sk s : List Bool) :
    Option (List Bool) :=
  let r := params.codim κ
  let n := params.blockLen κ
  let t := params.weight κ
  let tdLen := params.trapdoorLen κ
  if sk.length == r * r + n * n + tdLen && s.length == r then
    let MinvBits := listRow (r * r) 0 sk
    let PmatBits := (List.range (n * n)).map fun i => sk.getD (r * r + i) false
    let td := (List.range tdLen).map fun i => sk.getD (r * r + n * n + i) false
    (params.synDecodeWord κ td (wordHash r MinvBits s)).bind fun u =>
      let e := vecMatBits n n PmatBits (listRow n 0 u)
      if e.count true == t then some e else none
  else
    none

/-- Word-level Niederreiter PKE scheme at security parameter `κ` with optional keys and
ciphertexts (`(none, none)` on key-generation retry exhaustion, `encrypt none _ = pure none`,
`decrypt none _ = none`, and `decrypt _ none = none`). -/
@[expose] noncomputable def niederreiterWordPKE (params : WordCodeParams) (κ : ℕ) :
    PKE (Option (List Bool)) (Option (List Bool)) (List Bool) (Option (List Bool)) where
  keyGen := (·.elim (none, none) fun keys => (some keys.1, some keys.2)) <$>
    niederreiterWordKeyGen params κ
  encrypt pk? e := match pk? with
    | some pk => niederreiterWordEncrypt params κ pk e
    | none => pure none
  decrypt sk? s? := sk?.bind fun sk => s?.bind fun s => niederreiterWordDecrypt params κ sk s

/-- At `κ = 0`, `mcElieceWordKeyGen params 0` deterministically returns `none` rather than emitting
an unmasked key pair. -/
@[simp] theorem mcElieceWordKeyGen_zero (params : WordCodeParams) :
    ProbComp.eval (mcElieceWordKeyGen params 0) = PMF.pure none := by
  simp only [mcElieceWordKeyGen, Nat.mul_zero, ProbComp.eval_bind, sampleGLBits_zero,
    PMF.pure_bind, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_pure, PMF.bind_const]

/-- At `κ = 0`, `niederreiterWordKeyGen params 0` deterministically returns `none` rather than
emitting an unmasked key pair. -/
@[simp] theorem niederreiterWordKeyGen_zero (params : WordCodeParams) :
    ProbComp.eval (niederreiterWordKeyGen params 0) = PMF.pure none := by
  simp only [niederreiterWordKeyGen, Nat.mul_zero, ProbComp.eval_bind, sampleGLBits_zero,
    PMF.pure_bind, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_pure, PMF.bind_const]

private noncomputable abbrev maskedWordKeyGen (d n κ : ℕ) (matWord td : List Bool) :
    ProbComp (Option (List Bool × List Bool)) := do
  let Sopt ← sampleGLBits d (4 * κ)
  let Popt ← samplePermList n κ
  return if Sopt.isSome && Popt.isSome then
    let Sbits := Sopt.getD []
    let PmatBits := permMatBits n (Popt.getD [])
    let pk := Cslib.Matrix.mulBinary d d n 1 Sbits
      (Cslib.Matrix.mulBinary d n n 1 matWord PmatBits)
    let sk := rightInverseBits d d Sbits ++ PmatBits ++ td
    some (pk, sk)
  else
    none

private theorem eval_sampledWordKeyGen_none_le (d n κ : ℕ)
    (codeGen : ProbComp WordCodeSample) (proj : WordCodeSample → List Bool) :
    (ProbComp.eval (codeGen >>= fun sample =>
        maskedWordKeyGen d n κ (proj sample) sample.trapdoor) none).toNNReal ≤
      (3 / 4 : ℝ≥0) ^ (4 * κ) + (2⁻¹ : ℝ≥0) ^ κ := by
  have hle_inner : ∀ sample : WordCodeSample,
      ProbComp.eval (maskedWordKeyGen d n κ (proj sample) sample.trapdoor) none ≤
        ProbComp.eval (sampleGLBits d (4 * κ)) none +
          ProbComp.eval (samplePermList n κ) none := fun sample => by
    simp only [maskedWordKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      ← PMF.toOuterMeasure_apply_singleton]
    refine Probability.PMF.toOuterMeasure_bind_le_add _ _ {none} {none} _ fun Sopt _ hS => ?_
    cases Sopt with
    | none => exact absurd rfl hS
    | some Sbits =>
      simpa only [add_zero] using Probability.PMF.toOuterMeasure_bind_le_add _ _ {none} {none} 0
        fun Popt _ hP => by cases Popt <;> simp_all
  have hle : ProbComp.eval (codeGen >>= fun sample =>
        maskedWordKeyGen d n κ (proj sample) sample.trapdoor) none ≤
      ProbComp.eval (sampleGLBits d (4 * κ)) none +
        ProbComp.eval (samplePermList n κ) none := by
    rw [ProbComp.eval_bind, PMF.bind_apply]
    calc ∑' sample, ProbComp.eval codeGen sample *
            ProbComp.eval (maskedWordKeyGen d n κ (proj sample) sample.trapdoor) none
        ≤ ∑' sample, ProbComp.eval codeGen sample *
            (ProbComp.eval (sampleGLBits d (4 * κ)) none +
              ProbComp.eval (samplePermList n κ) none) :=
          tsum_le_tsum fun sample => mul_le_mul_of_nonneg_left (hle_inner sample) zero_le
      _ = ProbComp.eval (sampleGLBits d (4 * κ)) none +
            ProbComp.eval (samplePermList n κ) none := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle).trans ?_
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact add_le_add (eval_sampleGLBits_none_le d (4 * κ)) (eval_samplePermList_none_le n κ)

/-- Failure probability bound for `mcElieceWordKeyGen`: returns `none` with probability at most
`(3 / 4) ^ (4 * κ) + (2⁻¹) ^ κ ≤ 2 * (2⁻¹) ^ κ`. -/
theorem eval_mcElieceWordKeyGen_none_le (params : WordCodeParams) (κ : ℕ) :
    (ProbComp.eval (mcElieceWordKeyGen params κ) none).toNNReal ≤
      (3 / 4 : ℝ≥0) ^ (4 * κ) + (2⁻¹ : ℝ≥0) ^ κ :=
  eval_sampledWordKeyGen_none_le (params.dim κ) (params.blockLen κ) κ (params.codeGen κ)
    WordCodeSample.genMat

/-- Failure probability bound for `niederreiterWordKeyGen`: returns `none` with probability at most
`(3 / 4) ^ (4 * κ) + (2⁻¹) ^ κ ≤ 2 * (2⁻¹) ^ κ`. -/
theorem eval_niederreiterWordKeyGen_none_le (params : WordCodeParams) (κ : ℕ) :
    (ProbComp.eval (niederreiterWordKeyGen params κ) none).toNNReal ≤
      (3 / 4 : ℝ≥0) ^ (4 * κ) + (2⁻¹ : ℝ≥0) ^ κ :=
  eval_sampledWordKeyGen_none_le (params.codim κ) (params.blockLen κ) κ (params.codeGen κ)
    WordCodeSample.parityMat

private theorem eq_matToBits_one_of_rightInverse_eq_id {d : ℕ} {Sbits : List Bool}
    (hSlen : Sbits.length = d * d) (hunit : IsUnit (matFromBits d d Sbits).det)
    (hinv : rightInverseBits d d Sbits = permMatBits d (List.range d)) :
    Sbits = matToBits (1 : GL (Fin d) (ZMod 2)).val := by
  have hmat := congrArg (matFromBits d d) hinv
  rw [matFromBits_rightInverseBits_eq_inv hunit, ← permOfEquiv_one d,
    matFromBits_permMatBits, Matrix.permMatrix_one] at hmat
  have hS1 : matFromBits d d Sbits = 1 := by
    calc matFromBits d d Sbits
        = matFromBits d d Sbits * 1 := (Matrix.mul_one _).symm
      _ = matFromBits d d Sbits * (matFromBits d d Sbits)⁻¹ := by rw [hmat]
      _ = 1 := Matrix.mul_nonsing_inv _ hunit
  rw [← matToBits_matFromBits hSlen, hS1]
  rfl

private theorem toOuterMeasure_sampledWordKeyGen_unmasked_scrambler_le (d n κ : ℕ)
    (codeGen : ProbComp WordCodeSample) (proj : WordCodeSample → List Bool) :
    ((ProbComp.eval (codeGen >>= fun sample =>
        maskedWordKeyGen d n κ (proj sample) sample.trapdoor)).toOuterMeasure
        {o | ∃ pk sk, o = some (pk, sk) ∧
          listRow (d * d) 0 sk = permMatBits d (List.range d)}).toNNReal ≤
      (Fintype.card (GL (Fin d) (ZMod 2)) : ℝ≥0)⁻¹ := by
  let E : Set (Option (List Bool × List Bool)) :=
    {o | ∃ pk sk, o = some (pk, sk) ∧ listRow (d * d) 0 sk = permMatBits d (List.range d)}
  let idBits := matToBits (1 : GL (Fin d) (ZMod 2)).val
  have hle_inner : ∀ sample : WordCodeSample,
      (ProbComp.eval (maskedWordKeyGen d n κ (proj sample) sample.trapdoor)).toOuterMeasure E ≤
        ProbComp.eval (sampleGLBits d (4 * κ)) (some idBits) := fun sample => by
    simp only [maskedWordKeyGen, ProbComp.eval_bind, ProbComp.eval_pure]
    simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using
      Probability.PMF.toOuterMeasure_bind_le_add _ _ {some idBits} E 0 fun Sopt hsupp hne => by
        cases Sopt with
        | none => simp [E]
        | some Sbits =>
          obtain ⟨hSlen, _, hunit⟩ := mem_support_sampleGLBits hsupp
          have hnot : rightInverseBits d d Sbits ≠ permMatBits d (List.range d) := fun hinv =>
            hne (congrArg some (eq_matToBits_one_of_rightInverse_eq_id hSlen hunit hinv))
          refine (Probability.PMF.toOuterMeasure_bind_le_add (ProbComp.eval (samplePermList n κ)) _
            ∅ E 0 fun Popt _ _ => ?_).trans_eq (by simp)
          cases Popt with
          | none => simp [E]
          | some Plist =>
            simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some,
              PMF.toOuterMeasure_pure_apply, nonpos_iff_eq_zero, ite_eq_right_iff, one_ne_zero,
              imp_false]
            rintro ⟨_, _, hEq, hrow⟩
            rcases Prod.mk.inj (Option.some.inj hEq) with ⟨_, rfl⟩
            rw [List.append_assoc, listRow_zero_append (length_rightInverseBits d d Sbits)] at hrow
            exact hnot hrow
  have hle : (ProbComp.eval (codeGen >>= fun sample =>
        maskedWordKeyGen d n κ (proj sample) sample.trapdoor)).toOuterMeasure E ≤
      ProbComp.eval (sampleGLBits d (4 * κ)) (some idBits) := by
    rw [ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
    calc ∑' sample, ProbComp.eval codeGen sample *
            (ProbComp.eval (maskedWordKeyGen d n κ (proj sample) sample.trapdoor)).toOuterMeasure E
        ≤ ∑' sample, ProbComp.eval codeGen sample *
            ProbComp.eval (sampleGLBits d (4 * κ)) (some idBits) :=
          tsum_le_tsum fun sample => mul_le_mul_of_nonneg_left (hle_inner sample) zero_le
      _ = ProbComp.eval (sampleGLBits d (4 * κ)) (some idBits) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle).trans ?_
  rw [eval_sampleGLBits_some_eq d (4 * κ) 1]
  exact mul_le_of_le_one_left zero_le tsub_le_self

/-- **Uniform cap on unmasked McEliece scrambler keys:** for every `params` and `κ`,
`mcElieceWordKeyGen params κ` outputs a key pair with unmasked scrambler `S⁻¹ = I_k` with
probability at most `|GL_k(𝔽₂)|⁻¹` (zero retry-exhaustion bias). -/
theorem toOuterMeasure_mcElieceWordKeyGen_unmasked_scrambler_le (params : WordCodeParams)
    (κ : ℕ) :
    ((ProbComp.eval (mcElieceWordKeyGen params κ)).toOuterMeasure
        {o | ∃ pk sk, o = some (pk, sk) ∧
          listRow (params.dim κ * params.dim κ) 0 sk =
            permMatBits (params.dim κ) (List.range (params.dim κ))}).toNNReal ≤
      (Fintype.card (GL (Fin (params.dim κ)) (ZMod 2)) : ℝ≥0)⁻¹ :=
  toOuterMeasure_sampledWordKeyGen_unmasked_scrambler_le (params.dim κ) (params.blockLen κ) κ
    (params.codeGen κ) WordCodeSample.genMat

/-- **Uniform cap on unmasked Niederreiter scrambler keys:** for every `params` and `κ`,
`niederreiterWordKeyGen params κ` outputs a key pair with unmasked scrambler `M⁻¹ = I_r` with
probability at most `|GL_r(𝔽₂)|⁻¹` (zero retry-exhaustion bias). -/
theorem toOuterMeasure_niederreiterWordKeyGen_unmasked_scrambler_le (params : WordCodeParams)
    (κ : ℕ) :
    ((ProbComp.eval (niederreiterWordKeyGen params κ)).toOuterMeasure
        {o | ∃ pk sk, o = some (pk, sk) ∧
          listRow (params.codim κ * params.codim κ) 0 sk =
            permMatBits (params.codim κ) (List.range (params.codim κ))}).toNNReal ≤
      (Fintype.card (GL (Fin (params.codim κ)) (ZMod 2)) : ℝ≥0)⁻¹ :=
  toOuterMeasure_sampledWordKeyGen_unmasked_scrambler_le (params.codim κ) (params.blockLen κ) κ
    (params.codeGen κ) WordCodeSample.parityMat

private theorem mem_support_wordKeyGen {d n : ℕ} (κ : ℕ)
    (mat : Matrix (Fin d) (Fin n) (ZMod 2)) (matWord td : List Bool)
    (hmat : matWord = matToBits mat) {pk sk : List Bool}
    (hkey : some (pk, sk) ∈ (ProbComp.eval (maskedWordKeyGen d n κ matWord td)).support) :
    ∃ (A : GL (Fin d) (ZMod 2)) (P : Equiv.Perm (Fin n)),
      pk = matToBits (A.val * mat * P.permMatrix (ZMod 2)) ∧
      sk = rightInverseBits d d (matToBits A.val) ++ permMatBits n (permOfEquiv P) ++ td := by
  supp_cases hkey with ⟨Sopt, hS, Popt, hP, hkey⟩
  cases Sopt with
  | none => simp at hkey
  | some Sbits =>
    cases Popt with
    | none => simp at hkey
    | some Plist =>
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some,
        Option.some.injEq, Prod.mk.injEq] at hkey
      rcases mem_support_sampleGLBits hS with ⟨hSlen, _, hunit⟩
      rcases mem_support_samplePermList hP with ⟨P, rfl⟩
      have hS_unit : IsUnit (matFromBits d d Sbits) := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
      let S : GL (Fin d) (ZMod 2) := hS_unit.unit
      have hS_eq : Sbits = matToBits S.val := (matToBits_matFromBits hSlen).symm
      refine ⟨S, P, ?_, ?_⟩
      · rw [hkey.1, hS_eq, hmat, permMatBits_permOfEquiv,
          ← matToBits_matFromBits (length_mulBinary_one ..)]
        simp only [matFromBits_mulBinary, matFromBits_matToBits, Matrix.mul_assoc]
      · rw [hkey.2, hS_eq]

private theorem mem_support_mcElieceWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {pk sk : List Bool}
    (hkey : some (pk, sk) ∈ (ProbComp.eval (mcElieceWordKeyGen params κ)).support) :
    ∃ (code : FiniteCode (params.dim κ) (params.codim κ) (params.blockLen κ))
      (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
      (td : List Bool),
      td.length = params.trapdoorLen κ ∧
      params.weight κ ≤ code.t ∧
      (∀ y : Fin (params.blockLen κ) → ZMod 2,
        (params.decodeWord κ td (Cslib.BitString.zmodToBits y)).map
            (Cslib.BitString.bitsToZMod (params.dim κ)) = code.decode y) ∧
      pk = matToBits (mcEliecePubKey S.val code.G P) ∧
      sk = rightInverseBits (params.dim κ) (params.dim κ) (matToBits S.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) ++ td := by
  change some (pk, sk) ∈ (ProbComp.eval ((params.codeGen κ) >>= fun sample =>
    maskedWordKeyGen (params.dim κ) (params.blockLen κ) κ sample.genMat sample.trapdoor)).support
    at hkey
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkey
  obtain ⟨sample, hsample, hinner⟩ := hkey
  obtain ⟨htd, code, hwt, hG, _, hdec, _⟩ := params.codeGen_valid κ sample hsample
  obtain ⟨S, P, hpk, hsk⟩ := mem_support_wordKeyGen κ code.G sample.genMat sample.trapdoor hG hinner
  exact ⟨code, S, P, sample.trapdoor, htd, hwt, hdec, by simpa only [mcEliecePubKey] using hpk, hsk⟩

private theorem mem_support_niederreiterWordKeyGen {params : WordCodeParams} {κ : ℕ}
    {pk sk : List Bool}
    (hkey : some (pk, sk) ∈ (ProbComp.eval (niederreiterWordKeyGen params κ)).support) :
    ∃ (code : FiniteCode (params.dim κ) (params.codim κ) (params.blockLen κ))
      (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
      (td : List Bool),
      td.length = params.trapdoorLen κ ∧
      params.weight κ ≤ code.t ∧
      (∀ s : Fin (params.codim κ) → ZMod 2,
        (params.synDecodeWord κ td (Cslib.BitString.zmodToBits s)).map
            (Cslib.BitString.bitsToZMod (params.blockLen κ)) = code.synDecode s) ∧
      pk = matToBits (niederreiterPubKey M.val code.H P) ∧
      sk = rightInverseBits (params.codim κ) (params.codim κ) (matToBits M.val) ++
        permMatBits (params.blockLen κ) (permOfEquiv P) ++ td := by
  change some (pk, sk) ∈ (ProbComp.eval ((params.codeGen κ) >>= fun sample =>
    maskedWordKeyGen (params.codim κ) (params.blockLen κ) κ sample.parityMat
      sample.trapdoor)).support at hkey
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkey
  obtain ⟨sample, hsample, hinner⟩ := hkey
  obtain ⟨htd, code, hwt, _, hH, _, hsyn⟩ := params.codeGen_valid κ sample hsample
  obtain ⟨M, P, hpk, hsk⟩ := mem_support_wordKeyGen κ code.H sample.parityMat sample.trapdoor hH
    hinner
  exact ⟨code, M, P, sample.trapdoor, htd, hwt, hsyn,
    by simpa only [niederreiterPubKey] using hpk, hsk⟩

private theorem mem_support_optKeyGen_of_pke {μ : PMF (Option (List Bool × List Bool))}
    {pk sk : List Bool}
    (h : (some pk, some sk) ∈
      (μ.map (·.elim (none, none) fun keys => (some keys.1, some keys.2))).support) :
    some (pk, sk) ∈ μ.support := by
  obtain ⟨o, ho, heq⟩ := (PMF.mem_support_map_iff ..).mp h
  cases o with
  | none => simp at heq
  | some keys =>
    simp only [Option.elim_some, Prod.mk.injEq, Option.some.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ho

private theorem unpack_sk_slices {d n tdLen : ℕ} {A : GL (Fin d) (ZMod 2)}
    {P : Equiv.Perm (Fin n)} {td sk : List Bool} (htd : td.length = tdLen)
    (hsk : sk = rightInverseBits d d (matToBits A.val) ++ permMatBits n (permOfEquiv P) ++ td) :
    sk.length = d * d + n * n + tdLen ∧
      matFromBits d d (listRow (d * d) 0 sk) = A.val⁻¹ ∧
      (List.range (n * n)).map (fun i => sk.getD (d * d + i) false) =
        permMatBits n (permOfEquiv P) ∧
      (List.range tdLen).map (fun i => sk.getD (d * d + n * n + i) false) = td := by
  have hAdet : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit
  have hlen : sk.length = d * d + n * n + tdLen := by
    rw [hsk, List.length_append, List.length_append, length_rightInverseBits, length_permMatBits,
      htd]
  have hAinv : matFromBits d d (listRow (d * d) 0 sk) = A.val⁻¹ := by
    rw [hsk, List.append_assoc, listRow_zero_append (length_rightInverseBits d d (matToBits A.val))]
    simpa [matFromBits_matToBits] using matFromBits_rightInverseBits_eq_inv
      (m := d) (Mbits := matToBits A.val) (by simpa [matFromBits_matToBits] using hAdet)
  have hPmat : (List.range (n * n)).map (fun i => sk.getD (d * d + i) false) =
      permMatBits n (permOfEquiv P) := by
    rw [hsk]
    exact sliceBits_append_mid (length_rightInverseBits _ _ _) (length_permMatBits _ _)
  have htdSlice : (List.range tdLen).map (fun i => sk.getD (d * d + n * n + i) false) = td := by
    rw [hsk]
    simpa only [List.append_nil] using sliceBits_append_mid (c := [])
      (by rw [List.length_append, length_rightInverseBits, length_permMatBits]) htd
  exact ⟨hlen, hAinv, hPmat, htdSlice⟩

/-- Word-level McEliece decryption correctness for every emitted key pair and message bitstring
of length `dim κ`. -/
theorem mcElieceWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {pk sk : List Bool}
    (hkey : (some pk, some sk) ∈ (ProbComp.eval (mcElieceWordPKE params κ).keyGen).support)
    {m : List Bool} {c : Option (List Bool)} (hm : m.length = params.dim κ)
    (hc : c ∈ (ProbComp.eval ((mcElieceWordPKE params κ).encrypt (some pk) m)).support) :
    (mcElieceWordPKE params κ).decrypt (some sk) c = some m := by
  have hkey' : some (pk, sk) ∈ (ProbComp.eval (mcElieceWordKeyGen params κ)).support :=
    mem_support_optKeyGen_of_pke (by simpa only [mcElieceWordPKE, ProbComp.eval_map] using hkey)
  rcases mem_support_mcElieceWordKeyGen hkey' with ⟨code, S, P, td, htd_len, hwt, hdec_eq, hpk, hsk⟩
  obtain ⟨hsk_len, hSinv, hPmat, htd⟩ := unpack_sk_slices htd_len hsk
  simp only [mcElieceWordPKE, mcElieceWordEncrypt, hpk ▸ length_matToBits _, hm, beq_self_eq_true,
    Bool.and_self, ↓reduceIte] at hc
  supp_cases hc with ⟨ebits, he, rfl⟩
  obtain ⟨hen, _, hew⟩ := mem_support_sampleSubsetProgram_bits (params.weight_le_blockLen κ) he
  let mv := Cslib.BitString.bitsToZMod (params.dim κ) m
  let ev := Cslib.BitString.bitsToZMod (params.blockLen κ) ebits
  have hSdet : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  have hc_len :
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) pk m) ebits).length =
        params.blockLen κ := by
    simp only [length_vecXorBits, length_vecMatBits, hen, min_self]
  have hc_perm : Cslib.BitString.bitsToZMod (params.blockLen κ) (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) pk m) ebits)) =
      Matrix.vecMul (Matrix.vecMul mv S.val) code.G + (ev ∘ P) := by
    rw [bitsToZMod_wordHash_perm hc_len P, hpk,
      bitsToZMod_vecXorBits (length_vecMatBits _ _ _ m) hen, bitsToZMod_vecMatBits hm,
      matFromBits_matToBits]
    ext i
    simp [mcEliecePubKey, ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix, mv, ev]
  have hdec_map : (params.decodeWord κ td (wordHash (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P))
      (vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) pk m) ebits))).map
      (Cslib.BitString.bitsToZMod (params.dim κ)) = some (Matrix.vecMul mv S.val) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := params.blockLen κ) (length_wordHash _ _ _),
      hc_perm, hdec_eq]
    exact code.hdec (Matrix.vecMul mv S.val) (ev ∘ P)
      ((hammingNorm_comp_perm ev P).trans hew ▸ hwt)
  rcases Option.map_eq_some_iff.mp hdec_map with ⟨u, hu, hu_vec⟩
  simp only [mcElieceWordPKE, Option.bind_some, mcElieceWordDecrypt, hsk_len, hc_len,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, hPmat, htd, hu, Option.map_some]
  congr 1
  apply bitsToZMod_injective (n := params.dim κ) (length_vecMatBits _ _ _ _) hm
  rw [bitsToZMod_vecMatBits (length_listRow (params.dim κ) 0 u), hSinv,
    ← Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow, Cslib.BitString.bitsToZMod_zmodToBits,
    hu_vec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv S.val hSdet, Matrix.vecMul_one]

/-- Word-level Niederreiter decryption correctness for every emitted key pair and exact
weight-`weight κ` error bitstring of length `blockLen κ`. -/
theorem niederreiterWordPKE_correct (params : WordCodeParams) (κ : ℕ)
    {pk sk : List Bool}
    (hkey : (some pk, some sk) ∈ (ProbComp.eval (niederreiterWordPKE params κ).keyGen).support)
    {ebits : List Bool} {s : Option (List Bool)}
    (helen : ebits.length = params.blockLen κ)
    (hewt : ebits.count true = params.weight κ)
    (hs : s ∈ (ProbComp.eval ((niederreiterWordPKE params κ).encrypt (some pk) ebits)).support) :
    (niederreiterWordPKE params κ).decrypt (some sk) s = some ebits := by
  have hkey' : some (pk, sk) ∈ (ProbComp.eval (niederreiterWordKeyGen params κ)).support :=
    mem_support_optKeyGen_of_pke (by simpa only [niederreiterWordPKE, ProbComp.eval_map] using hkey)
  rcases mem_support_niederreiterWordKeyGen hkey' with
    ⟨code, M, P, td, htd_len, hwt, hsyn_eq, hpk, hsk⟩
  obtain ⟨hsk_len, hMinv, hPmat, htd⟩ := unpack_sk_slices htd_len hsk
  simp only [niederreiterWordPKE, niederreiterWordEncrypt, hpk ▸ length_matToBits _, helen, hewt,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hs
  subst hs
  let ev := Cslib.BitString.bitsToZMod (params.blockLen κ) ebits
  have hMdet : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit
  have hsyn_vec : Cslib.BitString.bitsToZMod (params.codim κ) (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 sk)
      (wordHash (params.codim κ) pk ebits)) =
      Cslib.Code.syndrome code.H (ev ∘ P) := by
    rw [bitsToZMod_wordHash (length_wordHash _ _ _), hMinv, hpk,
      bitsToZMod_wordHash helen, matFromBits_matToBits, niederreiterPubKey,
      Matrix.mulVec_mulVec, Matrix.mul_assoc M.val _ _, ← Matrix.mul_assoc M.val⁻¹ M.val _,
      Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.permMatrix_mulVec, ← Cslib.Code.syndrome_eq]
  have hdec : (params.synDecodeWord κ td (wordHash (params.codim κ)
      (listRow (params.codim κ * params.codim κ) 0 sk)
      (wordHash (params.codim κ) pk ebits))).map
      (Cslib.BitString.bitsToZMod (params.blockLen κ)) = some (ev ∘ P) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := params.codim κ) (length_wordHash _ _ _),
      hsyn_vec, hsyn_eq]
    exact code.hsyn (ev ∘ P)
      (((hammingNorm_comp_perm ev P).trans (hammingNorm_bitsToZMod_eq_count helen)).trans hewt ▸
        hwt)
  rcases Option.map_eq_some_iff.mp hdec with ⟨u, hu, hu_vec⟩
  have hrec : vecMatBits (params.blockLen κ) (params.blockLen κ)
      (permMatBits (params.blockLen κ) (permOfEquiv P)) (listRow (params.blockLen κ) 0 u) =
      ebits := by
    apply bitsToZMod_injective (n := params.blockLen κ) (length_vecMatBits _ _ _ _) helen
    rw [bitsToZMod_vecMatBits (length_listRow (params.blockLen κ) 0 u), matFromBits_permMatBits,
      ← Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow, Cslib.BitString.bitsToZMod_zmodToBits,
      hu_vec, Matrix.vecMul_permMatrix]
    ext i
    simp [ev]
  simp only [niederreiterWordPKE, Option.bind_some, niederreiterWordDecrypt, hsk_len,
    length_wordHash, beq_self_eq_true, Bool.and_self, ↓reduceIte, hPmat, htd, hu, hrec, hewt]

/-! #### Strict-PPT and polytime certificates for word schemes -/

@[fun_prop]
theorem isPPTOn_mcElieceWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encSilentOption (encProd encBits encBits)) (mcElieceWordKeyGen params) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  unfold mcElieceWordKeyGen
  realize_ppt

@[fun_prop]
theorem isPPTOn_mcElieceWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) (encSilentOption encBits)
      (fun ⟨κ, pk, m⟩ => mcElieceWordEncrypt params κ pk m) := by
  unfold mcElieceWordEncrypt
  have hs := isPPTOn_sampleSubsetProgram
    (m := fun p : ℕ × List Bool × List Bool => params.blockLen p.1)
    (n := fun p : ℕ × List Bool × List Bool => params.weight p.1)
    (width := fun p : ℕ × List Bool × List Bool => params.blockLen p.1 + p.1)
    (input := encKeyedInput encBits) (by fun_prop) (by fun_prop) (by fun_prop)
  have hvalid : IsPPTOn (encKeyedInput encBits) (encSilentOption encBits)
      (fun p : ℕ × List Bool × List Bool => do
        let e ← sampleSubsetProgram (params.blockLen p.1) (params.weight p.1)
          (params.blockLen p.1 + p.1)
        return some
          (vecXorBits (vecMatBits (params.dim p.1) (params.blockLen p.1) p.2.1 p.2.2) e)) :=
    (hs.map_with (f := fun p e =>
      some (vecXorBits (vecMatBits (params.dim p.1) (params.blockLen p.1) p.2.1 p.2.2) e))
      (by realize_ppt)).congr fun ⟨_, _, _⟩ => by simp only [bind_pure_comp]
  exact IsPPTOn.cond (by realize_ppt) hvalid (by realize_ppt)

private theorem computableInPolyTime_skInv {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => listRow (d p.1 * d p.1) 0 p.2.1)
      (encKeyedInput encBits) encBits :=
  ComputableInPolyTime.bitsRowWithInput (by fun_prop) (ComputableInPolyTime.const 0) (by fun_prop)

private theorem computableInPolyTime_skPerm {d b : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (List.range (b p.1 * b p.1)).map fun i => p.2.1.getD (d p.1 * d p.1 + i) false)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_bitsSlice (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_skTrapdoor {d b t : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (List.range (t p.1)).map fun i => p.2.1.getD (d p.1 * d p.1 + b p.1 * b p.1 + i) false)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_bitsSlice (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_mcElieceWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun ⟨κ, sk, c⟩ => mcElieceWordDecrypt params κ sk c)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have hP := computableInPolyTime_skPerm params.dim_poly params.blockLen_poly
  have hS := computableInPolyTime_skInv params.dim_poly
  have hTd := computableInPolyTime_skTrapdoor params.dim_poly params.blockLen_poly
    params.trapdoorLen_poly
  unfold mcElieceWordDecrypt
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (by realize_ppt)
  realize_ppt

@[fun_prop]
theorem isPPTOn_niederreiterWordKeyGen (params : WordCodeParams) :
    IsPPTOn encUnary (encSilentOption (encProd encBits encBits))
      (niederreiterWordKeyGen params) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  unfold niederreiterWordKeyGen
  realize_ppt

@[fun_prop]
theorem isPPTOn_niederreiterWordEncrypt (params : WordCodeParams) :
    IsPPTOn (encKeyedInput encBits) (encSilentOption encBits)
      (fun ⟨κ, pk, e⟩ => niederreiterWordEncrypt params κ pk e) := by
  unfold niederreiterWordEncrypt
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_niederreiterWordDecrypt (params : WordCodeParams) :
    ComputableInPolyTime (fun ⟨κ, sk, s⟩ => niederreiterWordDecrypt params κ sk s)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have hM := computableInPolyTime_skInv params.codim_poly
  have hP := computableInPolyTime_skPerm params.codim_poly params.blockLen_poly
  have hTd := computableInPolyTime_skTrapdoor params.codim_poly params.blockLen_poly
    params.trapdoorLen_poly
  unfold niederreiterWordDecrypt
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (by realize_ppt)
  refine ComputableInPolyTime.optionBindWithInput (by realize_ppt) ?_
  have hP' := hP.comp (ComputableInPolyTime.fst (encKeyedInput encBits) encBits)
  realize_ppt

end WordSchemes

/-! ### 4. Word-level OW-CPA games and certified PPT reductions -/

section WordReductions

/-- Word-level McEliece OW-CPA experiment at security parameter `κ`: runs `PKE.owExperiment` on
`mcElieceWordPKE params κ`, returning an out-of-length rejection word on key-generation exhaustion
or encryption rejection (`none`) so failed key generation never invokes `A` or produces a win. -/
@[expose] noncomputable def mcElieceWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ))
    (fun pk? ct? => match pk?, ct? with
      | some pk, some ct => A κ pk ct
      | _, _ => pure (List.replicate (params.dim κ + 1) false))

/-- Word-level McEliece OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def mcElieceWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (mcElieceWordPKE params κ) (Cslib.BitString.sampleList (params.dim κ))
    (fun pk? ct? => match pk?, ct? with
      | some pk, some ct => A κ pk ct
      | _, _ => pure (List.replicate (params.dim κ + 1) false))

/-- Word-level McEliece OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability against `mcElieceWordPKE params` (which samples a fresh secret code and decoding
trapdoor `(G, H, td) ← params.codeGen κ` per key alongside random `(S, P)`). Formal-setting
boundaries relative to textbook presentations: (1) adversaries are uniform **strict** PPT
(`IsPPTOn`), rather than efficient algorithms whose runtime bound may fail with negligible
probability; (2) `sampleGLBits` and `samplePermList` are within `2^(-κ)` total variation distance
of `some`-embedded exact uniform with fail-closed `none` exhaustion (aborting the experiment to
`false` without calling `A`), and `sampleSubsetProgram` is within `2^(-κ)` total variation distance
of exact uniform; and (3) `params.codeGen κ` is a total strict-PPT sampler emitting secret
trapdoors of fixed bit-length `params.trapdoorLen κ`. -/
@[expose] def WordMcElieceOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => mcElieceWordOWAdvantage params κ A)

/-- Word-level Niederreiter OW-CPA experiment at security parameter `κ`: runs `PKE.owExperiment` on
`niederreiterWordPKE params κ`, returning an out-of-length rejection word on key-generation
exhaustion or encryption rejection (`none`). -/
@[expose] noncomputable def niederreiterWordOWExperiment (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ProbComp Bool :=
  PKE.owExperiment (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ))
    (fun pk? ct? => match pk?, ct? with
      | some pk, some ct => A κ pk ct
      | _, _ => pure (List.replicate (params.blockLen κ + 1) false))

/-- Word-level Niederreiter OW-CPA advantage at security parameter `κ`. -/
@[expose] noncomputable def niederreiterWordOWAdvantage (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : ℝ≥0 :=
  PKE.owAdvantage (niederreiterWordPKE params κ)
    (sampleSubsetProgram (params.blockLen κ) (params.weight κ) (params.blockLen κ + κ))
    (fun pk? ct? => match pk?, ct? with
      | some pk, some ct => A κ pk ct
      | _, _ => pure (List.replicate (params.blockLen κ + 1) false))

/-- Word-level Niederreiter OW-CPA security ([BonehShoup2023] Section 12.6, Attack Game 12.6 and
Definition 12.5, p. 495): every uniform strict-PPT adversary succeeds with negligible
probability against `niederreiterWordPKE params` (which samples a fresh secret code and decoding
trapdoor `(G, H, td) ← params.codeGen κ` per key alongside random `(M, P)`). Shares the same
formal-setting boundaries as `WordMcElieceOWCPA`: (1) uniform **strict** PPT adversaries
(`IsPPTOn`); (2) `2^(-κ)`-close-to-uniform samplers with fail-closed `none` exhaustion aborting to
`false` without calling `A`; and (3) total strict-PPT `params.codeGen` with fixed trapdoor length
`params.trapdoorLen κ`. -/
@[expose] def WordNiederreiterOWCPA (params : WordCodeParams) : Prop :=
  ∀ A : ℕ → List Bool → List Bool → ProbComp (List Bool),
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A κ pk ct) →
    Negligible (fun κ => niederreiterWordOWAdvantage params κ A)

/-- Certified word-level McEliece-to-Niederreiter OW-CPA reduction (returns an out-of-length
rejection word `List.replicate (k + 1) false` on sampler exhaustion, malformed input lengths, or
invalid adversary output). -/
@[expose] noncomputable def mcElieceToNiederreiterWord (params : WordCodeParams)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ G'bits ybits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let M'opt ← sampleGLBits r (4 * κ)
    if M'opt.isSome && G'bits.length == k * n && ybits.length == n then
      let M'bits := M'opt.getD []
      let H₀bits := dualMatrixBits k n G'bits
      let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 M'bits H₀bits
      let sbits := wordHash r H''bits ybits
      let e'bits ← A_N κ H''bits sbits
      let R₀bits := rightInverseBits k n G'bits
      return if e'bits.length == n then
        let s'bits := wordHash r H''bits e'bits
        if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
        else List.replicate (k + 1) false
      else List.replicate (k + 1) false
    else
      return List.replicate (k + 1) false

/-- Uniform strict-PPT certificate for `mcElieceToNiederreiterWord params A_N`. -/
@[fun_prop]
theorem isPPTOn_mcElieceToNiederreiterWord (params : WordCodeParams)
    {A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_N κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => mcElieceToNiederreiterWord params A_N κ pk ct) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  unfold mcElieceToNiederreiterWord
  realize_ppt

/-- Certified word-level Niederreiter-to-McEliece OW-CPA reduction (returns an out-of-length
rejection word `List.replicate (n + 1) false` on sampler exhaustion, malformed input lengths, or
wrong-length adversary output). -/
@[expose] noncomputable def niederreiterToMcElieceWord (params : WordCodeParams)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun κ H'bits sbits => do
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let S'opt ← sampleGLBits k (4 * κ)
    if S'opt.isSome && H'bits.length == r * n && sbits.length == r then
      let S'bits := S'opt.getD []
      let u ← Cslib.BitString.sampleList k
      let G₀bits := dualMatrixBits r n H'bits
      let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 S'bits G₀bits
      let c₀bits := preimageBits r n H'bits sbits
      let ybits := vecXorBits (vecMatBits k n G''bits u) c₀bits
      let m'bits ← A_M κ G''bits ybits
      return if m'bits.length == k then vecXorBits ybits (vecMatBits k n G''bits m'bits)
        else List.replicate (n + 1) false
    else
      return List.replicate (n + 1) false

/-- Uniform strict-PPT certificate for `niederreiterToMcElieceWord params A_M`. -/
@[fun_prop]
theorem isPPTOn_niederreiterToMcElieceWord (params : WordCodeParams)
    {A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A_M κ pk ct)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, pk, ct⟩ => niederreiterToMcElieceWord params A_M κ pk ct) := by
  have _ := @ComputableInPolyTime.optionIsSome
  have _ := @ComputableInPolyTime.optionGetD
  let enc1 := encProd (encKeyedInput encBits) (encSilentOption encBits)
  let enc2 := encProd enc1 encBits
  let G'' : (ℕ × List Bool × List Bool) × Option (List Bool) → List Bool := fun p =>
    Cslib.Matrix.mulBinary (params.dim p.1.1) (params.blockLen p.1.1 - params.codim p.1.1)
      (params.blockLen p.1.1) 1 (p.2.getD [])
      (dualMatrixBits (params.codim p.1.1) (params.blockLen p.1.1) p.1.2.1)
  let y : ((ℕ × List Bool × List Bool) × Option (List Bool)) × List Bool → List Bool := fun q =>
    vecXorBits (vecMatBits (params.dim q.1.1.1) (params.blockLen q.1.1.1) (G'' q.1) q.2)
      (preimageBits (params.codim q.1.1.1) (params.blockLen q.1.1.1) q.1.1.2.1 q.1.1.2.2)
  have hS : IsPPTOn (encKeyedInput encBits) (encSilentOption encBits)
      (fun x : ℕ × List Bool × List Bool => sampleGLBits (params.dim x.1) (4 * x.1)) := by
    realize_ppt
  have hu : IsPPTOn enc1 encBits
      (fun p : (ℕ × List Bool × List Bool) × Option (List Bool) =>
        Cslib.BitString.sampleList (params.dim p.1.1)) := by
    realize_ppt
  have hG'' : ComputableInPolyTime G'' enc1 encBits := by dsimp only [G'']; realize_ppt
  have hy : ComputableInPolyTime y enc2 encBits := by dsimp only [y]; realize_ppt
  have hcall : IsPPTOn enc2 encBits (fun q => A_M q.1.1.1 (G'' q.1) (y q)) := by
    have harg : ComputableInPolyTime
        (fun q : ((ℕ × List Bool × List Bool) × Option (List Bool)) × List Bool =>
          (q.1.1.1, G'' q.1, y q)) enc2 (encKeyedInput encBits) := by
      realize_ppt
    exact hA.preprocess harg
  let ret : (((ℕ × List Bool × List Bool) × Option (List Bool)) × List Bool) →
      List Bool → List Bool := fun q m'bits =>
    if m'bits.length == params.dim q.1.1.1 then
      vecXorBits (y q) (vecMatBits (params.dim q.1.1.1) (params.blockLen q.1.1.1) (G'' q.1) m'bits)
    else List.replicate (params.blockLen q.1.1.1 + 1) false
  have hpost : IsPPTOn enc2 encBits
      (fun q => (A_M q.1.1.1 (G'' q.1) (y q)).bind fun m'bits => pure (ret q m'bits)) :=
    hcall.bind_with (second := fun q m'bits => pure (ret q m'bits))
      (by dsimp only [ret]; realize_ppt : ComputableInPolyTime (fun r => ret r.1 r.2)
        (encProd enc2 encBits) encBits).isPPTOn
  have hbranch : IsPPTOn enc1 encBits
      (fun p => if p.2.isSome && p.1.2.1.length == params.codim p.1.1 * params.blockLen p.1.1 &&
          p.1.2.2.length == params.codim p.1.1 then
        (Cslib.BitString.sampleList (params.dim p.1.1)).bind fun u =>
          (A_M p.1.1 (G'' p) (y (p, u))).bind fun m'bits => pure (ret (p, u) m'bits)
        else pure (List.replicate (params.blockLen p.1.1 + 1) false)) :=
    IsPPTOn.cond (by realize_ppt) (IsPPTOn.bind_with hu hpost) (by realize_ppt)
  exact IsPPTOn.bind_with hS hbranch

end WordReductions

/-! ### 5. Statistical-distance bridge (`CloseTo`) to ideal games -/

section TVBridge

private noncomputable def idealMcElieceWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (ProbComp.eval (params.codeGen κ)).bind fun sample =>
    (PMF.uniformOfFintype (GL (Fin (params.dim κ)) (ZMod 2))).bind fun S =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
        (PMF.uniformOfFintype (Fin (params.dim κ) → ZMod 2)).bind fun m =>
          (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
              (params.weight_le_blockLen κ)).bind fun e =>
            let G := matFromBits (params.dim κ) (params.blockLen κ) sample.genMat
            let pk := matToBits (mcEliecePubKey S.val G P)
            let c := Cslib.BitString.zmodToBits
              (mcElieceEncrypt (mcEliecePubKey S.val G P) m e)
            (ProbComp.eval (A κ pk c)).bind fun m' =>
              PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))

private noncomputable def idealNiederreiterWordOWPMF (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  (ProbComp.eval (params.codeGen κ)).bind fun sample =>
    (PMF.uniformOfFintype (GL (Fin (params.codim κ)) (ZMod 2))).bind fun M =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (params.blockLen κ)))).bind fun P =>
        (uniformWeightVecPMF (params.blockLen κ) (params.weight κ)
            (params.weight_le_blockLen κ)).bind fun e =>
          let H := matFromBits (params.codim κ) (params.blockLen κ) sample.parityMat
          let pk := matToBits (niederreiterPubKey M.val H P)
          let s := Cslib.BitString.zmodToBits
            (Cslib.Code.syndrome (niederreiterPubKey M.val H P) e)
          (ProbComp.eval (A κ pk s)).bind fun e' =>
            PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))

private theorem map_map_eq_self_of_support {α β : Type*} (p : PMF α) (f : α → β) (g : β → α)
    (h : ∀ x ∈ p.support, g (f x) = x) :
    (p.map f).map g = p := by
  classical
  rw [PMF.map_comp]
  ext w
  rw [PMF.map_apply]
  trans ∑' x : α, if w = x then p x else 0
  · refine tsum_congr fun x => ?_
    by_cases hx : x ∈ p.support
    · simp [h x hx]
    · simp only [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  · rw [tsum_eq_single w fun x hx => ite_eq_right_iff.mpr fun h => absurd h.symm hx]
    simp

private theorem closeTo_sampleGLBits_inv_two_pow (m κ : ℕ) :
    CloseTo (ProbComp.eval (sampleGLBits m (4 * κ)))
      ((PMF.uniformOfFintype (GL (Fin m) (ZMod 2))).map fun S => some (matToBits S.val))
      ((2⁻¹ : ℝ≥0∞) ^ κ) :=
  (closeTo_sampleGLBits_uniform m (4 * κ)).mono (three_quarters_pow_four_mul_le_inv_two_pow κ)

private theorem closeTo_sampleSubsetProgram_inv_two_pow {n t : ℕ} (ht : t ≤ n) (κ : ℕ) :
    CloseTo (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
      ((uniformWeightVecPMF n t ht).map Cslib.BitString.zmodToBits) ((2⁻¹ : ℝ≥0∞) ^ κ) := by
  have hmap := (closeTo_sampleSubsetProgram_uniform (width := n + κ) ht).map
    Cslib.BitString.zmodToBits
  have hcomp := map_map_eq_self_of_support (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
    (Cslib.BitString.bitsToZMod n) Cslib.BitString.zmodToBits fun x hx =>
      Cslib.BitString.zmodToBits_bitsToZMod (mem_support_sampleSubsetProgram_bits ht hx).1
  rw [hcomp] at hmap
  refine hmap.mono ((ENNReal.ofReal_le_ofReal (choose_div_two_pow_add_le n t κ)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private theorem maskedPubKey_bits_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (P : Equiv.Perm (Fin n)) :
    Cslib.Matrix.mulBinary m m n 1 (matToBits A)
      (Cslib.Matrix.mulBinary m n n 1 (matToBits B) (permMatBits n (permOfEquiv P))) =
      matToBits (A * B * P.permMatrix (ZMod 2)) := by
  rw [permMatBits_permOfEquiv, ← matToBits_matFromBits (length_mulBinary_one ..)]
  simp only [matFromBits_mulBinary, matFromBits_matToBits, Matrix.mul_assoc]

private theorem mcElieceWord_c_eq (params : WordCodeParams) (κ : ℕ)
    (pk : Matrix (Fin (params.dim κ)) (Fin (params.blockLen κ)) (ZMod 2))
    (m : Fin (params.dim κ) → ZMod 2) (e : Fin (params.blockLen κ) → ZMod 2) :
    vecXorBits (vecMatBits (params.dim κ) (params.blockLen κ) (matToBits pk)
        (Cslib.BitString.zmodToBits m))
      (Cslib.BitString.zmodToBits e) = Cslib.BitString.zmodToBits (mcElieceEncrypt pk m e) := by
  have hc_len : (vecXorBits
      (vecMatBits (params.dim κ) (params.blockLen κ) (matToBits pk) (Cslib.BitString.zmodToBits m))
      (Cslib.BitString.zmodToBits e)).length = params.blockLen κ := by
    simp only [length_vecXorBits, length_vecMatBits, Cslib.BitString.length_zmodToBits, min_self]
  rw [← Cslib.BitString.zmodToBits_bitsToZMod hc_len,
    bitsToZMod_vecXorBits (length_vecMatBits _ _ _ _) (Cslib.BitString.length_zmodToBits e),
    bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits m), matFromBits_matToBits,
    Cslib.BitString.bitsToZMod_zmodToBits, Cslib.BitString.bitsToZMod_zmodToBits, mcElieceEncrypt]

private theorem bind_decide_replicate_succ_eq_false {α : Type*} (μ : PMF α) (m : ℕ)
    (f : α → List Bool) (hf : ∀ a ∈ μ.support, (f a).length = m) :
    μ.bind (fun a => PMF.pure (decide (List.replicate (m + 1) false = f a))) =
      PMF.pure false :=
  Probability.PMF.bind_eq_pure_of_forall_mem_support fun a ha => by
    have hne : List.replicate (m + 1) false ≠ f a := fun h => by
      have hlen := congrArg List.length h; simp [hf a ha] at hlen
    simp [hne]

private theorem closeTo_wordOW_ideal (d : ℕ) {n t κ : ℕ} (ht : t ≤ n) (baseMat : List Bool)
    (step : List Bool → PMF (List Bool) → PMF Bool)
    {real ideal : PMF Bool}
    (hreal : real = (ProbComp.eval (sampleGLBits d (4 * κ))).bind fun Sopt =>
      (ProbComp.eval (samplePermList n κ)).bind fun Popt =>
        match Sopt, Popt with
        | some S, some P =>
          let pk := Cslib.Matrix.mulBinary d d n 1 S
            (Cslib.Matrix.mulBinary d n n 1 baseMat (permMatBits n P))
          step pk (ProbComp.eval (sampleSubsetProgram n t (n + κ)))
        | _, _ => PMF.pure false)
    (hideal : ideal = (PMF.uniformOfFintype (GL (Fin d) (ZMod 2))).bind fun S =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
        let pk := Cslib.Matrix.mulBinary d d n 1 (matToBits S.val)
          (Cslib.Matrix.mulBinary d n n 1 baseMat (permMatBits n (permOfEquiv P)))
        step pk ((uniformWeightVecPMF n t ht).map Cslib.BitString.zmodToBits))
    (hstep : ∀ pk,
      CloseTo (step pk (ProbComp.eval (sampleSubsetProgram n t (n + κ))))
        (step pk ((uniformWeightVecPMF n t ht).map Cslib.BitString.zmodToBits))
        ((2⁻¹ : ℝ≥0∞) ^ κ)) :
    CloseTo real ideal (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  let body (Sopt : Option (List Bool)) (Popt : Option (List ℕ)) (μ : PMF (List Bool)) : PMF Bool :=
    match Sopt, Popt with
    | some S, some P =>
      step (Cslib.Matrix.mulBinary d d n 1 S
        (Cslib.Matrix.mulBinary d n n 1 baseMat (permMatBits n P))) μ
    | _, _ => PMF.pure false
  have hideal' : ideal =
      ((PMF.uniformOfFintype (GL (Fin d) (ZMod 2))).map fun S => some (matToBits S.val)).bind
        fun Sopt => ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun P =>
          some (permOfEquiv P)).bind fun Popt =>
            body Sopt Popt ((uniformWeightVecPMF n t ht).map Cslib.BitString.zmodToBits) := by
    rw [hideal]; simp [body, PMF.bind_map, Function.comp_def]
  rw [hreal, hideal']
  refine (CloseTo.bind (δ := (2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ)
    (closeTo_sampleGLBits_inv_two_pow d κ) fun Sopt _ =>
    CloseTo.bind (δ := (2⁻¹ : ℝ≥0∞) ^ κ) (closeTo_samplePermList_uniform n κ) fun Popt _ => ?_).mono
      (by ring : (2⁻¹ : ℝ≥0∞) ^ κ + ((2⁻¹ : ℝ≥0∞) ^ κ + (2⁻¹ : ℝ≥0∞) ^ κ) =
        3 * (2⁻¹ : ℝ≥0∞) ^ κ).le
  cases Sopt <;> cases Popt <;> first | exact (CloseTo.refl _).mono zero_le | exact hstep _

private theorem closeTo_mcElieceWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (mcElieceWordOWExperiment params κ A))
      (idealMcElieceWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set k := params.dim κ
  set n := params.blockLen κ
  set t := params.weight κ
  simp only [mcElieceWordOWExperiment, PKE.owExperiment, mcElieceWordPKE, mcElieceWordKeyGen,
    mcElieceWordEncrypt, idealMcElieceWordOWPMF, eval_sampleList_eq_uniform_zmodToBits, pmf_norm]
  refine (CloseTo.bind (δ := 3 * (2⁻¹ : ℝ≥0∞) ^ κ)
      (CloseTo.refl (ProbComp.eval (params.codeGen κ))) fun sample hsample => ?_).mono
    (by simp only [zero_add, le_refl])
  obtain ⟨_, code, _, hG, _, _, _⟩ := params.codeGen_valid κ sample hsample
  refine closeTo_wordOW_ideal k (params.weight_le_blockLen κ) sample.genMat
    (fun pk μe => (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
      μe.bind fun ebits =>
        (ProbComp.eval (A κ pk (vecXorBits (vecMatBits k n pk (Cslib.BitString.zmodToBits m))
          ebits))).bind fun m' => PMF.pure (decide (m' = Cslib.BitString.zmodToBits m)))
    ?_ ?_ fun pk => (CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow (params.weight_le_blockLen κ) κ)
        fun _ _ => CloseTo.refl _).mono (by simp)
  · refine congrArg _ (funext fun Sopt => congrArg _ (funext fun Popt => ?_))
    have hfail := bind_decide_replicate_succ_eq_false (PMF.uniformOfFintype (Fin k → ZMod 2)) k
      Cslib.BitString.zmodToBits fun m _ => Cslib.BitString.length_zmodToBits m
    cases Sopt <;> cases Popt <;>
      first | simpa [pmf_norm] using hfail | (simp only [Option.isSome_some, Bool.and_self,
        ↓reduceIte, Option.getD_some, Option.elim_some, length_mulBinary_one,
        Cslib.BitString.length_zmodToBits, beq_self_eq_true, pmf_norm]; rfl)
  · simp only [PMF.bind_map]
    refine congrArg _ (funext fun S => congrArg _ (funext fun P =>
      congrArg _ (funext fun m => congrArg _ (funext fun e => ?_))))
    dsimp only [Function.comp_apply]
    rw [hG, matFromBits_matToBits, maskedPubKey_bits_eq S.val code.G P,
      show S.val * code.G * P.permMatrix (ZMod 2) = mcEliecePubKey S.val code.G P from rfl,
      mcElieceWord_c_eq params κ (mcEliecePubKey S.val code.G P) m e]

private theorem closeTo_niederreiterWordOW_ideal (params : WordCodeParams) (κ : ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    CloseTo (ProbComp.eval (niederreiterWordOWExperiment params κ A))
      (idealNiederreiterWordOWPMF params κ A) (3 * (2⁻¹ : ℝ≥0∞) ^ κ) := by
  set r := params.codim κ
  set n := params.blockLen κ
  set t := params.weight κ
  simp only [niederreiterWordOWExperiment, PKE.owExperiment, niederreiterWordPKE,
    niederreiterWordKeyGen, niederreiterWordEncrypt, idealNiederreiterWordOWPMF, pmf_norm]
  refine (CloseTo.bind (δ := 3 * (2⁻¹ : ℝ≥0∞) ^ κ)
      (CloseTo.refl (ProbComp.eval (params.codeGen κ))) fun sample hsample => ?_).mono
    (by simp only [zero_add, le_refl])
  obtain ⟨_, code, _, _, hH, _, _⟩ := params.codeGen_valid κ sample hsample
  refine closeTo_wordOW_ideal r (params.weight_le_blockLen κ) sample.parityMat
    (fun pk μe => μe.bind fun ebits =>
      (ProbComp.eval (A κ pk (wordHash r pk ebits))).bind fun e' => PMF.pure (decide (e' = ebits)))
    ?_ ?_ fun pk => (CloseTo.bind (closeTo_sampleSubsetProgram_inv_two_pow
      (params.weight_le_blockLen κ) κ) fun _ _ => CloseTo.refl _).mono (by simp)
  · refine congrArg _ (funext fun Mopt => congrArg _ (funext fun Popt => ?_))
    have hfail := bind_decide_replicate_succ_eq_false
      (ProbComp.eval (sampleSubsetProgram n t (n + κ))) n id
      fun e he => (mem_support_sampleSubsetProgram_bits (params.weight_le_blockLen κ) he).1
    cases Mopt with
    | none => simpa [pmf_norm] using hfail
    | some M =>
      cases Popt with
      | none => simpa [pmf_norm] using hfail
      | some P =>
        simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some,
          Option.elim_some, length_mulBinary_one, beq_self_eq_true, Bool.true_and, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ebits he => ?_
        obtain ⟨helen, hewt, _⟩ :=
          mem_support_sampleSubsetProgram_bits (params.weight_le_blockLen κ) he
        simp only [helen, hewt, beq_self_eq_true, Bool.and_self, ↓reduceIte, pmf_norm]
        rfl
  · simp only [PMF.bind_map]
    refine congrArg _ (funext fun M => congrArg _ (funext fun P =>
      congrArg _ (funext fun e => ?_)))
    dsimp only [Function.comp_apply]
    have hs_eq : wordHash r (matToBits (niederreiterPubKey M.val code.H P))
        (Cslib.BitString.zmodToBits e) =
        Cslib.BitString.zmodToBits
          (Cslib.Code.syndrome (niederreiterPubKey M.val code.H P) e) := by
      rw [← Cslib.BitString.zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
        bitsToZMod_wordHash (Cslib.BitString.length_zmodToBits e), matFromBits_matToBits,
        Cslib.BitString.bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
    rw [hH, maskedPubKey_bits_eq M.val code.H P,
      show M.val * code.H * P.permMatrix (ZMod 2) = niederreiterPubKey M.val code.H P from rfl,
      hs_eq, matFromBits_matToBits]

end TVBridge

/-! ### 6. Word-level reduction inequalities and asymptotic OW-CPA equivalence -/

section WordEquivalence

private theorem tsum_comm_mul {α β : Type*} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * f a b) = ∑' b, q b * ∑' a, p a * f a b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

private theorem tsum_comm_niederreiter {α β γ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * f a b c) =
      ∑' c, r c * ∑' a, p a * ∑' b, q b * f a b c :=
  (tsum_congr fun a => congrArg (p a * ·) (tsum_comm_mul q r (f a))).trans
    (tsum_comm_mul p r fun a c => ∑' b, q b * f a b c)

private theorem tsum_comm_mcEliece {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (s : PMF δ) (f : α → β → γ → δ → ℝ≥0∞) :
    (∑' a, p a * ∑' b, q b * ∑' c, r c * ∑' d, s d * f a b c d) =
      ∑' c, r c * ∑' a, p a * ∑' d, s d * ∑' b, q b * f a b c d :=
  (tsum_congr fun a => congrArg (p a * ·)
    (tsum_comm_mul q r fun b c => ∑' d, s d * f a b c d)).trans
    ((tsum_comm_mul p r fun a c => ∑' b, q b * ∑' d, s d * f a b c d).trans
      (tsum_congr fun c => congrArg (r c * ·) (tsum_congr fun a => congrArg (p a * ·)
        (tsum_comm_mul q s fun b d => f a b c d))))

private theorem tsum_uniform_comp_word {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α)
    (f : α → ℝ≥0∞) :
    (∑' x : α, (PMF.uniformOfFintype α) x * f (e x)) =
      ∑' y : α, (PMF.uniformOfFintype α) y * f y :=
  (tsum_congr fun _ => by simp [PMF.uniformOfFintype_apply]).trans
    (e.tsum_eq fun y => (PMF.uniformOfFintype α) y * f y)

private theorem owAdvantage_le_of_mid_ge (κ : ℕ) (e₁ e₂ : ProbComp Bool) (i₁ i₂ mid : PMF Bool)
    (h₁ : CloseTo (ProbComp.eval e₁) i₁ (3 * (2⁻¹ : ℝ≥0∞) ^ κ))
    (h₂ : i₁.toOuterMeasure {true} ≤ mid.toOuterMeasure {true})
    (hmid : CloseTo mid i₂ ((2⁻¹ : ℝ≥0∞) ^ κ))
    (h₃ : CloseTo i₂ (ProbComp.eval e₂) (3 * (2⁻¹ : ℝ≥0∞) ^ κ)) :
    (ProbComp.eval e₁ true).toNNReal ≤
      (ProbComp.eval e₂ true).toNNReal + 7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  refine ((h₁ {true}).trans (add_le_add (h₂.trans (hmid {true})) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (h₃ {true}) le_rfl) le_rfl).trans_eq ?_
  ring

private noncomputable def idealMcElieceToNiederreiterMid (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ
  let r := params.codim κ
  let n := params.blockLen κ
  (ProbComp.eval (params.codeGen κ)).bind fun sample =>
    (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).bind fun S =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
        (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun m =>
          (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
            ((PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).map fun M =>
                some (matToBits M.val)).bind fun M'opt =>
              let G := matFromBits k n sample.genMat
              let G'bits := matToBits (mcEliecePubKey S.val G P)
              let ybits := Cslib.BitString.zmodToBits
                (mcElieceEncrypt (mcEliecePubKey S.val G P) m e)
              (if M'opt.isSome then
                let M'bits := M'opt.getD []
                let H₀bits := dualMatrixBits k n G'bits
                let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 M'bits H₀bits
                let sbits := wordHash r H''bits ybits
                (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
                  let R₀bits := rightInverseBits k n G'bits
                  PMF.pure (if e'bits.length == n then
                    let s'bits := wordHash r H''bits e'bits
                    if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
                    else List.replicate (k + 1) false else List.replicate (k + 1) false)
              else PMF.pure (List.replicate (k + 1) false)).bind
                fun m' => PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))

private theorem ideal_mcElieceToNiederreiterWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (code : FiniteCode (params.dim κ) (params.codim κ) (params.blockLen κ))
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (S : GL (Fin (params.dim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (m : Fin (params.dim κ) → ZMod 2) (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let G'bits := matToBits (mcEliecePubKey S.val code.G P)
    let ybits := Cslib.BitString.zmodToBits
      (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e)
    ∑' M'' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M'' *
      (ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M''.val code.H P))
        (Cslib.BitString.zmodToBits
          (Cslib.Code.syndrome (niederreiterPubKey M''.val code.H P)
            e)))).toOuterMeasure {Cslib.BitString.zmodToBits e} ≤
      ∑' M' : GL (Fin r) (ZMod 2), (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))) M' *
        (let H''bits := Cslib.Matrix.mulBinary r (n - k) n 1 (matToBits M'.val)
          (dualMatrixBits k n G'bits)
         let sbits := wordHash r H''bits ybits
         (ProbComp.eval (A_N κ H''bits sbits)).bind fun e'bits =>
           let R₀bits := rightInverseBits k n G'bits
           (PMF.pure (if e'bits.length == n then
             let s'bits := wordHash r H''bits e'bits
             if s'bits == sbits then vecMatBits n k R₀bits (vecXorBits ybits e'bits)
             else List.replicate (k + 1) false else List.replicate (k + 1) false)).bind
             fun m' => PMF.pure (decide (m' = Cslib.BitString.zmodToBits m))).toOuterMeasure
             {true} := by
  classical
  intro k r n G'bits ybits
  set G' := mcEliecePubKey S.val code.G P
  have hdim_nk : n - k = r := Nat.sub_eq_of_eq_add' code.dim_add.symm
  have horthP : G' * (niederreiterPubKey (1 : Matrix (Fin r) (Fin r) (ZMod 2))
      code.H P).transpose = 0 := by
    simpa [G'] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val
      (1 : Matrix (Fin r) (Fin r) (ZMod 2)) code.G code.H P code.orth
  obtain ⟨Q, hQ⟩ := canonicalDual_eq_gl_mul_maskedParity code G' P
    (rank_masked_generator code S P) horthP
  have hR : G' * matFromBits n k (rightInverseBits k n G'bits) = 1 := by
    simpa [G'bits, matFromBits_matToBits] using rightInverseBits_spec (r := k) (c := n)
      (Mbits := G'bits) (by simpa [G'bits, matFromBits_matToBits] using
        rank_masked_generator code S P)
  rw [← tsum_uniform_comp_word (Equiv.mulRight Q)]
  refine tsum_le_tsum fun M' => mul_le_mul_of_nonneg_left ?_ zero_le
  set H'' := niederreiterPubKey (M' * Q).val code.H P
  have hH_bits : Cslib.Matrix.mulBinary r (n - k) n 1 (matToBits M'.val)
      (dualMatrixBits k n G'bits) = matToBits H'' := by
    rw [← matToBits_matFromBits (length_mulBinary_one ..), mulBinary_reindex_eq hdim_nk,
      matFromBits_matToBits, hQ]
    dsimp only [H'']
    rw [niederreiterPubKey, niederreiterPubKey, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  have hGH : G' * H''.transpose = 0 := by
    simpa [G', H''] using mcEliecePubKey_mul_niederreiterPubKey_transpose S.val (M' * Q).val
      code.G code.H P code.orth
  have hs_bits : wordHash r (matToBits H'') ybits = zmodToBits (Cslib.Code.syndrome H'' e) := by
    rw [← zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
      bitsToZMod_wordHash (length_zmodToBits _), matFromBits_matToBits,
      bitsToZMod_zmodToBits, ← Cslib.Code.syndrome_eq, syndrome_mcElieceEncrypt hGH m e]
  have hse_bits : wordHash r (matToBits H'') (zmodToBits e) =
      zmodToBits (Cslib.Code.syndrome H'' e) := by
    rw [← zmodToBits_bitsToZMod (k := r) (length_wordHash r _ _),
      bitsToZMod_wordHash (length_zmodToBits e), matFromBits_matToBits,
      bitsToZMod_zmodToBits, Cslib.Code.syndrome_eq]
  have hrec : vecMatBits n k (rightInverseBits k n G'bits)
      (vecXorBits ybits (zmodToBits e)) = zmodToBits m := by
    have hxlen : (vecXorBits ybits (zmodToBits e)).length = n := by
      dsimp only [ybits, n]
      simp [length_vecXorBits]
    rw [← zmodToBits_bitsToZMod (k := k) (length_vecMatBits n k _ _), bitsToZMod_vecMatBits hxlen,
      bitsToZMod_vecXorBits (length_zmodToBits _) (length_zmodToBits e),
      bitsToZMod_zmodToBits, bitsToZMod_zmodToBits, zmod2_add_eq_sub, mcElieceEncrypt,
      add_sub_cancel_right, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  change (ProbComp.eval (A_N κ (matToBits H'')
      (zmodToBits (Cslib.Code.syndrome H'' e)))).toOuterMeasure {zmodToBits e} ≤ _
  rw [hH_bits]
  dsimp only
  rw [hs_bits, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply_singleton]
  refine le_trans ?_ (le_tsum (f := _) (zmodToBits e))
  simp [n, hse_bits, hrec]

private theorem bind_codeGen_toOuterMeasure_le (params : WordCodeParams) (κ : ℕ)
    (f g : WordCodeSample → PMF Bool)
    (h : ∀ sample (code : FiniteCode (params.dim κ) (params.codim κ) (params.blockLen κ)),
      sample.genMat = matToBits code.G → sample.parityMat = matToBits code.H →
      (f sample).toOuterMeasure {true} ≤ (g sample).toOuterMeasure {true}) :
    ((ProbComp.eval (params.codeGen κ)).bind f).toOuterMeasure {true} ≤
      ((ProbComp.eval (params.codeGen κ)).bind g).toOuterMeasure {true} := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun sample => ?_
  by_cases hsample : sample ∈ (ProbComp.eval (params.codeGen κ)).support
  · obtain ⟨_, code, _, hG, hH, _, _⟩ := params.codeGen_valid κ sample hsample
    exact mul_le_mul_of_nonneg_left (h sample code hG hH) zero_le
  · simp only [PMF.mem_support_iff, not_not] at hsample
    simp [hsample]

/-- **Concrete Reduction Direction 1 (`Word Niederreiter ≤ Word McEliece`):** for every word
adversary `A_N`, `A_N`'s Niederreiter advantage is at most `mcElieceToNiederreiterWord params A_N`'s
McEliece advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_niederreiter_le_mcElieceWord (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    niederreiterWordOWAdvantage params κ A_N ≤
      mcElieceWordOWAdvantage params κ (mcElieceToNiederreiterWord params A_N) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealMcElieceToNiederreiterMid params κ A_N)
    (closeTo_niederreiterWordOW_ideal params κ A_N) ?_ ?_
    (closeTo_mcElieceWordOW_ideal params κ (mcElieceToNiederreiterWord params A_N)).symm
  · refine bind_codeGen_toOuterMeasure_le params κ _ _ fun sample code hG hH => ?_
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), PMF.bind_map,
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2))),
      PMF.toOuterMeasure_apply_singleton, Probability.PMF.bind_pure_decide_eq_apply_true']
    simp only [Function.comp_apply, Option.isSome_some, ↓reduceIte, Option.getD_some,
      PMF.bind_bind, hG, hH, matFromBits_matToBits]
    have hreord :
        (∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
              ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M.val code.H P))
                (zmodToBits (Cslib.Code.syndrome
                  (niederreiterPubKey M.val code.H P) e))) (zmodToBits e)) =
        ∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
              ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
                ∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
                  ProbComp.eval (A_N κ (matToBits (niederreiterPubKey M.val code.H P))
                    (zmodToBits (Cslib.Code.syndrome
                      (niederreiterPubKey M.val code.H P) e))) (zmodToBits e) := by
      symm
      simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact tsum_comm_niederreiter _ _ _ _
    rw [hreord]
    exact tsum_le_tsum fun S => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
            (by simpa only [PMF.toOuterMeasure_apply_singleton] using
              ideal_mcElieceToNiederreiterWord_inner_ge params κ code A_N S P m e) zero_le)
          zero_le) zero_le) zero_le
  · refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (CloseTo.refl _) fun _ _ => by
        simp only [mcElieceToNiederreiterWord, ProbComp.eval_bind, PMF.bind_bind]
        refine CloseTo.bind (δ := 0) (closeTo_sampleGLBits_inv_two_pow (params.codim κ) κ).symm
          fun M'opt _ => ?_
        cases M'opt <;>
          simpa only [Option.isSome_none, Option.isSome_some, length_matToBits,
            Cslib.BitString.length_zmodToBits, beq_self_eq_true, Bool.false_and, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, Option.getD_some, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind] using CloseTo.refl _).mono
              (by simp only [add_zero, zero_add, le_rfl])

private noncomputable def idealNiederreiterToMcElieceMid (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) : PMF Bool :=
  let k := params.dim κ
  let r := params.codim κ
  let n := params.blockLen κ
  (ProbComp.eval (params.codeGen κ)).bind fun sample =>
    (PMF.uniformOfFintype (GL (Fin r) (ZMod 2))).bind fun M =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun P =>
        (uniformWeightVecPMF n (params.weight κ) (params.weight_le_blockLen κ)).bind fun e =>
          ((PMF.uniformOfFintype (GL (Fin k) (ZMod 2))).map fun S =>
              some (matToBits S.val)).bind fun S'opt =>
            let H := matFromBits r n sample.parityMat
            let H'bits := matToBits (niederreiterPubKey M.val H P)
            let sbits := Cslib.BitString.zmodToBits (Cslib.Code.syndrome
              (niederreiterPubKey M.val H P) e)
            (if S'opt.isSome then
              let S'bits := S'opt.getD []
              (PMF.uniformOfFintype (Fin k → ZMod 2)).bind fun u =>
                let G₀bits := dualMatrixBits r n H'bits
                let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 S'bits G₀bits
                let c₀bits := preimageBits r n H'bits sbits
                let ybits := vecXorBits (vecMatBits k n G''bits (Cslib.BitString.zmodToBits u))
                  c₀bits
                (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
                  PMF.pure (if m'bits.length == k then
                    vecXorBits ybits (vecMatBits k n G''bits m'bits)
                    else List.replicate (n + 1) false)
            else PMF.pure (List.replicate (n + 1) false)).bind fun e' =>
              PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))

private theorem ideal_niederreiterToMcElieceWord_inner_ge (params : WordCodeParams) (κ : ℕ)
    (code : FiniteCode (params.dim κ) (params.codim κ) (params.blockLen κ))
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (M : GL (Fin (params.codim κ)) (ZMod 2)) (P : Equiv.Perm (Fin (params.blockLen κ)))
    (e : Fin (params.blockLen κ) → ZMod 2) :
    let k := params.dim κ
    let r := params.codim κ
    let n := params.blockLen κ
    let H'bits := matToBits (niederreiterPubKey M.val code.H P)
    let sbits := Cslib.BitString.zmodToBits
      (Cslib.Code.syndrome (niederreiterPubKey M.val code.H P) e)
    ∑' S'' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S'' *
      ∑' u' : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u' *
        (ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S''.val code.G P))
          (Cslib.BitString.zmodToBits (mcElieceEncrypt (mcEliecePubKey S''.val code.G P)
            u' e)))).toOuterMeasure {Cslib.BitString.zmodToBits u'} ≤
      ∑' S' : GL (Fin k) (ZMod 2), (PMF.uniformOfFintype (GL (Fin k) (ZMod 2))) S' *
        ∑' u : Fin k → ZMod 2, (PMF.uniformOfFintype (Fin k → ZMod 2)) u *
          (let G''bits := Cslib.Matrix.mulBinary k (n - r) n 1 (matToBits S'.val)
            (dualMatrixBits r n H'bits)
           let c₀bits := preimageBits r n H'bits sbits
           let ybits := vecXorBits (vecMatBits k n G''bits (Cslib.BitString.zmodToBits u)) c₀bits
           (ProbComp.eval (A_M κ G''bits ybits)).bind fun m'bits =>
             (PMF.pure (if m'bits.length == k then
               vecXorBits ybits (vecMatBits k n G''bits m'bits)
               else List.replicate (n + 1) false)).bind fun e' =>
               PMF.pure (decide (e' = Cslib.BitString.zmodToBits e))).toOuterMeasure {true} := by
  classical
  intro k r n H'bits sbits
  have hdim_nr : n - r = k := Nat.sub_eq_of_eq_add code.dim_add.symm
  obtain ⟨Q, m₀, hG, he⟩ := canonicalGen_preimage_shift code M P e
  rw [← tsum_uniform_comp_word (Equiv.mulRight Q)]
  refine tsum_le_tsum fun S' => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← tsum_uniform_comp_word (Equiv.addRight (Matrix.vecMul m₀ (S' * Q).val⁻¹))]
  refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
  set G'' := mcEliecePubKey (S' * Q).val code.G P
  set u' := u + Matrix.vecMul m₀ (S' * Q).val⁻¹
  have hG_bits : Cslib.Matrix.mulBinary k (n - r) n 1 (matToBits S'.val)
      (dualMatrixBits r n H'bits) = matToBits G'' := by
    rw [← matToBits_matFromBits (length_mulBinary_one ..), mulBinary_reindex_eq hdim_nr,
      matFromBits_matToBits, hG S']
  have hc0_len : (preimageBits r n H'bits sbits).length = n := length_preimageBits_eq r n _ _
  have hy_len : (vecXorBits (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u))
      (preimageBits r n H'bits sbits)).length = n := by
    dsimp only [n] at hc0_len ⊢
    simp [length_vecXorBits, hc0_len]
  have hy_bits : vecXorBits (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u))
      (preimageBits r n H'bits sbits) =
      Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e) := by
    rw [← Cslib.BitString.zmodToBits_bitsToZMod hy_len,
      bitsToZMod_vecXorBits (length_vecMatBits k n _ _) hc0_len,
      bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits u), matFromBits_matToBits,
      Cslib.BitString.bitsToZMod_zmodToBits, ← he S' u]
    rfl
  have hrec : vecXorBits (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e))
      (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u')) =
      Cslib.BitString.zmodToBits e := by
    have hlen : (vecXorBits (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e))
        (vecMatBits k n (matToBits G'') (Cslib.BitString.zmodToBits u'))).length = n := by
      dsimp only [n]
      simp [length_vecXorBits]
    rw [← Cslib.BitString.zmodToBits_bitsToZMod hlen,
      bitsToZMod_vecXorBits (Cslib.BitString.length_zmodToBits _) (length_vecMatBits k n _ _),
      Cslib.BitString.bitsToZMod_zmodToBits,
      bitsToZMod_vecMatBits (Cslib.BitString.length_zmodToBits u'), matFromBits_matToBits,
      Cslib.BitString.bitsToZMod_zmodToBits, zmod2_add_eq_sub, mcElieceEncrypt, add_sub_cancel_left]
  change (ProbComp.eval (A_M κ (matToBits G'')
      (Cslib.BitString.zmodToBits (mcElieceEncrypt G'' u' e)))).toOuterMeasure
        {Cslib.BitString.zmodToBits u'} ≤ _
  rw [hG_bits]
  dsimp only
  rw [hy_bits, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply_singleton]
  refine le_trans ?_ (le_tsum (f := _) (Cslib.BitString.zmodToBits u'))
  simp [k, hrec]

/-- **Concrete Reduction Direction 2 (`Word McEliece ≤ Word Niederreiter`):** for every word
adversary `A_M`, `A_M`'s McEliece advantage is at most `niederreiterToMcElieceWord params A_M`'s
Niederreiter advantage plus `7 * (2⁻¹) ^ κ` (with zero guessing-floor loss). -/
theorem owAdvantage_mcEliece_le_niederreiterWord (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) :
    mcElieceWordOWAdvantage params κ A_M ≤
      niederreiterWordOWAdvantage params κ (niederreiterToMcElieceWord params A_M) +
        7 * (2⁻¹ : ℝ≥0) ^ κ := by
  refine owAdvantage_le_of_mid_ge κ _ _ _ _ (idealNiederreiterToMcElieceMid params κ A_M)
    (closeTo_mcElieceWordOW_ideal params κ A_M) ?_ ?_
    (closeTo_niederreiterWordOW_ideal params κ (niederreiterToMcElieceWord params A_M)).symm
  · refine bind_codeGen_toOuterMeasure_le params κ _ _ fun sample code hG hH => ?_
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Equiv.Perm (Fin _))),
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_bind_apply (uniformWeightVecPMF _ _ _), PMF.bind_map,
      PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (GL (Fin _) (ZMod 2)))]
    simp only [Function.comp_apply, Option.isSome_some, ↓reduceIte, Option.getD_some,
      PMF.bind_bind, hG, hH, matFromBits_matToBits]
    simp_rw [PMF.toOuterMeasure_bind_apply (PMF.uniformOfFintype (Fin _ → ZMod 2)),
      PMF.toOuterMeasure_apply_singleton, Probability.PMF.bind_pure_decide_eq_apply_true']
    have hreord :
        (∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
              ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
                ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S.val code.G P))
                  (Cslib.BitString.zmodToBits
                    (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e)))
                    (Cslib.BitString.zmodToBits m)) =
        ∑' M : GL (Fin (params.codim κ)) (ZMod 2), (PMF.uniformOfFintype _) M *
          ∑' P : Equiv.Perm (Fin (params.blockLen κ)), (PMF.uniformOfFintype _) P *
            ∑' e, (uniformWeightVecPMF _ _ (params.weight_le_blockLen κ)) e *
              ∑' S : GL (Fin (params.dim κ)) (ZMod 2), (PMF.uniformOfFintype _) S *
                ∑' m : Fin (params.dim κ) → ZMod 2, (PMF.uniformOfFintype _) m *
                  ProbComp.eval (A_M κ (matToBits (mcEliecePubKey S.val code.G P))
                    (Cslib.BitString.zmodToBits
                      (mcElieceEncrypt (mcEliecePubKey S.val code.G P) m e)))
                      (Cslib.BitString.zmodToBits m) := by
      symm
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact tsum_comm_mcEliece _ _ _ _ _
    rw [hreord]
    exact tsum_le_tsum fun M => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun e => mul_le_mul_of_nonneg_left
          (by simpa only [PMF.toOuterMeasure_apply_singleton] using
            ideal_niederreiterToMcElieceWord_inner_ge params κ code A_M M P e) zero_le)
        zero_le) zero_le
  · refine (CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ =>
      CloseTo.bind (CloseTo.refl _) fun _ _ => CloseTo.bind (CloseTo.refl _) fun _ _ => by
        simp only [niederreiterToMcElieceWord, ProbComp.eval_bind, PMF.bind_bind]
        refine CloseTo.bind (δ := 0) (closeTo_sampleGLBits_inv_two_pow (params.dim κ) κ).symm
          fun S'opt _ => ?_
        cases S'opt <;>
          simpa only [Option.isSome_none, Option.isSome_some, length_matToBits,
            Cslib.BitString.length_zmodToBits, beq_self_eq_true, Bool.false_and, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, Option.getD_some, ProbComp.eval_bind,
            ProbComp.eval_pure, eval_sampleList_bind, PMF.bind_bind] using CloseTo.refl _).mono
              (by simp only [add_zero, zero_add, le_rfl])

/-- Constant all-zero guessing adversary wins in the ideal McEliece OW-CPA experiment with exact
probability `(2⁻¹) ^ params.dim κ`; since `mcElieceWordOWExperiment` is within `3 * (2⁻¹) ^ κ`
statistical distance of the ideal game, `WordMcElieceOWCPA params` forces `Negligible (2⁻ᵏ)`
automatically. -/
theorem negligible_inv_two_pow_dim_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) :
    Negligible (fun κ => (2⁻¹ : ℝ≥0) ^ params.dim κ) := by
  let A₀ : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
    fun κ _ _ => pure (List.replicate (params.dim κ) false)
  have hA₀ : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, ct⟩ => A₀ κ pk ct) := by ppt
  have hcol : ∀ κ, (2⁻¹ : ℝ≥0) ^ params.dim κ ≤
      mcElieceWordOWAdvantage params κ A₀ + 3 * (2⁻¹ : ℝ≥0) ^ κ := by
    intro κ
    have hzero : List.replicate (params.dim κ) false =
        Cslib.BitString.zmodToBits (0 : Fin (params.dim κ) → ZMod 2) := by
      rw [← Cslib.BitString.bitsToZMod_replicate_false,
        Cslib.BitString.zmodToBits_bitsToZMod (List.length_replicate ..)]
    have hideal : (idealMcElieceWordOWPMF params κ A₀).toOuterMeasure {true} =
        (2⁻¹ : ℝ≥0∞) ^ params.dim κ := by
      simp only [idealMcElieceWordOWPMF, A₀, ProbComp.eval_pure, PMF.pure_bind, hzero,
        zmodToBits_injective.eq_iff, PMF.bind_const, PMF.toOuterMeasure_apply_singleton,
        Probability.PMF.bind_pure_decide_eq_apply_true, ← uniformOfFintype_vec_zero]
    refine ENNReal.coe_le_coe.mp ?_
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, mcElieceWordOWAdvantage,
      PKE.owAdvantage, Experiment.succProbability, Game.succProbability]
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ← PMF.toOuterMeasure_apply_singleton]
    exact hideal ▸ (closeTo_mcElieceWordOW_ideal params κ A₀).symm {true}
  have hM0 := hM A₀ hA₀
  negligible using hcol

/-- **Asymptotic Direction 1 (`Word McEliece OW-CPA → Word Niederreiter OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordNiederreiterOWCPA_of_wordMcElieceOWCPA (params : WordCodeParams)
    (hM : WordMcElieceOWCPA params) : WordNiederreiterOWCPA params := by
  intro A_N hA_N
  have hred := hM (mcElieceToNiederreiterWord params A_N)
    (isPPTOn_mcElieceToNiederreiterWord params hA_N)
  negligible using (fun κ => owAdvantage_niederreiter_le_mcElieceWord params κ A_N)

/-- **Asymptotic Direction 2 (`Word Niederreiter OW-CPA → Word McEliece OW-CPA`):** holds
unconditionally for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_of_wordNiederreiterOWCPA (params : WordCodeParams)
    (hN : WordNiederreiterOWCPA params) : WordMcElieceOWCPA params := by
  intro A_M hA_M
  have hred := hN (niederreiterToMcElieceWord params A_M)
    (isPPTOn_niederreiterToMcElieceWord params hA_M)
  negligible using (fun κ => owAdvantage_mcEliece_le_niederreiterWord params κ A_M)

/-- **Headline Equivalence:** word-level McEliece OW-CPA security holds if and only if
word-level Niederreiter OW-CPA security holds for every `WordCodeParams`. -/
theorem wordMcElieceOWCPA_iff_wordNiederreiterOWCPA (params : WordCodeParams) :
    WordMcElieceOWCPA params ↔ WordNiederreiterOWCPA params :=
  ⟨wordNiederreiterOWCPA_of_wordMcElieceOWCPA params,
    wordMcElieceOWCPA_of_wordNiederreiterOWCPA params⟩

end WordEquivalence

section ValidationWitnesses

-- `mcElieceWordEncrypt` rejects wrong-length `pk` (truncated or suffixed) even on valid-length `m`.
private example (params : WordCodeParams) (κ : ℕ) (pk : List Bool)
    (hpk : pk.length ≠ params.dim κ * params.blockLen κ) :
    mcElieceWordEncrypt params κ pk (List.replicate (params.dim κ) false) = pure none := by
  simp [mcElieceWordEncrypt, hpk]

-- `mcElieceWordEncrypt` rejects wrong-length `m` (preventing stride confusion and suffix erasure)
-- even on valid-length `pk`.
private example (params : WordCodeParams) (κ : ℕ) (m : List Bool)
    (hm : m.length ≠ params.dim κ) :
    mcElieceWordEncrypt params κ
        (List.replicate (params.dim κ * params.blockLen κ) false) m = pure none := by
  simp [mcElieceWordEncrypt, hm]

-- `mcElieceWordDecrypt` rejects wrong-length `sk` (preventing secret-key suffix malleability)
-- even on valid-length `c`.
private example (params : WordCodeParams) (κ : ℕ) (sk : List Bool)
    (hsk : sk.length ≠
      params.dim κ * params.dim κ + params.blockLen κ * params.blockLen κ +
        params.trapdoorLen κ) :
    mcElieceWordDecrypt params κ sk (List.replicate (params.blockLen κ) false) = none := by
  simp [mcElieceWordDecrypt, hsk]

-- `mcElieceWordDecrypt` rejects wrong-length `c` (preventing unbounded stride-confusion collisions)
-- even on valid-length `sk`.
private example (params : WordCodeParams) (κ : ℕ) (c : List Bool)
    (hc : c.length ≠ params.blockLen κ) :
    mcElieceWordDecrypt params κ
        (List.replicate
          (params.dim κ * params.dim κ + params.blockLen κ * params.blockLen κ +
            params.trapdoorLen κ) false)
        c = none := by
  simp [mcElieceWordDecrypt, hc]

-- `niederreiterWordEncrypt` rejects wrong-length `pk` even on exact-length, exact-weight `e`.
private example (params : WordCodeParams) (κ : ℕ) (pk : List Bool)
    (hpk : pk.length ≠ params.codim κ * params.blockLen κ) :
    niederreiterWordEncrypt params κ pk
        (List.replicate (params.weight κ) true ++
          List.replicate (params.blockLen κ - params.weight κ) false) = pure none := by
  simp [niederreiterWordEncrypt, hpk]

-- `niederreiterWordEncrypt` rejects wrong-length `e` even with valid `pk` and arbitrary weight.
private example (params : WordCodeParams) (κ : ℕ) (e : List Bool)
    (he : e.length ≠ params.blockLen κ) :
    niederreiterWordEncrypt params κ
        (List.replicate (params.codim κ * params.blockLen κ) false) e = pure none := by
  simp [niederreiterWordEncrypt, he]

-- `niederreiterWordEncrypt` rejects wrong-Hamming-weight `e` even with valid `pk` and exact length.
private example (params : WordCodeParams) (κ : ℕ) (e : List Bool)
    (he : e.count true ≠ params.weight κ) :
    niederreiterWordEncrypt params κ
        (List.replicate (params.codim κ * params.blockLen κ) false) e = pure none := by
  simp [niederreiterWordEncrypt, he]

-- `niederreiterWordDecrypt` rejects wrong-length `sk` (preventing secret-key suffix malleability)
-- even on exact-length `s`.
private example (params : WordCodeParams) (κ : ℕ) (sk : List Bool)
    (hsk : sk.length ≠
      params.codim κ * params.codim κ + params.blockLen κ * params.blockLen κ +
        params.trapdoorLen κ) :
    niederreiterWordDecrypt params κ sk (List.replicate (params.codim κ) false) = none := by
  simp [niederreiterWordDecrypt, hsk]

-- `niederreiterWordDecrypt` rejects wrong-length `s` (preventing stride-confusion collisions)
-- even on exact-length `sk`.
private example (params : WordCodeParams) (κ : ℕ) (s : List Bool)
    (hs : s.length ≠ params.codim κ) :
    niederreiterWordDecrypt params κ
        (List.replicate
          (params.codim κ * params.codim κ + params.blockLen κ * params.blockLen κ +
            params.trapdoorLen κ) false)
        s = none := by
  simp [niederreiterWordDecrypt, hs]

-- `niederreiterWordDecrypt` rejects the all-zero syndrome on every emitted key pair whenever
-- `weight κ > 0` because the decoded all-zero error fails the exact Hamming weight check
-- `e.count true == weight κ`.
private example (params : WordCodeParams) (κ : ℕ) (pk sk : List Bool)
    (hkey : some (pk, sk) ∈ (ProbComp.eval (niederreiterWordKeyGen params κ)).support)
    (ht : 0 < params.weight κ) :
    niederreiterWordDecrypt params κ sk (List.replicate (params.codim κ) false) = none := by
  rcases mem_support_niederreiterWordKeyGen hkey with
    ⟨code, M, P, td, htd_len, _, hsyn_eq, _, hsk⟩
  obtain ⟨hsk_len, _, _, htd⟩ := unpack_sk_slices htd_len hsk
  simp only [niederreiterWordDecrypt, hsk_len, List.length_replicate, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, htd, wordHash_replicate_false]
  have h0 : List.replicate (params.codim κ) false =
      Cslib.BitString.zmodToBits (0 : Fin (params.codim κ) → ZMod 2) := by
    rw [← Cslib.BitString.bitsToZMod_replicate_false,
      Cslib.BitString.zmodToBits_bitsToZMod (List.length_replicate ..)]
  have hsyn0 : code.synDecode 0 = some 0 := by
    simpa using code.hsyn 0 (by simp)
  have hmap := hsyn_eq 0
  rw [hsyn0] at hmap
  rw [h0]
  cases hdec : params.synDecodeWord κ td
      (Cslib.BitString.zmodToBits (0 : Fin (params.codim κ) → ZMod 2)) with
  | none => rfl
  | some u =>
    rw [hdec, Option.map_some, Option.some.injEq] at hmap
    have hrow : listRow (params.blockLen κ) 0 u = List.replicate (params.blockLen κ) false := by
      rw [← Cslib.BitString.zmodToBits_bitsToZMod_eq_listRow, hmap,
        ← Cslib.BitString.bitsToZMod_replicate_false,
        Cslib.BitString.zmodToBits_bitsToZMod (List.length_replicate ..)]
    simp only [Option.bind_some, hrow, vecMatBits_replicate_false, List.count_replicate,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.ne_of_lt ht]

-- `mcElieceToNiederreiterWord` rejects wrong-length `G'bits` or `ybits` before invoking `wordHash`.
private example (params : WordCodeParams) (κ : ℕ)
    (A_N : ℕ → List Bool → List Bool → ProbComp (List Bool)) (G'bits ybits : List Bool)
    (hbad : G'bits.length ≠ params.dim κ * params.blockLen κ ∨ ybits.length ≠ params.blockLen κ) :
    ProbComp.eval (mcElieceToNiederreiterWord params A_N κ G'bits ybits) =
      PMF.pure (List.replicate (params.dim κ + 1) false) := by
  have hcond : ∀ b : Bool,
      (b && (G'bits.length == params.dim κ * params.blockLen κ) &&
        (ybits.length == params.blockLen κ)) = false := by
    intro b
    rcases hbad with hG | hy
    · simp [hG]
    · simp [hy]
  simp only [mcElieceToNiederreiterWord, hcond, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

-- `niederreiterToMcElieceWord` rejects wrong-length `H'bits` or `sbits`.
private example (params : WordCodeParams) (κ : ℕ)
    (A_M : ℕ → List Bool → List Bool → ProbComp (List Bool)) (H'bits sbits : List Bool)
    (hbad : H'bits.length ≠ params.codim κ * params.blockLen κ ∨ sbits.length ≠ params.codim κ) :
    ProbComp.eval (niederreiterToMcElieceWord params A_M κ H'bits sbits) =
      PMF.pure (List.replicate (params.blockLen κ + 1) false) := by
  have hcond : ∀ b : Bool,
      (b && (H'bits.length == params.codim κ * params.blockLen κ) &&
        (sbits.length == params.codim κ)) = false := by
    intro b
    rcases hbad with hH | hs
    · simp [hH]
    · simp [hs]
  simp only [niederreiterToMcElieceWord, hcond, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

end ValidationWitnesses

end Cslib.Crypto.Protocols.McEliece
