/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Family
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Security
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Probability.StatisticalDistance.L2Uniformity
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# IND-CPA of K-PKE with ideal coin expansion, from Module-LWE

`indCPA_kpkeIdealCoins_of_decisionModuleLWEWith` is IND-CPA of K-PKE with ideal coin expansion and
the matrix in the public key. Key generation and encryption draw their centered-binomial noise from
fair coins, where Kyber v3.02 and FIPS 203 expand a seed with `PRF`. The public key carries the
sampled matrix in place of the seed `ρ` from which Kyber's encryption re-derives it with `XOF`, and
the adversary has no `XOF` or `G` oracle. It is a step towards Kyber v3.02 ([AvanziEtAl2021],
§4.3.1, Theorem 1, p. 20), not that theorem, which assumes that `XOF` and `G` are random oracles
and whose bound has an `Adv^prf` term. The `PRF` hop is `indCPA_kpkePRF_of_decisionModuleLWEWith`
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity`), whose last step is this one and which
keeps the matrix in the public key; the random-oracle lift is open under
[#5293](https://github.com/cslib-community/cslib-frontier/issues/5293#issuecomment-6893099765).

For a K-PKE parameter family `P` computable in polynomial time from the unary security parameter,
the theorem shows that the word-level family `kpke P` is IND-CPA secure (`WordPKE.INDCPA`: every
uniform strict PPT chosen-message adversary has negligible advantage) whenever decision Module-LWE
(`DecisionModuleLWEWith`) holds for the two shapes of Kyber's proof, with the centered-binomial laws
`cbdLaw` (Kyber's `β_η`), from which K-PKE samples (`eval_sampleVecCBD`):

* the public-key shape `k × k` with secret and error `CBD_{η₁}`, the term `Adv^mlwe_{k,k,η₁}`, and
* the ciphertext shape `(k + 1) × k` with secret `CBD_{η₁}` and error `CBD_{η₂}`, the term
  `Adv^mlwer_{k+1,k,η₁,η₂,d_u}` without compression, which is decision Module-LWE with these laws
  ([AvanziEtAl2021], footnote 3, pp. 21–22).

These are the two terms of §4.4, eq. (6), p. 22, which replaces Theorem 1's
`2 · Adv^mlwe_{k+1,k,η}`; the `Adv^prf` term has no counterpart here.

## The proof

A word adversary `A` plays the two-stage experiment of `toExplicitCoinPKE (P κ)` as
`wordAdversary P A κ`, which encodes the public key and ciphertext and decodes the messages. The
word game and this experiment differ in key generation in two ways: the word family draws the
matrix within `k * k * n / 2 ^ κ` of uniform (`closeTo_keyGenWord_nonZero`), and replaces the
degenerate all-zero secret key by `unitSecret (P κ)`. The statistical distance from excluding the
zero secret is bounded by `√(2 · Adv(allZeroTargetDistinguisher P κ))` against the `k × k` key
Module-LWE assumption, where `allZeroTargetDistinguisher` is the uniform strict PPT distinguisher
checking whether the target vector is `0` (`isPPT_allZeroTargetDistinguisher`). The concrete bound
`cpaAdvantage_le` bounds the experiment by four Module-LWE advantages of the explicit reductions,
here as the families `keyReduction P A b` and `ciphertextReduction P A b` (`advantage_gameOn_le`).
Both families are uniform strict PPT whenever `A` is (`isPPT_keyReduction`,
`isPPT_ciphertextReduction`): their runs equal word programs that read the public key, the
challenge ciphertext and the encryption from the Module-LWE sample word with the natives of
`CslibFrontier.Crypto.Computational.SIS.MLKEM.Native` and
`CslibFrontier.Crypto.Computational.LWE.Module.Native`, and run `A`'s stages. The theorem applies
the two assumptions to these reductions and `allZeroTargetDistinguisher` through their certificates.

## Differences from Kyber v3.02 Theorem 1

Two differences make this a step and not Theorem 1:

* Key generation and encryption decode fair bits with `SamplePolyCBD`, where Kyber expands a
  32-byte seed with `PRF` (`σ` in key generation, the coins `r` in encryption). This idealizes the
  scheme's own coin expansion, so the bound has no `Adv^prf` term. The `PRF` hops, under
  `PseudorandomFunctionOver`, are in `indCPA_kpkePRF_of_decisionModuleLWEWith`.
* The public key carries the matrix `A`, which key generation draws coefficientwise by the bounded
  modular sampler within `k * k * n / 2 ^ κ` of uniform. In Kyber the public key is
  `Encode(t̂) ‖ ρ` with `(ρ, σ) := G(d)`, and encryption re-derives `A` as `XOF(ρ)` (Algorithms 4
  and 5, pp. 8–9). Theorem 1 assumes that `XOF` and `G` are random oracles, which the adversary may
  query, so a reduction in its model must answer the adversary's `XOF` queries at `ρ` with its
  Module-LWE matrix. Here neither the scheme nor the adversary has an `XOF` or `G` oracle
  (`WordPKE.INDCPA` quantifies over adversaries without oracles), so that step is not formalized.
  The proved distance compares matrix distributions only and does not relate the random-oracle
  game to this one. The random-oracle lift (the scheme with `ρ` in the public key and `XOF` and `G`
  oracles, with a lazily sampled, programmable simulator and its efficiency witness) is open under
  [#5293](https://github.com/cslib-community/cslib-frontier/issues/5293#issuecomment-6893099765).

The remaining differences restate Theorem 1 in this library's setting rather than weaken it:

* The ciphertext hop is decision Module-LWE on the uncompressed sample with secret `CBD_{η₁}` and
  error `CBD_{η₂}`, the Module-LWER problem of eq. (6) without compression; the reduction adds the
  message and compresses the ciphertext itself. This assumption implies eq. (6)'s
  `Adv^mlwer_{k+1,k,η₁,η₂,d_u}` term, since compressing a sample maps the Module-LWE games to the
  Module-LWER ones, and at `η₁ = η₂` it is Theorem 1's `Adv^mlwe_{k+1,k,η}` term.
* The statement is asymptotic over a parameter family, against uniform classical strict PPT
  adversaries; the source states concrete bounds at fixed parameter sets with adversaries of
  roughly the same running time. The assumptions are meaningful only when the parameters grow
  with `κ`: at a fixed FIPS 203 parameter set `DecisionModuleLWEWith` fails.
* Polynomials are in coefficient form, keys and ciphertexts are words of residue lists, and
  messages are words of exactly `n` bits.
* Key generation replaces the degenerate all-zero secret `s = 0` by `unitSecret (P κ)` via
  `nonZeroSecret` whenever `0 < k`, `0 < n`, `1 < q`, and `0 < η₁`; `advantage_gameOn_le`
  accounts for this via `allZeroTargetDistinguisher` under the same `k × k` Module-LWE
  assumption.

This is IND-CPA of K-PKE (Kyber.CPAPKE) with ideal coin expansion and the matrix in the public
key; it is not a statement about ML-KEM ([NISTFIPS203]) or its Fujisaki–Okamoto transform.

## Main definitions

* `Cslib.Crypto.MLKEM.cbdLaw`: the centered-binomial law `β_η^k` of the assumptions.
* `Cslib.Crypto.MLKEM.wordAdversary`: the two-stage adversary played by a word adversary.
* `Cslib.Crypto.MLKEM.keyReduction`, `Cslib.Crypto.MLKEM.ciphertextReduction`,
  `Cslib.Crypto.MLKEM.allZeroTargetDistinguisher`: the two hops and full-vector zero-target test as
  families of decision Module-LWE distinguishers.

## Main results

* `Cslib.Crypto.MLKEM.eval_sampleVecCBD`: K-PKE's vector sampler draws from `cbdLaw`.
* `Cslib.Crypto.MLKEM.isPPT_keyReduction`, `Cslib.Crypto.MLKEM.isPPT_ciphertextReduction`,
  `Cslib.Crypto.MLKEM.isPPT_allZeroTargetDistinguisher`: the reductions and full-vector zero-target
  distinguisher are uniform strict PPT.
* `Cslib.Crypto.MLKEM.advantage_gameOn_le`: the concrete bound at each `κ`.
* `Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`: IND-CPA of K-PKE with
  ideal coin expansion and the matrix in the public key from decision Module-LWE, a step towards
  Kyber v3.02 Theorem 1.

## References

* [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
  (version 3.02)*][AvanziEtAl2021], 4 August 2021, §4.3 (p. 19), §4.3.1 (Theorem 1, p. 20) and
  §4.4 (eq. (6) and footnote 3, pp. 21–22)
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203]
-/

public section

namespace Cslib.Crypto.MLKEM

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open scoped NNReal ENNReal Cslib.Crypto.Encryption

/-! ### Public keys and ciphertexts from Module-LWE sample words -/

section Samples

variable (P : Params)

/-- The public-key word read from the word of a `k × k` Module-LWE sample `(A, t)`: the public key
`(A, t)`. -/
private def keySamplePublicKey (sample : List Bool) : List Bool :=
  let s := ModuleLWE.sampleDecoder.decode sample
  encPublicKeyResidues
    (ModuleLWE.entryResidues P.k P.k P.n ((Decoder.list (Decoder.list Decoder.nat)).decode s.1),
      ModuleLWE.chunkResidues P.k P.n s.2)

/-- The public-key word read from the word of a `(k + 1) × k` Module-LWE sample `(M, w)`: the
public key `unextendPublicKeyMatrix M`, whose matrix is the transpose of rows `1, …, k` of `M` and
whose vector is row `0`. -/
private def extendedSamplePublicKey (sample : List Bool) : List Bool :=
  let s := ModuleLWE.sampleDecoder.decode sample
  let M := ModuleLWE.entryResidues (P.k + 1) P.k P.n
    ((Decoder.list (Decoder.list Decoder.nat)).decode s.1)
  encPublicKeyResidues ((List.range P.k).map fun i => (List.range P.k).map fun j =>
    (M.getD (j + 1) []).getD i [], M.getD 0 [])

/-- The ciphertext word that the ciphertext hop builds from the word of a `(k + 1) × k`
Module-LWE sample `(M, w)` and a message word `m`: the compression of
`unextendCiphertext w + (0, Decompress_1(m))`. -/
private def extendedSampleCiphertext (sample m : List Bool) : List Bool :=
  let w := ModuleLWE.chunkResidues (P.k + 1) P.n (ModuleLWE.sampleDecoder.decode sample).2
  encCiphertextResidues
    (((List.range P.k).map fun i => w.getD (i + 1) []).map (compressResidues P.q P.du),
      compressResidues P.q P.dv (addResidues P.q (w.getD 0 []) (messageResidues P.n P.q m)))

variable [NeZero P.q]

omit [NeZero P.q] in
private theorem keySamplePublicKey_encodeSample (pk : PublicKey P) :
    keySamplePublicKey P (ModuleLWE.encodeSample pk) = encodePublicKey pk := by
  simp only [keySamplePublicKey, ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc,
    ModuleLWE.entryResidues_encodeMatrix, ModuleLWE.chunkResidues_flattenPolyVec, encodePublicKey,
    matrixResidues]

omit [NeZero P.q] in
private theorem extendedSamplePublicKey_encodeSample
    (M : Matrix (Fin (P.k + 1)) (Fin P.k) (Fin P.n → ZMod P.q))
    (w : Fin (P.k + 1) → Fin P.n → ZMod P.q) :
    extendedSamplePublicKey P (ModuleLWE.encodeSample (M, w)) =
      encodePublicKey (unextendPublicKeyMatrix M) := by
  simp only [extendedSamplePublicKey, ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc,
    ModuleLWE.entryResidues_encodeMatrix, encodePublicKey, matrixResidues, unextendPublicKeyMatrix]
  congr 2
  · refine List.ext_getElem (by simp) fun i h₁ _ =>
      List.ext_getElem (by simp [polyVecResidues]) fun j h₃ _ => ?_
    simp [polyVecResidues, show i < P.k by simpa using h₁, show j < P.k by simpa using h₃]
  · simp [polyVecResidues]

private theorem extendedSampleCiphertext_encodeSample
    (M : Matrix (Fin (P.k + 1)) (Fin P.k) (Fin P.n → ZMod P.q))
    (w : Fin (P.k + 1) → Fin P.n → ZMod P.q) (m : List Bool) :
    extendedSampleCiphertext P (ModuleLWE.encodeSample (M, w)) m =
      encodeCiphertext (compressCiphertext P
        (unextendCiphertext w + (0, messagePoly P fun i => m.getD i false))) := by
  simp only [extendedSampleCiphertext, ModuleLWE.encodeSample, ModuleLWE.sampleDecoder.decode_enc,
    ModuleLWE.chunkResidues_flattenPolyVec, encodeCiphertext, compressCiphertext,
    unextendCiphertext]
  congr 2
  · refine List.ext_getElem (by simp [polyVecResidues]) fun i h₁ _ => ?_
    simp [polyVecResidues, show i < P.k by simpa using h₁, compressResidues_polyResidues]
  · rw [show (polyVecResidues w).getD 0 [] = polyResidues (w 0) by simp [polyVecResidues],
      messageResidues_eq, addResidues_polyResidues, compressResidues_polyResidues]
    simp

end Samples

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

attribute [local fun_prop]
  ComputableInPolyTime.entryResidues
  ComputableInPolyTime.chunkResidues
  ComputableInPolyTime.compressResidues
  ComputableInPolyTime.addResidues
  ComputableInPolyTime.messageResidues

end PolyTime

/-! ### The reductions -/

section Reductions

variable (P : ℕ → Params)

/-- The two-stage K-PKE adversary that a word-level IND-CPA adversary `A` plays at security
parameter `κ`. Its first stage runs `A.choose` on the word of the public key, reads the first `n`
bits of each chosen message (`false` beyond the end), and saves whether the pair is admissible for
`kpke P` beside `A`'s state. Its second stage runs `A.guess` on the word of the ciphertext if the
pair was admissible, and returns `false` otherwise, as `Encryption.gameOn` does. -/
noncomputable def wordAdversary (A : Encryption.WordAdversary) (κ : ℕ) :
    CpaAdversary (P κ) (Bool × List Bool) where
  choose pk := (fun choice : Encryption.ChoiceOut (List Bool) =>
      (⟨fun i => choice.msg₀.getD i false,
          fun i => choice.msg₁.getD i false⟩,
        ((kpke P).IsMessagePair κ (encodePublicKey pk) choice.msg₀
          choice.msg₁, choice.state))) <$>
    A.choose κ (encodePublicKey pk)
  guess state ct := if state.1 then A.guess κ state.2 (encodeCiphertext ct) else pure false

/-- **The public-key hop for the family**: at each `κ`, `mlweKeyReduction` at `P κ` for the
adversary `wordAdversary P A κ` and the challenge bit `b`. It is a `k × k` decision Module-LWE
distinguisher, uniform in `κ`. -/
noncomputable def keyReduction (A : Encryption.WordAdversary) (b : Bool) :
    ModuleLWE.Distinguisher (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) :=
  fun κ => mlweKeyReduction (P κ) (wordAdversary P A κ) b

/-- **The ciphertext hop for the family**: at each `κ`, `mlweReduction` at `P κ` for the adversary
`wordAdversary P A κ` and the challenge bit `b`. It is a `(k + 1) × k` decision Module-LWE
distinguisher, uniform in `κ`. -/
noncomputable def ciphertextReduction (A : Encryption.WordAdversary) (b : Bool) :
    ModuleLWE.Distinguisher (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) :=
  fun κ => mlweReduction (P κ) (wordAdversary P A κ) b

/-- Shared word-level reduction program for the public-key and ciphertext Module-LWE hops. -/
private noncomputable def mlweWordReduction (A : Encryption.WordAdversary) (b : Bool)
    (pkOf : Params → List Bool → List Bool)
    (ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool))
    (x : ℕ × List Bool) : ProbComp Bool := do
  let choice ← A.choose x.1 (pkOf (P x.1) x.2)
  if (kpke P).IsMessagePair x.1 (pkOf (P x.1) x.2) choice.msg₀ choice.msg₁ then do
    let ct ← ctOf x (if b then choice.msg₁ else choice.msg₀)
    A.guess x.1 choice.state ct
  else
    pure false

private theorem select_getD (m₀ m₁ : List Bool) (b : Bool) {n : ℕ} :
    (⟨fun i : Fin n => m₀.getD i false, fun i => m₁.getD i false⟩ : MessagePair _).select b =
      fun i : Fin n => (if b then m₁ else m₀).getD i false := by
  cases b <;> rfl

variable {P}

private theorem isPPT_mlweWordReduction [∀ κ, NeZero (P κ).q] {r : ℕ → ℕ}
    (hP : ComputableInPolyTime P encUnary encParams) {A : Encryption.WordAdversary} (hA : A.IsPPT)
    (b : Bool) (pkOf : Params → List Bool → List Bool)
    (hpk : ComputableInPolyTime (fun x : ℕ × List Bool => pkOf (P x.1) x.2)
      (encProd encUnary encBits) encBits)
    (ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool))
    (hct : IsPPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool => ctOf p.1 p.2))
    (D : ModuleLWE.Distinguisher r (fun κ => (P κ).k) (fun κ => (P κ).n) (fun κ => (P κ).q))
    (heval : ∀ κ M t,
      ProbComp.eval (D κ M t) =
        ProbComp.eval (mlweWordReduction P A b pkOf ctOf (κ, ModuleLWE.encodeSample (M, t)))) :
    D.IsPPT := by
  have hW : IsPPTOn (encProd encUnary encBits) encBool (mlweWordReduction P A b pkOf ctOf) := by
    have _ := hA.choose.on
    have _ := hA.guess
    cases b <;> realize_ppt [mlweWordReduction, WordPKE.IsMessagePair, kpke]
  exact (hW.preprocess (prepare := ModuleLWE.Input.words)
    (ComputableInPolyTime.of_eq fun _ => rfl)).congr
    fun x => (heval x.secParam x.matrix x.target).symm

attribute [local fun_prop] ComputableInPolyTime.encDetWord

/-- **The public-key hop is uniform strict PPT** when the parameters are computable in polynomial
time and `A` is uniform strict PPT. -/
theorem isPPT_keyReduction [∀ κ, NeZero (P κ).q] (hP : ComputableInPolyTime P encUnary encParams)
    {A : Encryption.WordAdversary} (hA : A.IsPPT) (b : Bool) :
    (keyReduction P A b).IsPPT := by
  let ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool) := fun x msg => do
    let coins ← BitString.sampleList (coinLength (P x.1))
    return encDetWord (P x.1) (keySamplePublicKey (P x.1) x.2) msg coins
  refine isPPT_mlweWordReduction hP hA b keySamplePublicKey
    (by realize_ppt [keySamplePublicKey])
    ctOf (by realize_ppt [ctOf, coinLength, keySamplePublicKey]) (keyReduction P A b) ?_
  intro κ M t
  simp only [keyReduction, mlweKeyReduction, mlweWordReduction, keySamplePublicKey_encodeSample,
    wordAdversary, pmf_norm]
  refine congrArg _ (funext fun choice => ?_)
  simp only [select_getD]
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey (M, t)) choice.msg₀ choice.msg₁ = true
  · have hm : (if b then choice.msg₁ else choice.msg₀).length = (P κ).n := by
      simp only [WordPKE.IsMessagePair, kpke, Bool.and_eq_true, beq_iff_eq] at hv
      cases b
      · exact hv.1
      · exact hv.2
    simpa only [hv, ite_true, ctOf, keySamplePublicKey_encodeSample, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def] using
      congrArg (fun μ => μ.bind fun ct => ProbComp.eval (A.guess κ choice.state ct))
        (eval_encDetWord_sampleList (P κ) (M, t) (if b then choice.msg₁ else choice.msg₀) hm).symm
  · simp only [hv, Bool.false_eq_true, ite_false, PMF.bind_const]

/-- **The ciphertext hop is uniform strict PPT** when the parameters are computable in polynomial
time and `A` is uniform strict PPT. -/
theorem isPPT_ciphertextReduction [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) {A : Encryption.WordAdversary}
    (hA : A.IsPPT) (b : Bool) : (ciphertextReduction P A b).IsPPT := by
  refine isPPT_mlweWordReduction hP hA b extendedSamplePublicKey
    (by realize_ppt [extendedSamplePublicKey])
    (fun x msg => pure (extendedSampleCiphertext (P x.1) x.2 msg))
    (by realize_ppt [extendedSampleCiphertext])
    (ciphertextReduction P A b) ?_
  intro κ M w
  simp only [ciphertextReduction, mlweReduction, mlweWordReduction,
    extendedSamplePublicKey_encodeSample, extendedSampleCiphertext_encodeSample, wordAdversary,
    pmf_norm]
  refine congrArg _ (funext fun choice => ?_)
  simp only [select_getD]
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

end Reductions

/-! ### Centered-binomial law and zero-secret distance bound -/

/-- The centered-binomial law `β_η^k` on vectors of `k` polynomials of `ℤ_q[X] / (X^n + 1)`: every
coefficient is an independent centered-binomial sample of width `η` ([NIST, Section 4.2.2,
Algorithm 8][NISTFIPS203]) reduced modulo `q`. Kyber v3.02 draws Module-LWE secrets and errors
from it ([AvanziEtAl2021], §4.3, p. 19). -/
noncomputable def cbdLaw (k n q η : ℕ) [NeZero q] : PMF (Fin k → Fin n → ZMod q) :=
  PMF.pi fun _ : Fin k => PMF.pi fun _ : Fin n =>
    (ProbComp.eval (ProbComp.sampleCenteredBinomial η)).map (Int.cast : ℤ → ZMod q)

/-- K-PKE's vector sampler `sampleVecCBD` draws from `cbdLaw`. -/
theorem eval_sampleVecCBD (k n q η : ℕ) [NeZero q] :
    ProbComp.eval (sampleVecCBD k n q η) = cbdLaw k n q η := by
  rw [sampleVecCBD, ProbComp.eval_replicateFin, cbdLaw]
  congr 1 with _ : 1
  simp_rw [← ProbComp.eval_map, ← ProbComp.eval_replicateFin,
    ProbComp.eval_replicateFin_map_coords, samplePolyCBD]
  simp [PMF.map]

/-- **The full-vector zero-target distinguisher**: outputs `true` if and only if the Module-LWE
target vector is identically zero. Used to bound the statistical distance from excluding the
all-zero secret key in `keyGenWord` directly from the `k × k` Module-LWE assumption. -/
def allZeroTargetDistinguisher (P : ℕ → Params) :
    ModuleLWE.Distinguisher (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) :=
  fun _ _ t => pure (decide (t = 0))

/-- **The full-vector zero-target distinguisher is uniform strict PPT.** -/
theorem isPPT_allZeroTargetDistinguisher (P : ℕ → Params) [∀ κ, NeZero (P κ).q] :
    (allZeroTargetDistinguisher P).IsPPT := by
  have hW : IsPPTOn (encProd encUnary encBits) encBool
      (fun x : ℕ × List Bool => pure ((ModuleLWE.sampleDecoder.decode x.2).2.all (· == 0))) := by
    realize_ppt
  refine (hW.preprocess (prepare := ModuleLWE.Input.words)
    (ComputableInPolyTime.of_eq fun _ => rfl)).congr fun x => ?_
  simp only [allZeroTargetDistinguisher, ProbComp.eval_pure]
  refine congrArg PMF.pure ?_
  rw [ModuleLWE.Input.words, ModuleLWE.encodeSample,
    ModuleLWE.sampleDecoder.decode_enc, Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  simp only [List.mem_ofFn, beq_iff_eq, funext_iff, Pi.zero_apply]
  constructor
  · intro h j i
    have hc := h _ ⟨finProdFinEquiv (j, i), rfl⟩
    simp only [flattenPolyVec, Function.comp_apply, Equiv.symm_apply_apply,
      Function.uncurry_apply_pair] at hc
    exact (ZMod.val_eq_zero _).mp hc
  · rintro h _ ⟨c, rfl⟩
    simp [flattenPolyVec, h]

section ZeroSecretBound

open scoped Cslib.Probability.PMF

private noncomputable def halfCbdLaw (k n q η : ℕ) [NeZero q] : PMF (Fin k → Fin n → ZMod q) :=
  PMF.pi fun _ : Fin k => PMF.pi fun _ : Fin n =>
    (BitString.uniformList η).map fun bits => ((bits.count true : ℕ) : ZMod q)

private noncomputable def diffLaw {G : Type} [AddCommGroup G] (ρ : PMF G) : PMF G :=
  ρ.bind fun x => ρ.map fun y => x - y

private theorem cbdLaw_eq_diffLaw (k n q η : ℕ) [NeZero q] :
    cbdLaw k n q η = diffLaw (halfCbdLaw k n q η) := by
  have h1 : (ProbComp.eval (ProbComp.sampleCenteredBinomial η)).map (Int.cast : ℤ → ZMod q) =
      diffLaw ((BitString.uniformList η).map fun b => ((b.count true : ℕ) : ZMod q)) := by
    rw [ProbComp.eval_sampleCenteredBinomial]
    simp [diffLaw, PMF.map, Int.cast_sub, Int.cast_natCast]
  simp_rw [cbdLaw, halfCbdLaw, h1, diffLaw, PMF.pi_bind, PMF.pi_map]
  rfl

private theorem diffLaw_apply_toReal {G : Type} [AddCommGroup G] [Fintype G]
    (ρ : PMF G) (w : G) :
    (diffLaw ρ w).toReal = ∑ x, (ρ x).toReal * (ρ (x - w)).toReal := by
  rw [diffLaw, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, PMF.map_apply, tsum_eq_single (x - w)]
  · simp
  · intro y hy
    exact ite_eq_right fun h => hy (by rw [h, sub_sub_cancel])

private theorem sq_two_mul_dist_cbdLaw_uniform_le (k n q η : ℕ) [NeZero q] :
    let G := Fin k → Fin n → ZMod q
    (2 * dist (cbdLaw k n q η) (PMF.uniformOfFintype G)) ^ 2 ≤
      (Fintype.card G : ℝ) * ((cbdLaw k n q η 0).toReal - (Fintype.card G : ℝ)⁻¹) := by
  intro G
  have hsum : ∑ g : G, (cbdLaw k n q η g).toReal = 1 := Probability.PMF.sum_toReal _
  have hpeak (z : G) : (cbdLaw k n q η z).toReal ≤ (cbdLaw k n q η 0).toReal := by
    let ν := halfCbdLaw k n q η
    have hshift : ∑ x, (ν (x - z)).toReal ^ 2 = ∑ x, (ν x).toReal ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight z) _ _ fun _ => rfl
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      two_mul_le_add_sq (ν x).toReal (ν (x - z)).toReal
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib, hshift] at hle
    rw [cbdLaw_eq_diffLaw, diffLaw_apply_toReal, diffLaw_apply_toReal]
    simp_rw [sub_zero, ← sq]
    linarith
  have h2d : 2 * dist (cbdLaw k n q η) (PMF.uniformOfFintype G) =
      ∑ g : G, |(cbdLaw k n q η g).toReal - 1 / (Fintype.card G : ℝ)| := by
    rw [Probability.PMF.dist_eq, mul_div_cancel₀ _ two_ne_zero]
    exact Finset.sum_congr rfl fun g _ => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hle : ∑ g : G, (cbdLaw k n q η g).toReal ^ 2 ≤ (cbdLaw k n q η 0).toReal :=
    (Finset.sum_le_sum (g := fun g => (cbdLaw k n q η 0).toReal * (cbdLaw k n q η g).toReal)
      fun g _ => by nlinarith [hpeak g, ENNReal.toReal_nonneg (a := cbdLaw k n q η g)]).trans_eq
      (by rw [← Finset.mul_sum, hsum, mul_one])
  rw [h2d, mul_sub, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact (sq_l1_sub_uniform_le _ hsum).trans (by nlinarith [Fintype.card_pos (α := G)])

private theorem zero_mass_mul_sub_le_advantage_allZeroTargetDistinguisher (P : ℕ → Params)
    (κ : ℕ) [NeZero (P κ).q] :
    let μ := cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁
    let u := (Fintype.card (Fin (P κ).k → Fin (P κ).n → ZMod (P κ).q) : ℝ)⁻¹
    (μ 0).toReal * ((μ 0).toReal - u) ≤
      (ModuleLWE.advantage μ μ (allZeroTargetDistinguisher P κ) : ℝ) := by
  intro μ u
  let G := Fin (P κ).k → Fin (P κ).n → ZMod (P κ).q
  let M := Matrix (Fin (P κ).k) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q)
  let f (s : G) : Game :=
    μ.bind fun e => ProbComp.eval (ModuleLWE.realExperiment s e (allZeroTargetDistinguisher P κ))
  have hdec (σ : PMF G) : (σ.map fun t => decide (t = 0)) true = σ 0 := by
    simp [PMF.map_apply]
  have hreal_ge (s : G) : u ≤ (f s true).toReal := by
    let ν := halfCbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁
    let ρ : PMF G := (PMF.uniformOfFintype M).bind fun A => ν.map fun x => moduleSISMap A s + x
    have htarget : (PMF.uniformOfFintype M).bind (fun A => μ.map (moduleSISMap A s + ·)) =
        diffLaw ρ := by
      have hU : PMF.uniformOfFintype M = diffLaw (PMF.uniformOfFintype M) := by
        rw [diffLaw]
        drop_uniform ← with A
        relabel_uniform (Equiv.subLeft A)
      rw [hU, show μ = diffLaw ν from cbdLaw_eq_diffLaw ..]
      simp only [diffLaw, ρ, pmf_norm]
      pmf_swap with A x B y
      congr 1
      funext i j
      simp only [G, M, Pi.add_apply, Pi.sub_apply, moduleSISMap, Matrix.sub_apply, Finset.sum_apply,
        negacyclicMul_comm _ (s _), negacyclicMul_sub, Finset.sum_sub_distrib]
      ring
    rw [show f s = (diffLaw ρ).map fun t => decide (t = 0) by
        rw [← htarget, PMF.map_bind]
        simp only [f, ModuleLWE.eval_realExperiment, allZeroTargetDistinguisher, ProbComp.eval_pure,
          ModuleLWE.sample, PMF.map_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _, hdec, diffLaw_apply_toReal]
    simp_rw [sub_zero, ← sq]
    linarith [sum_sq_sub_inv_card (fun x => (ρ x).toReal) (Probability.PMF.sum_toReal ρ),
      Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
        sq_nonneg ((ρ x).toReal - 1 / Fintype.card G), one_div (Fintype.card G : ℝ)]
  have hreal_zero : (f 0 true).toReal = (μ 0).toReal := by
    rw [show f 0 = μ.map fun t => decide (t = 0) by
      simp [f, allZeroTargetDistinguisher, ModuleLWE.sample, PMF.map, Function.comp_def], hdec]
  have hrand : (ModuleLWE.randomGame (allZeroTargetDistinguisher P κ) true).toReal = u := by
    rw [show ModuleLWE.randomGame (allZeroTargetDistinguisher P κ) =
        (PMF.uniformOfFintype G).map fun t => decide (t = 0) by
      simp [ModuleLWE.randomGame, allZeroTargetDistinguisher, PMF.map, Function.comp_def, G],
      hdec, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ModuleLWE.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hrand, ModuleLWE.realGame]
  simp_rw [PMF.monad_bind_eq_bind]
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine le_trans ?_ (le_abs_self _)
  have hsum : (∑ s : G, (μ s).toReal * (f s true).toReal) - u =
      ∑ s : G, (μ s).toReal * ((f s true).toReal - u) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul]
  simpa only [ENNReal.toReal_mul, hreal_zero, f] using
    (Finset.single_le_sum (f := fun s : G => (μ s).toReal * ((f s true).toReal - u))
      (fun s _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hreal_ge s)))
      (Finset.mem_univ (0 : G))).trans_eq hsum.symm

private theorem closeTo_shift_le_min_one_two_mul_dist {G : Type} [AddCommGroup G] [Fintype G]
    (μ : PMF G) (v : G) :
    CloseTo μ (μ.map (v + ·)) (ENNReal.ofReal (min 1 (2 * dist μ (PMF.uniformOfFintype G)))) := by
  rcases le_total 1 (2 * dist μ (PMF.uniformOfFintype G)) with h1 | h1
  · rw [min_eq_left h1, ENNReal.ofReal_one]
    exact closeTo_iff_tsum_tsub_le.2 <| (tsum_le_tsum fun _ => tsub_le_self).trans_eq μ.tsum_coe
  · rw [min_eq_right h1, two_mul, ENNReal.ofReal_add dist_nonneg dist_nonneg]
    have hU : CloseTo μ (PMF.uniformOfFintype G) _ := closeTo_of_dist_le_ofReal le_rfl
    have hshift := hU.map (Equiv.addLeft v)
    rw [PMF.uniformOfFintype_map_equiv] at hshift
    exact hU.trans hshift.symm

private theorem closeTo_keyGen_nonZero_le_sqrt_allZeroTarget (P : ℕ → Params) (κ : ℕ)
    [NeZero (P κ).q] :
    CloseTo
      ((ProbComp.eval (keyGen (P κ))).map fun keys => encodePublicKey (P := P κ) keys.1)
      ((PMF.uniformOfFintype (Matrix (Fin (P κ).k) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q))).bind
        fun A => (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁)).bind fun s =>
          (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁)).map fun e =>
            encodePublicKey (P := P κ) (moduleLWEKeyGen A (nonZeroSecret (P κ) s) e))
      (NNReal.sqrt (2 * ModuleLWE.advantage
        (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
        (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
        (allZeroTargetDistinguisher P κ))) := by
  let μ := cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁
  let G := Fin (P κ).k → Fin (P κ).n → ZMod (P κ).q
  let d := dist μ (PMF.uniformOfFintype G)
  have hmin0 : 0 ≤ min 1 (2 * d) := le_min zero_le_one (by positivity)
  have hΔ_sq : ((μ 0).toReal * min 1 (2 * d)) ^ 2 ≤
      2 * (ModuleLWE.advantage μ μ (allZeroTargetDistinguisher P κ) : ℝ) := by
    have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have h2d := sq_two_mul_dist_cbdLaw_uniform_le (P κ).k (P κ).n (P κ).q (P κ).η₁
    have hadv := zero_mass_mul_sub_le_advantage_allZeroTargetDistinguisher P κ
    dsimp only at h2d hadv
    have hpu : 0 ≤ (μ 0).toReal - (Fintype.card G : ℝ)⁻¹ := by nlinarith [sq_nonneg (2 * d)]
    by_cases hcase : 2 * (Fintype.card G : ℝ)⁻¹ ≤ (μ 0).toReal
    · nlinarith [mul_pow (μ 0).toReal (min 1 (2 * d)) 2, ENNReal.toReal_nonneg (a := μ 0),
        pow_le_pow_left₀ hmin0 (min_le_left 1 (2 * d)) 2]
    · have hpG : (μ 0).toReal * (Fintype.card G : ℝ) ≤ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 * (Fintype.card G : ℝ)⁻¹ - (μ 0).toReal by linarith)
          hG.le, mul_inv_cancel₀ hG.ne']
      nlinarith [mul_pow (μ 0).toReal (min 1 (2 * d)) 2,
        pow_le_pow_left₀ hmin0 (min_le_right 1 (2 * d)) 2,
        mul_nonneg (ENNReal.toReal_nonneg (a := μ 0)) hpu]
  rw [eval_sampleVecCBD]
  refine CloseTo.mono (ε := μ 0 * ENNReal.ofReal (min 1 (2 * d))) ?_ ?_
  · simp only [keyGen, ProbComp.eval_uniform, PMF.map, pmf_norm, eval_sampleVecCBD]
    refine CloseTo.bind_right _ fun A _ =>
      (CloseTo.bind_right_tsum μ
        (err := fun s => if s = 0 then ENNReal.ofReal (min 1 (2 * d)) else 0)
        fun s _ => ?_).mono (by simp [mul_ite])
    by_cases hs : s = 0
    · subst hs
      simpa only [↓reduceIte, moduleLWEKeyGen, moduleSISMap_zero, zero_add, PMF.map_comp,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind] using
        (closeTo_shift_le_min_one_two_mul_dist μ (moduleSISMap A (nonZeroSecret (P κ) 0))).map
          (fun t => encodePublicKey (P := P κ) (A, t))
    · simp [hs, nonZeroSecret, CloseTo.refl]
  · rw [← ENNReal.ofReal_toReal (μ.apply_ne_top 0),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal <| (sq_le_sq₀ (mul_nonneg ENNReal.toReal_nonneg hmin0)
      (NNReal.coe_nonneg _)).mp (hΔ_sq.trans_eq (by exact_mod_cast (NNReal.sq_sqrt _).symm))

end ZeroSecretBound

/-! ### From the word game to the two-stage experiment -/

section Bridge

variable (P : ℕ → Params) [∀ κ, NeZero (P κ).q]

/-- The common continuation of the word-level IND-CPA game of `kpke P` and of the two-stage
experiment of `toExplicitCoinPKE (P κ)`, after the public-key word. -/
private noncomputable def afterKey (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ)
    (pk : List Bool) : Game :=
  (ProbComp.eval (A.choose κ pk)).bind fun choice =>
    if (kpke P).IsMessagePair κ pk choice.msg₀ choice.msg₁ then
      (ProbComp.eval ((kpke P).encrypt κ pk
        (if b then choice.msg₁ else choice.msg₀))).bind
        fun ct => ProbComp.eval (A.guess κ choice.state ct)
    else
      PMF.pure false

omit [∀ κ, NeZero (P κ).q] in
private theorem eval_gameOn_eq (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval
      (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen (kpke P).encrypt A b κ) =
      ((ProbComp.eval ((kpke P).keyGen κ)).map Prod.fst).bind (afterKey P A b κ) :=
  Encryption.eval_gameOn ..

private theorem eval_cpaExperiment_eq (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval ((toExplicitCoinPKE (P κ)).toPKE.cpaExperiment (fun _ _ _ => true)
      (wordAdversary P A κ) b) =
      ((ProbComp.eval (keyGen (P κ))).map fun keys => encodePublicKey (P := P κ) keys.1).bind
        (afterKey P A b κ) := by
  rw [PKE.eval_cpaExperiment, Game.withSetup, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun keys => ?_)
  simp only [Function.comp_apply, eval_lrExperiment, ite_true, afterKey, wordAdversary,
    ProbComp.eval_map, PMF.bind_map]
  refine congrArg _ (funext fun choice => ?_)
  simp only [Function.comp_apply, select_getD]
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey keys.1) choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    simp only [WordPKE.encrypt, kpke,
      eval_encDetWord_sampleList (P κ) keys.1 (if b then choice.msg₁ else choice.msg₀)
        (by cases b <;> simp_all [WordPKE.IsMessagePair, kpke]),
      ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, toExplicitCoinPKE, pmf_norm]
  · simp only [hv, Bool.false_eq_true, ite_false, PMF.bind_const, ProbComp.eval_pure]

/-- **The word game is the two-stage experiment up to the matrix sampler and zero-secret
exclusion.** At each `κ` and challenge bit, the word-level IND-CPA game of `kpke P` against `A`
and the two-stage experiment of `toExplicitCoinPKE (P κ)` against `wordAdversary P A κ` differ by
at most `k * k * n / 2 ^ κ + √(2 * Adv(allZeroTargetDistinguisher P κ))`. -/
private theorem advantage_gameOn_cpaExperiment_le (A : Encryption.WordAdversary) (b : Bool)
    (κ : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen (kpke P).encrypt
          A b κ))
        (ProbComp.eval ((toExplicitCoinPKE (P κ)).toPKE.cpaExperiment (fun _ _ _ => true)
          (wordAdversary P A κ) b)) ≤
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
        NNReal.sqrt (2 * ModuleLWE.advantage
          (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
          (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
          (allZeroTargetDistinguisher P κ)) := by
  rw [eval_gameOn_eq, eval_cpaExperiment_eq]
  dsimp only [kpke]
  game_trans using [Game.advantage_bind_le_of_closeTo (closeTo_keyGenWord_nonZero (P κ) κ)
      (afterKey P A b κ),
    Game.advantage_bind_le_of_closeTo (closeTo_keyGen_nonZero_le_sqrt_allZeroTarget P κ)
      (afterKey P A b κ)]

/-- **Concrete IND-CPA bound for the word family**, a step of
`indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`: at each `κ`, the advantage of `A` in the
word-level IND-CPA game of `kpke P` is at most the four Module-LWE advantages of the explicit
reductions `keyReduction P A b` and `ciphertextReduction P A b`, plus twice the matrix-sampler
distance `k * k * n / 2 ^ κ` and twice the zero-secret exclusion term
`√(2 * Adv(allZeroTargetDistinguisher P κ))`. -/
theorem advantage_gameOn_le (A : Encryption.WordAdversary) (κ : ℕ) :
    Encryption.advantage
        (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen (kpke P).encrypt A) κ ≤
      (((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
          NNReal.sqrt (2 * ModuleLWE.advantage
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (allZeroTargetDistinguisher P κ))) +
        ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (keyReduction P A false κ) +
          ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
            (ciphertextReduction P A false κ)) +
        (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (keyReduction P A true κ) +
          ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
            (ciphertextReduction P A true κ))) +
        (((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
          NNReal.sqrt (2 * ModuleLWE.advantage
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (allZeroTargetDistinguisher P κ))) := by
  game_trans using [advantage_gameOn_cpaExperiment_le P A false κ,
    show Game.advantage _ _ ≤ _ from cpaAdvantage_le (P κ) (wordAdversary P A κ),
    advantage_gameOn_cpaExperiment_le P A true κ]
  exact le_rfl

end Bridge

/-! ### IND-CPA with ideal coin expansion -/

/-- **IND-CPA of K-PKE with ideal coin expansion and the matrix in the public key** (fair coins in
place of `PRF`; no `XOF` or `G` oracles), a step towards Kyber v3.02 Theorem 1 ([AvanziEtAl2021],
§4.3.1, p. 20) and not that theorem, which assumes that `XOF` and `G` are random oracles and whose
bound has an `Adv^prf` term. The `PRF` hop is `indCPA_kpkePRF_of_decisionModuleLWEWith`, which
applies this one to its last game and keeps the matrix in the public key; the random-oracle lift is
open under
[#5293](https://github.com/cslib-community/cslib-frontier/issues/5293#issuecomment-6893099765).

Let `P` be a K-PKE parameter family computable in polynomial time from the unary security
parameter. If decision Module-LWE is hard for the `k × k` key shape with secrets and errors from
`cbdLaw` of width `η₁` (`hkey`) and for the `(k + 1) × k` ciphertext shape with secrets of width
`η₁` and errors of width `η₂` (`hct`), then the word-level family `kpke P`, whose key generation
and encryption draw their noise from fair coins, is IND-CPA secure (`WordPKE.INDCPA`): every
uniform strict PPT adversary has negligible advantage.

The two assumptions are the terms of §4.4, eq. (6), p. 22. Besides the coins, the public key
carries the matrix, which the word family samples within a proved negligible distance
`k * k * n / 2 ^ κ` of uniform, in place of the seed `ρ` from which Kyber re-derives it with `XOF`.
The adversary has no `XOF` or `G` oracle, so the step of Theorem 1's random-oracle model that
answers its `XOF` queries at `ρ` with the Module-LWE matrix is not formalized. The ciphertext hop
is uncompressed. The module documentation lists all the differences. -/
theorem indCPA_kpkeIdealCoins_of_decisionModuleLWEWith {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂)) :
    (kpke P).INDCPA := by
  intro A hA
  simp only [← eval_sampleVecCBD] at hkey hct
  have hkBit (b : Bool) := hkey _ (isPPT_keyReduction hP hA b)
  have hcBit (b : Bool) := hct _ (isPPT_ciphertextReduction hP hA b)
  have hz := hkey _ (isPPT_allZeroTargetDistinguisher P)
  have hk : ComputableInPolyTime (fun κ => (P κ).k) encUnary encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary := by fun_prop
  negligible [ModuleLWE.advantage] using advantage_gameOn_le P A

end Cslib.Crypto.MLKEM
