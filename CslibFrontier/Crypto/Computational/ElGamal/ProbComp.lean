/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ElGamal Key Generation, KEM Encapsulation, and `Encryption.INDCPAOn` Bridges

This module defines uniform strict-PPT (`IsPPTOn`) key generation, encapsulation, decapsulation,
and encryption for multiplicative ElGamal and Hashed ElGamal ([BonehShoup2023], Section 10.5.2,
pp. 413-414, Definition 10.9 and `P(\lambda)` on p. 413; Section 11.5, pp. 445-451, `E_EG` and
Remark 11.1 on pp. 445-446; Section 11.5.2, pp. 448-451, Attack Game 11.3, Definition 11.5, and
Theorem 11.5; Exercise 11.5(a), p. 459; and Exercise 11.9, pp. 460-461) using
`PrimeOrderGroupFamily.sampleNonzeroExp`, and connects the PMF-level ElGamal games
in `CslibFrontier/Crypto/Computational/ElGamal.lean` directly to `Encryption.KEMINDCPA`,
`Encryption.INDCPAOf`, `Encryption.INDCPAOn`, and `Encryption.INDCPA`.

* **Paraphrase of [BonehShoup2023], Section 11.5 (pp. 445-451; `E_EG` and Remark 11.1 on
  pp. 445-446):** key generation samples a secret exponent `\alpha` and outputs `(pk = \alpha * g,
  sk = \alpha)`; in the `\mathcal{E}'_{\mathrm{EG}}` variant of Remark 11.1,
  encapsulation/encryption samples an ephemeral exponent `\beta`, sets `v = \beta * g` and
  `w = \beta * u`, derives the symmetric key `k = H(w)`, and encrypts `m` under `k`;
  decapsulation/decryption computes `w = \alpha * v`, recovers `k = H(w)`, and decrypts `c` under
  `k`. Theorem 11.5 (pp. 449-451) is stated for `E_EG`, which derives `k = H(v, w)`; Remark 11.1
  states that the security results of the chapter hold for `\mathcal{E}'_{\mathrm{EG}}` as well, so
  the theorems here are Theorem 11.5 for `\mathcal{E}'_{\mathrm{EG}}`. The group description is a
  deterministic schedule `d : ℕ → F.Desc` of the security parameter: the system parameterization
  `P(\lambda)` of Section 10.5.2 (pp. 413-414; Definition 10.9 and `P(\lambda)` on p. 413) taken
  deterministic.
* **Hardening (nonzero exponents and public-key validation):** unlike the idealized uniform draws
  from `Z_q` in [BonehShoup2023], `elGamalKeyGenProb` draws `a ← F.sampleNonzeroExp n (d n)` in
  `{1, ..., F.order (d n) - 1}` (excluding zero secret keys and identity public keys), and both
  `hashedElGamalEncapsProb` and `elGamalEncryptProb` validate canonical `encProd F.encDesc encBits`
  framing, subgroup membership (`isElem`), and non-identity (`u ≠ F.encode (d n) 0`) via
  `isWellFormedElGamalPublicKey` before sampling `b ← F.sampleNonzeroExp n (d n)`, failing closed
  to `pure ([], [])` or `pure []` on invalid public keys.
* **Paraphrase of [BonehShoup2023], Exercise 11.5(a) (p. 459) and Exercise 11.9 (pp. 460-461):**
  multiplicative ElGamal encrypts a group element `m ∈ G` as `(\beta * g, \beta * u + m)`
  and is IND-CPA secure under DDH; composing a semantically secure KEM with a one-time
  semantically secure symmetric cipher yields a semantically secure public-key encryption scheme.
  That the Hashed ElGamal KEM is semantically secure under DDH and `SecureKDF` is Games 0-2 of the
  proof of Theorem 11.5. The KDF output key space is uniform `keyLen n`-bit words; replacing the
  two `sampleNonzeroExp` draws by uniform `Z_q` adds `2 * (F.order (d n))⁻¹ + 2 / 2 ^ n` per world
  (`4 * (F.order (d n))⁻¹ + 4 / 2 ^ n` across both worlds).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.isWellFormedElGamalPublicKey`: canonical framing, subgroup
  membership (`isElem`), and non-identity public-key validator.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalKeyGenProb`: uniform strict-PPT nonzero-exponent
  ElGamal key generation.
* `Cslib.Crypto.PrimeOrderGroupFamily.hashedElGamalEncapsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.hashedElGamalDecaps`: uniform strict-PPT public-key-validated
  nonzero-ephemeral Hashed ElGamal KEM encapsulation and deterministic polynomial-time
  decapsulation.
* `Cslib.Crypto.PrimeOrderGroupFamily.kemToKDFDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kemToDDHDistinguisher`: typed KDF and DDH reductions from a
  KEM distinguisher; the DDH reduction derives the key from the candidate shared element and runs
  the KDF reduction (`kdfToDDHDistinguisher`).
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecryptDet`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalProbExplicitCoinPKE`: uniform strict-PPT
  public-key-validated nonzero-ephemeral multiplicative ElGamal encryption, deterministic
  polynomial-time decryption, and the typed fair-coin `ExplicitCoinPKE` they realize on encoded
  group elements.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isWellFormedElGamalPublicKey_eq_true_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isWellFormedElGamalPublicKey_elGamalKeyGenProb`:
  exact public-key validation characterization and honest-key soundness.
* `Cslib.Crypto.PrimeOrderGroupFamily.hashedElGamalDecaps_hashedElGamalEncapsProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecryptDet_elGamalEncryptProb`: support-level
  decapsulation and decryption correctness.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_kemGame_hashedElGamalEncapsProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.kemINDCPA_hashedElGamalEncapsProb`: quantitative KEM
  advantage bound and `Encryption.KEMINDCPA` security of the `\mathcal{E}'_{\mathrm{EG}}` KEM under
  `DDH` and `SecureKDF`, the key-encapsulation step of Theorem 11.5.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOf_hybrid_hashedElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_hybrid_hashedElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.wordINDCPA_hybrid_hashedElGamal`: Theorem 11.5 for the
  `\mathcal{E}'_{\mathrm{EG}}` variant of Remark 11.1, over a deterministic polynomial-time group
  schedule, via `Encryption.INDCPAOf`, `Encryption.INDCPAOn`, and `Encryption.WordINDCPA` for any
  one-time semantically secure symmetric cipher (`Encryption.DEMOneTimeKeyINDCPAOf` /
  `Encryption.DEMOneTimeKeyINDCPAOn` / `Encryption.DEMOneTimeKeyWordINDCPA`).
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_elGamalBitEncryptProb`: multiplicative and bit
  ElGamal satisfy `Encryption.INDCPAOn` and `Encryption.INDCPA` under `DDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5.2 (pp. 413-414; Definition 10.9 and `P(\lambda)` on
  p. 413), Section 11.5 (pp. 445-451; `E_EG` and Remark 11.1 on pp. 445-446), Section 11.5.2
  (pp. 448-451; Attack Game 11.3, Definition 11.5, and Theorem 11.5), Exercise 11.5(a) (p. 459),
  and Exercise 11.9 (pp. 460-461).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Encryption Game
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-- Canonical public-key validator for ElGamal over group `d` using subgroup-membership predicate
`isElem`: checks canonical `encProd F.encDesc encBits` framing under `d`, subgroup membership
`isElem (d, u)`, and non-identity `u ≠ F.encode d 0`. -/
def isWellFormedElGamalPublicKey (isElem : F.Desc × List Bool → Bool) (d : F.Desc)
    (pk : List Bool) : Bool :=
  let u := dropDelimited pk
  (encProd F.encDesc encBits (d, u) == pk) && isElem (d, u) && (u != F.encode d 0)

private theorem computableInPolyTime_isWellFormedElGamalPublicKey
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool => F.isWellFormedElGamalPublicKey isElem p.1 p.2)
      (encProd F.encDesc encBits) encBool := by
  have _ : ComputableInPolyTime (fun p : F.Desc × List Bool => F.encode p.1 0)
      (encProd F.encDesc encBits) encBits :=
    computableInPolyTime_encode_zero (by realize_ppt)
  have hframe : ComputableInPolyTime
      (fun p : F.Desc × List Bool => encProd F.encDesc encBits (p.1, dropDelimited p.2) == p.2)
      (encProd F.encDesc encBits) encBool :=
    (ComputableInPolyTime.encoding_comp (by realize_ppt)).beq (by realize_ppt)
  have hrest : ComputableInPolyTime
      (fun p : F.Desc × List Bool =>
        isElem (p.1, dropDelimited p.2) && (dropDelimited p.2 != F.encode p.1 0))
      (encProd F.encDesc encBits) encBool := by
    realize_ppt
  exact (hframe.bool_and' hrest).of_enc_eq fun p => congrArg encBool (by
    simp only [isWellFormedElGamalPublicKey, Bool.and_assoc])

private theorem isPPTOn_ite_const {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {cond : α → Bool} {body : α → ProbComp β} {fallback : β}
    (hcond : ComputableInPolyTime cond encIn encBool)
    (hbody : IsPPTOn encIn encOut body) :
    IsPPTOn encIn encOut (fun x => if cond x then body x else pure fallback) :=
  IsPPTOn.ite (condition := fun x => cond x = true)
    (hcond.of_enc_eq fun _ => congrArg encBool Bool.decide_eq_true.symm)
    hbody (ComputableInPolyTime.const (encIn := encIn) (encOut := encOut) fallback).isPPTOn

/-- Exact characterization of `isWellFormedElGamalPublicKey`: when `isElem` decides canonical group
encodings, `pk` is well-formed iff it canonically encodes a non-identity group element `u ≠ 0`
over `d`. -/
theorem isWellFormedElGamalPublicKey_eq_true_iff
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (pk : List Bool) :
    F.isWellFormedElGamalPublicKey isElem d pk = true ↔
      ∃ u : F.Carrier d, u ≠ 0 ∧ pk = encProd F.encDesc encBits (d, F.encode d u) := by
  constructor
  · intro hp
    dsimp only [isWellFormedElGamalPublicKey] at hp
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hmem, Set.mem_range] at hp
    obtain ⟨⟨hpk, ⟨u, hu⟩⟩, hu0⟩ := hp
    refine ⟨u, fun h0 => hu0 (hu ▸ congrArg (F.encode d) h0), ?_⟩
    rw [← hpk, ← hu]
  · rintro ⟨u, hu0, rfl⟩
    simp only [isWellFormedElGamalPublicKey, dropDelimited_encProd_encBits, beq_self_eq_true,
      (hmem d _).mpr ⟨_, rfl⟩, Bool.and_eq_true, bne_iff_ne, (F.encode_injective d).ne_iff,
      true_and]
    exact hu0

/-- Probabilistic polynomial-time ElGamal key generation for a group description family
`d : ℕ → F.Desc` ([BonehShoup2023], Section 11.5, pp. 445-451, and Exercise 11.5, p. 459): sample
a nonzero secret exponent `a ← sampleNonzeroExp n (d n)` in `{1, ..., F.order (d n) - 1}` and
output `(encProd F.encDesc encBits (d n, encode (a • g)), encNat a)`. -/
noncomputable def elGamalKeyGenProb (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let a ← F.sampleNonzeroExp n (d n)
  return (encProd F.encDesc encBits (d n, F.encodeElGamalPublicKey (d n, a)), encNat a)

/-- `elGamalKeyGenProb` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_elGamalKeyGenProb {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (F.elGamalKeyGenProb d) := by
  realize_ppt [elGamalKeyGenProb, encodeElGamalPublicKey]

/-- Every key pair in the support of `elGamalKeyGenProb d n` has a canonical non-identity public
key passing `isWellFormedElGamalPublicKey`. -/
theorem isWellFormedElGamalPublicKey_elGamalKeyGenProb
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support) :
    F.isWellFormedElGamalPublicKey isElem (d n) keys.1 = true := by
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, ha, rfl⟩
  refine (F.isWellFormedElGamalPublicKey_eq_true_iff hmem (d n) _).mpr
    ⟨(a : ZMod (F.order (d n))) • F.generator (d n), fun h0 => ?_, ?_⟩
  · exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha
      ((smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp h0)
  · simp only [encodeElGamalPublicKey_eq_encode]

/-- Probabilistic polynomial-time Hashed ElGamal KEM encapsulation for a group description family
`d : ℕ → F.Desc` ([BonehShoup2023], Section 11.5, pp. 445-451, `E_EG` and Remark 11.1 on
pp. 445-446, and Exercise 11.9, pp. 460-461): validate canonical framing, subgroup membership
`isElem`, and non-identity on `pk` via `isWellFormedElGamalPublicKey`, sample a nonzero ephemeral
`b ← sampleNonzeroExp n (d n)`, unpack `u = dropDelimited pk`, and output
`(H (d n, encode (b • u)), encode (b • g))`, failing closed to `pure ([], [])` on invalid public
keys. -/
noncomputable def hashedElGamalEncapsProb (isElem : F.Desc × List Bool → Bool)
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (n : ℕ) (pk : List Bool) :
    ProbComp (List Bool × List Bool) :=
  if F.isWellFormedElGamalPublicKey isElem (d n) pk then do
    let b ← F.sampleNonzeroExp n (d n)
    let u := dropDelimited pk
    return (H (d n, F.smul (d n, b, u)),
      F.smul (d n, b, F.encode (d n) (F.generator (d n))))
  else
    pure ([], [])

/-- `hashedElGamalEncapsProb` is uniformly strict PPT whenever `isElem`, `H`, and `d` are
computable in polynomial time. -/
theorem isPPTOn_hashedElGamalEncapsProb {isElem : F.Desc × List Bool → Bool}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => F.hashedElGamalEncapsProb isElem H d p.1 p.2) := by
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool => F.isWellFormedElGamalPublicKey isElem (d p.1) p.2)
      (encProd encUnary encBits) encBool :=
    (F.computableInPolyTime_isWellFormedElGamalPublicKey hisElem).comp
      ((hd.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact isPPTOn_ite_const hcond (by realize_ppt)

/-- Deterministic polynomial-time Hashed ElGamal KEM decapsulation ([BonehShoup2023], Section 11.5,
pp. 445-451, `E_EG` and Remark 11.1 on pp. 445-446): given secret key `sk = encNat a` and KEM
ciphertext `ctKem = encode (b • g)`, recover `H (d n, encode (a • v))`. -/
def hashedElGamalDecaps (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (sk ctKem : List Bool) : List Bool :=
  H (d n, F.smul (d n, ofBits sk, ctKem))

/-- `hashedElGamalDecaps` is computable in polynomial time whenever `H` and `d` are. -/
theorem computableInPolyTime_hashedElGamalDecaps {H : F.Desc × List Bool → List Bool}
    {d : ℕ → F.Desc}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => F.hashedElGamalDecaps H d n sk ct)
      (encKeyedInput encBits) encBits := by
  realize_ppt [hashedElGamalDecaps]

/-- **Hashed ElGamal KEM decapsulation correctness**: for any `n : ℕ`, any `(pk, sk)` in the
support of `elGamalKeyGenProb d n`, and any `(k, ctKem)` in the support of
`hashedElGamalEncapsProb isElem H d n pk`, `hashedElGamalDecaps H d n sk ctKem = k`. -/
theorem hashedElGamalDecaps_hashedElGamalEncapsProb {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {encapsulated : List Bool × List Bool}
    (hencaps : encapsulated ∈
      (ProbComp.eval (F.hashedElGamalEncapsProb isElem H d n keys.1)).support) :
    F.hashedElGamalDecaps H d n keys.2 encapsulated.2 = encapsulated.1 := by
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  simp only [hashedElGamalEncapsProb, hpk, ↓reduceIte] at hencaps
  supp_cases hencaps with ⟨b, _, rfl⟩
  simp only [hashedElGamalDecaps, ofBits_encNat, dropDelimited_encProd_encBits,
    encodeElGamalPublicKey_eq_encode, F.smul_encode, smul_smul, mul_comm (a : ZMod (F.order (d n)))]

/-- KDF distinguisher constructed from a `KEMAdversary` (`Distinguisher`) for
`(elGamalKeyGenProb d, hashedElGamalEncapsProb isElem H d)`: given `(d, u, v, key)`, pass the
public key `(d, encode u)` and the encapsulation `(key, encode v)` to the KEM distinguisher. -/
def kemToKDFDistinguisher (distinguisher : Distinguisher) : F.KDFDistinguisher :=
  fun n d u v key =>
    distinguisher n (encProd encBits (encProd encBits encBits)
      (encProd F.encDesc encBits (d, F.encode d u), (key, F.encode d v)))

/-- DDH distinguisher constructed from a `KEMAdversary` (`Distinguisher`) for
`(elGamalKeyGenProb d, hashedElGamalEncapsProb isElem H d)`: `kemToKDFDistinguisher` run with the
key `H (d, encode w)` derived from the candidate shared element `w`. -/
abbrev kemToDDHDistinguisher (H : F.Desc × List Bool → List Bool)
    (distinguisher : Distinguisher) : F.DDHDistinguisher :=
  F.kdfToDDHDistinguisher H (F.kemToKDFDistinguisher distinguisher)

/-- `kemToKDFDistinguisher` is uniform strict PPT whenever `distinguisher` is. -/
theorem isPPT_kemToKDFDistinguisher {distinguisher : Distinguisher}
    (hD : IsPPT encBool distinguisher) : (F.kemToKDFDistinguisher distinguisher).IsPPT := by
  realize_ppt [KDFDistinguisher.IsPPT, kemToKDFDistinguisher]

/-- Any canonical public key derived from a `sampleNonzeroExp` draw passes
`isWellFormedElGamalPublicKey`. -/
theorem isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (n : ℕ) (d : F.Desc) {a : ℕ} (ha : a ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    F.isWellFormedElGamalPublicKey isElem d
      (encProd F.encDesc encBits (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))) =
      true := by
  refine (F.isWellFormedElGamalPublicKey_eq_true_iff hmem d _).mpr
    ⟨(a : ZMod (F.order d)) • F.generator d, fun h0 => ?_, rfl⟩
  exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha
    ((smul_eq_zero_iff_left (F.generator_ne_zero d)).mp h0)

/-- The unit-exponent indicator on `F.sampleNonzeroExp n d` has success probability at least
`(F.order d : ℝ≥0)⁻¹ - 1 / 2 ^ n` (written additively without truncated subtraction). -/
theorem inv_order_le_succProbability_sampleNonzeroExp_eq_one_add (n : ℕ) (d : F.Desc) :
    (F.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability
        ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          PMF.pure (decide ((b : ZMod (F.order d)) = 1))) + 1 / 2 ^ n := by
  have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
  let gIdeal : Game := (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
    PMF.pure (decide ((u : ZMod (F.order d)) = 1))
  have hideal : (F.order d : ℝ≥0)⁻¹ ≤ gIdeal.succProbability := by
    have hcard : Fintype.card (ZMod (F.order d))ˣ = F.order d - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
    have h1 : gIdeal true = (Fintype.card (ZMod (F.order d))ˣ : ENNReal)⁻¹ := by
      have hiff : ∀ u : (ZMod (F.order d))ˣ,
          ((u : ZMod (F.order d)) = 1) ↔ (1 : (ZMod (F.order d))ˣ) = u :=
        fun u => by simp [Units.val_eq_one, eq_comm]
      simpa only [gIdeal, hiff] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (1 : (ZMod (F.order d))ˣ)
    rw [Game.succProbability, h1, hcard]
    have hq2 := (F.prime_order d).two_le
    ennreal_to_nnreal
    exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le (F.order d) 1)
  have hclose : Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
        PMF.pure (decide ((b : ZMod (F.order d)) = 1))) gIdeal ≤ 1 / 2 ^ n :=
    F.advantage_bind_sampleNonzeroExp_units_le n d fun β => PMF.pure (decide (β = 1))
  refine hideal.trans ?_
  rw [← Game.advantage_pure_false, ← Game.advantage_pure_false, add_comm]
  game_trans using [(Game.advantage_comm _ _).trans_le hclose, le_rfl]

private theorem advantage_eval_kemRealGame_ddhRealGame_le
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (distinguisher : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (kemRealGame (F.elGamalKeyGenProb d) (F.hashedElGamalEncapsProb isElem H d)
          distinguisher n))
      (F.ddhRealGame (fun m => PMF.pure (d m)) (F.kemToDDHDistinguisher H distinguisher) n) ≤
      2 * (F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  let k (α β : ZMod (F.order (d n))) : Game :=
    ProbComp.eval (distinguisher n
      (encProd encBits (encProd encBits encBits)
        (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n))),
          (H (d n, F.encode (d n) ((α * β) • F.generator (d n))),
            F.encode (d n) (β • F.generator (d n))))))
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleNonzeroExp_pair_le n (d n) k)
  · simp only [kemRealGame, kemRealGameWith, elGamalKeyGenProb, hashedElGamalEncapsProb, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [encodeElGamalPublicKey_eq_encode,
      F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha, ↓reduceIte,
      encKEMChallenge, dropDelimited_encProd_encBits, F.smul_encode, smul_smul,
      mul_comm _ (a : ZMod (F.order (d n))), k, pmf_norm]
  · simp only [ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment, kdfToDDHDistinguisher,
      kemToKDFDistinguisher, PMF.pure_bind, k]

private theorem advantage_kdfIdealGame_eval_kemIdealGame_le (keyLen : ℕ → ℕ)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (distinguisher : Distinguisher) (n : ℕ) :
    Game.advantage
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen
        (F.kemToKDFDistinguisher distinguisher) n)
      (ProbComp.eval
        (kemIdealGame keyLen (F.elGamalKeyGenProb d)
          (F.hashedElGamalEncapsProb isElem H d) distinguisher n)) ≤
      2 * (F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  let k (α β : ZMod (F.order (d n))) : Game :=
    (Cslib.BitString.uniformList (keyLen n)).bind fun pad =>
      ProbComp.eval (distinguisher n
        (encProd encBits (encProd encBits encBits)
          (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n))),
            (pad, F.encode (d n) (β • F.generator (d n))))))
  rw [Game.advantage_comm]
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleNonzeroExp_pair_le n (d n) k)
  · simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, elGamalKeyGenProb,
      hashedElGamalEncapsProb, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [encodeElGamalPublicKey_eq_encode,
      F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha, ↓reduceIte,
      encKEMChallenge, Cslib.BitString.eval_sampleList, F.smul_encode, k, pmf_norm]
  · simp only [kdfIdealGame, kemToKDFDistinguisher, PMF.monad_bind_eq_bind, PMF.pure_bind, k]

/-- **Quantitative KEM IND-CPA bound for Hashed ElGamal**: the KEM distinguishing advantage of
`distinguisher` against `(elGamalKeyGenProb d, hashedElGamalEncapsProb isElem H d)` is bounded by
the DDH advantage of `kemToDDHDistinguisher H distinguisher` plus the KDF advantage of
`kemToKDFDistinguisher distinguisher` plus `4 * (F.order (d n))⁻¹ + 4 / 2 ^ n`. The middle hybrid
is the random DDH game, which is the real KDF game (`ddhRandomGame_kdfToDDHDistinguisher`). -/
theorem advantage_kemGame_hashedElGamalEncapsProb_le (keyLen : ℕ → ℕ)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (distinguisher : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (kemRealGame (F.elGamalKeyGenProb d) (F.hashedElGamalEncapsProb isElem H d)
          distinguisher n))
      (ProbComp.eval
        (kemIdealGame keyLen (F.elGamalKeyGenProb d)
          (F.hashedElGamalEncapsProb isElem H d) distinguisher n)) ≤
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m)) (F.kemToDDHDistinguisher H distinguisher) n)
        (F.ddhRandomGame (fun m => PMF.pure (d m)) (F.kemToDDHDistinguisher H distinguisher) n) +
      Game.advantage
        (F.kdfRealGame (fun m => PMF.pure (d m)) H (F.kemToKDFDistinguisher distinguisher) n)
        (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen
          (F.kemToKDFDistinguisher distinguisher) n) +
      (4 * (F.order (d n) : ℝ≥0)⁻¹ + 4 / 2 ^ n) := by
  game_trans using [F.advantage_eval_kemRealGame_ddhRealGame_le hmem H d distinguisher n, le_rfl,
    F.ddhRandomGame_kdfToDDHDistinguisher (fun m => PMF.pure (d m)) H
      (F.kemToKDFDistinguisher distinguisher) n, le_rfl,
    F.advantage_kdfIdealGame_eval_kemIdealGame_le keyLen hmem H d distinguisher n]

/-- **Key-encapsulation step of Theorem 11.5 for the `\mathcal{E}'_{\mathrm{EG}}` variant of
Remark 11.1** ([BonehShoup2023], Section 11.5, pp. 445-451, `E_EG` and Remark 11.1 on pp. 445-446,
and Section 11.5.2, Theorem 11.5, pp. 449-451, with the KEM notion `Encryption.KEMINDCPA`, which
strengthens that of Exercise 11.9, pp. 460-461, by giving the distinguisher the public key): the
KEM `(elGamalKeyGenProb d, hashedElGamalEncapsProb isElem H d)`, which derives its key from the
Diffie-Hellman element `w = b • u` alone (`H (d n, encode w)`, not Theorem 11.5's `H (v, w)`), over
a deterministic group schedule `d : ℕ → F.Desc`, satisfies `Encryption.KEMINDCPA keyLen` when
`F.DDH (fun n => PMF.pure (d n))` and `F.SecureKDF (fun n => PMF.pure (d n)) H keyLen` hold and `H`
is computable in polynomial time. This is Games 0-2 of the proof of Theorem 11.5, which Remark 11.1
carries over to `\mathcal{E}'_{\mathrm{EG}}`; Theorem 11.5 itself, semantic security of the
encryption scheme, is `DDH.wordINDCPA_hybrid_hashedElGamal`. At parameter `n` the group description
is `d n`: the system parameterization `P(\lambda)` of Section 10.5.2 (pp. 413-414; Definition 10.9
and `P(\lambda)` on p. 413) taken deterministic. -/
theorem DDH.kemINDCPA_hashedElGamalEncapsProb {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {isElem : F.Desc × List Bool → Bool}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    KEMINDCPA keyLen (F.elGamalKeyGenProb d) (F.hashedElGamalEncapsProb isElem H d) := by
  intro distinguisher hD
  have hddh := hDDH _ (F.isPPT_kdfToDDHDistinguisher hH (F.isPPT_kemToKDFDistinguisher hD))
  have hkdf := hKDF _ (F.isPPT_kemToKDFDistinguisher hD)
  have hord := hDDH.negligible_inv_order
  negligible using F.advantage_kemGame_hashedElGamalEncapsProb_le keyLen isElem hmem H d
    distinguisher

/-- **Theorem 11.5 for the `\mathcal{E}'_{\mathrm{EG}}` variant of Remark 11.1, via
`Encryption.INDCPAOf`** ([BonehShoup2023], Section 11.5, pp. 445-451, `E_EG` and Remark 11.1 on
pp. 445-446, and Section 11.5.2, Theorem 11.5, pp. 449-451): Hashed ElGamal with the key derived
from the Diffie-Hellman element `w = b • u` alone (`hashedElGamalEncapsProb isElem H d`, not
Theorem 11.5's `H (v, w)`), over a deterministic polynomial-time group schedule `d : ℕ → F.Desc`,
coupled with any uniform strict-PPT one-time semantically secure symmetric cipher `encryptSym`
(`DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym`), satisfies `Encryption.INDCPAOf` under
`F.DDH (fun n => PMF.pure (d n))` and `F.SecureKDF (fun n => PMF.pure (d n)) H keyLen`.
Remark 11.1 states that the chapter's security results hold for `\mathcal{E}'_{\mathrm{EG}}` as
well as for `E_EG`. At parameter `n` the group description is `d n`: the system parameterization
`P(\lambda)` of Section 10.5.2 (pp. 413-414; Definition 10.9 and `P(\lambda)` on p. 413) taken
deterministic. Every challenge pair is admissible, for the cipher as for the scheme; this is the
source's notion when all messages of `Msg` have one length, and
`DDH.wordINDCPA_hybrid_hashedElGamal` is the equal-length form for words. The proof combines
`DDH.kemINDCPA_hashedElGamalEncapsProb` with `KEMINDCPA.hybrid_indcpa`. -/
theorem DDH.indcpaOf_hybrid_hashedElGamal {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (hdem : DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, m⟩ => encryptSym n k m)) :
    INDCPAOf encMsg (F.elGamalKeyGenProb d)
      (hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym) :=
  (hDDH.kemINDCPA_hashedElGamalEncapsProb hmem hKDF hH).hybrid_indcpa hdem
    (F.isPPTOn_elGamalKeyGenProb hd) (F.isPPTOn_hashedElGamalEncapsProb hisElem hH hd) hencryptSym

/-- **Theorem 11.5 for the `\mathcal{E}'_{\mathrm{EG}}` variant of Remark 11.1, via
`Encryption.INDCPAOn`** ([BonehShoup2023], Section 11.5, pp. 445-451, `E_EG` and Remark 11.1 on
pp. 445-446, and Section 11.5.2, Theorem 11.5, pp. 449-451): for any polynomial-time admissibility
predicate `valid` that ignores the public key, Hashed ElGamal with the key derived from the
Diffie-Hellman element `w = b • u` alone (`hashedElGamalEncapsProb isElem H d`, not Theorem 11.5's
`H (v, w)`), over a deterministic polynomial-time group schedule `d : ℕ → F.Desc`, coupled with any
uniform strict-PPT one-time semantically secure symmetric cipher `encryptSym`
(`DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym`), satisfies `Encryption.INDCPAOn valid`
under `F.DDH (fun n => PMF.pure (d n))` and `F.SecureKDF (fun n => PMF.pure (d n)) H keyLen`.
Remark 11.1 states that the chapter's security results hold for `\mathcal{E}'_{\mathrm{EG}}` as
well as for `E_EG`. At parameter `n` the group description is `d n`: the system parameterization
`P(\lambda)` of Section 10.5.2 (pp. 413-414; Definition 10.9 and `P(\lambda)` on p. 413) taken
deterministic. Attack Game 11.1's equal-length rule `fun _ _ m₀ m₁ => m₀.length == m₁.length` gives
the source's notion (`DDH.wordINDCPA_hybrid_hashedElGamal`). The proof combines
`DDH.kemINDCPA_hashedElGamalEncapsProb` with `KEMINDCPA.hybrid_indcpaOn`. -/
theorem DDH.indcpaOn_hybrid_hashedElGamal {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {isElem : F.Desc × List Bool → Bool}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (hdem : DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, m⟩ => encryptSym n k m)) :
    INDCPAOn valid encMsg (F.elGamalKeyGenProb d)
      (hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym) :=
  (hDDH.kemINDCPA_hashedElGamalEncapsProb hmem hKDF hH).hybrid_indcpaOn hdem hvalid hpk
    (F.isPPTOn_elGamalKeyGenProb hd) (F.isPPTOn_hashedElGamalEncapsProb hisElem hH hd) hencryptSym

/-- **Theorem 11.5 for the `\mathcal{E}'_{\mathrm{EG}}` variant of Remark 11.1, via
`Encryption.WordINDCPA`** ([BonehShoup2023], Section 11.5, pp. 445-451, `E_EG` and Remark 11.1 on
pp. 445-446, and Section 11.5.2, Theorem 11.5, pp. 449-451): Hashed ElGamal with the key derived
from the Diffie-Hellman element `w = b • u` alone (`hashedElGamalEncapsProb isElem H d`, not
Theorem 11.5's `H (v, w)`), over a deterministic polynomial-time group schedule `d : ℕ → F.Desc`,
coupled with any uniform strict-PPT one-time semantically secure word cipher `encryptSym`
(`DEMOneTimeKeyWordINDCPA keyLen encryptSym`), satisfies `Encryption.WordINDCPA` under
`F.DDH (fun n => PMF.pure (d n))` and `F.SecureKDF (fun n => PMF.pure (d n)) H keyLen`.
Remark 11.1 states that the chapter's security results hold for `\mathcal{E}'_{\mathrm{EG}}` as
well as for `E_EG`; here `SecureKDF` is Attack Game 11.3 for the hash of `w` alone. At parameter
`n` the group description is `d n`: the system parameterization `P(\lambda)` of Section 10.5.2
(pp. 413-414; Definition 10.9 and `P(\lambda)` on p. 413) taken deterministic. The scheme and the
cipher are held to the equal-length rules of Attack Games 11.1 and 2.1; the proof applies
`DDH.indcpaOn_hybrid_hashedElGamal` with `fun _ _ m₀ m₁ => m₀.length == m₁.length`. -/
theorem DDH.wordINDCPA_hybrid_hashedElGamal {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {isElem : F.Desc × List Bool → Bool}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (hdem : DEMOneTimeKeyWordINDCPA keyLen encryptSym)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hencryptSym : IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, k, m⟩ => encryptSym n k m)) :
    WordINDCPA (F.elGamalKeyGenProb d)
      (hybridEncrypt (F.hashedElGamalEncapsProb isElem H d) encryptSym) :=
  hDDH.indcpaOn_hybrid_hashedElGamal hisElem hmem hKDF hdem (by realize_ppt)
    (fun _ _ _ _ => rfl) hH hd hencryptSym

/-- Probabilistic polynomial-time multiplicative ElGamal encryption for a group description family
`d : ℕ → F.Desc`, subgroup membership predicate `isElem`, and message encoder
`encodeMsg : F.Desc → Msg → List Bool` ([BonehShoup2023], Exercise 11.5, p. 459): validate
canonical framing, subgroup membership, and non-identity on `pk` via
`isWellFormedElGamalPublicKey`, sample a nonzero ephemeral `b ← sampleNonzeroExp n (d n)`, unpack
`u = dropDelimited pk`, and output
`encProd encBits encBits (encodeElGamalEncrypt (d n, u, encodeMsg (d n) m, b))`, failing closed to
`pure []` on invalid public keys. -/
noncomputable def elGamalEncryptProb {Msg : Type} (isElem : F.Desc × List Bool → Bool)
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ) (pk : List Bool) (m : Msg) :
    ProbComp (List Bool) :=
  if F.isWellFormedElGamalPublicKey isElem (d n) pk then do
    let b ← F.sampleNonzeroExp n (d n)
    let u := dropDelimited pk
    return encProd encBits encBits (F.encodeElGamalEncrypt (d n, u, encodeMsg (d n) m, b))
  else
    pure []

/-- `elGamalEncryptProb` is uniformly strict PPT whenever `isElem`, `encodeMsg`, and `d` are
computable in polynomial time. -/
theorem isPPTOn_elGamalEncryptProb {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, m⟩ => F.elGamalEncryptProb isElem encodeMsg d n pk m) := by
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg => F.isWellFormedElGamalPublicKey isElem (d p.1) p.2.1)
      (encKeyedInput encMsg) encBool :=
    (F.computableInPolyTime_isWellFormedElGamalPublicKey hisElem).comp
      ((hd.comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  exact isPPTOn_ite_const hcond (by realize_ppt [encodeElGamalEncrypt])

/-- Deterministic polynomial-time multiplicative ElGamal decryption on words: given secret key
`sk = encNat a` and ciphertext `ct = encProd encBits encBits (v, e)`, compute
`decodeElGamal (d n, ofBits sk, undelimit ct, dropDelimited ct)`. -/
def elGamalDecryptDet (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : List Bool :=
  F.decodeElGamal (d n, ofBits sk, undelimit ct, dropDelimited ct)

/-- `elGamalDecryptDet` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_elGamalDecryptDet {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => F.elGamalDecryptDet d n sk ct)
      (encKeyedInput encBits) encBits := by
  realize_ppt [elGamalDecryptDet, decodeElGamal]

/-- **Multiplicative ElGamal decryption correctness on `ProbComp` outputs**: for any `(pk, sk)` in
the support of `elGamalKeyGenProb d n`, any `m : F.Carrier (d n)`, and any `ct` in the support of
`elGamalEncryptProb isElem (fun d x => x) d n pk (F.encode (d n) m)`,
`elGamalDecryptDet d n sk ct = F.encode (d n) m`. -/
theorem elGamalDecryptDet_elGamalEncryptProb {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) m))).support) :
    F.elGamalDecryptDet d n keys.2 ct = F.encode (d n) m := by
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  simp only [elGamalEncryptProb, hpk, ↓reduceIte] at hct
  supp_cases hct with ⟨b, _, rfl⟩
  simp only [elGamalDecryptDet, ofBits_encNat, encodeElGamalEncrypt, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits]
  exact F.decodeElGamal_encodeElGamalEncrypt _ _ _ _

/-- The native `Encryption.gameOn` experiment for
`(elGamalKeyGenProb d, elGamalEncryptProb isElem encodeMsg d)` is within statistical distance
`2 * (F.order (d n))⁻¹ + 2 / 2 ^ n` of the ideal exact-uniform PMF game
`elGamalMsgCPAGameOn valid encodeMsg (fun n => PMF.pure (d n))`. -/
theorem advantage_gameOn_elGamalMsgCPAGameOn_le {Msg : Type}
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem encodeMsg d)
          adversary bit n))
      (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) adversary bit n) ≤
      2 * (F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  let k (α β : ZMod (F.order (d n))) : Game :=
    let pk := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
    (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
      if valid n pk choice.msg₀ choice.msg₁ then
        let m := if bit then choice.msg₁ else choice.msg₀
        let ct := encProd encBits encBits
          (F.encode (d n) (β • F.generator (d n)),
            F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)), encodeMsg (d n) m))
        ProbComp.eval (adversary.guess n choice.state ct)
      else
        PMF.pure false
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleNonzeroExp_pair_le n (d n) k)
  · simp only [gameOn, elGamalKeyGenProb, elGamalEncryptProb, apply_ite ProbComp.eval, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [encodeElGamalPublicKey_eq_encode,
      F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha, ↓reduceIte,
      k, pmf_norm]
    pmf_swap with choice
    split_ifs <;> simp only [dropDelimited_encProd_encBits, encodeElGamalEncrypt, F.smul_encode,
      smul_smul, mul_comm _ (a : ZMod (F.order (d n))), PMF.bind_const]
  · simp only [elGamalMsgCPAGameOn, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, k]
    pmf_swap with α choice
    split_ifs <;> simp only [PMF.bind_const]

/-- **Multiplicative ElGamal satisfies `Encryption.INDCPAOn` under DDH** when `valid` admits
only group elements under `encodeMsg` at `d n`
(`AdmitsGroupElementsOn (fun n => PMF.pure (d n))`). -/
theorem DDH.indcpaOn_elGamalEncryptProb_on {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem encodeMsg d) := by
  intro adversary hA
  have hmid := hDDH.negligible_elGamalMsgCPAGameOn_ideal hvalid hsound hencMsg hA
  have hord := hDDH.negligible_inv_order
  negligible using fun n => Game.advantage_four_hop_le
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le isElem hmem valid encodeMsg d adversary false n)
    (F.advantage_gameOn_elGamalMsgCPAGameOn_le isElem hmem valid encodeMsg d adversary true n)

/-- **Multiplicative ElGamal satisfies `Encryption.INDCPAOn` under DDH** ([BonehShoup2023],
Exercise 11.5(a), p. 459): for any polynomial-time group description family `d : ℕ → F.Desc`,
subgroup membership predicate `isElem`, polynomial-time message encoder `encodeMsg`, and
polynomial-time admissibility predicate `valid` admitting only group elements
(`AdmitsGroupElements encodeMsg valid`), `(elGamalKeyGenProb d, elGamalEncryptProb isElem
encodeMsg d)` satisfies `Encryption.INDCPAOn valid encMsg` whenever
`F.DDH (fun n => PMF.pure (d n))` holds. -/
theorem DDH.indcpaOn_elGamalEncryptProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem encodeMsg d) :=
  hDDH.indcpaOn_elGamalEncryptProb_on hmem hvalid hsound.on hencMsg

/-- **Bit ElGamal satisfies `Encryption.INDCPA` under DDH** ([BonehShoup2023], Exercise 11.5(a),
p. 459): specialization of `DDH.indcpaOn_elGamalEncryptProb` to `encodeBit`. -/
theorem DDH.indcpa_elGamalBitEncryptProb {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n))) :
    INDCPA (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem F.encodeBit d) :=
  hDDH.indcpaOn_elGamalEncryptProb hmem
    (ComputableInPolyTime.const true)
    F.admitsGroupElements_encodeBit F.computableInPolyTime_encodeBit

/-- Fair-coin multiplicative ElGamal ([BonehShoup2023], Section 12.6.2, pp. 499-500) at security
parameter `n` and group description `d`: `elGamalExplicitCoinPKEWith` drawing both the secret key
and the encryption coins from `(Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleNonzeroExp n d`.
Correctness holds by `elGamalExplicitCoinPKEWith_correct`, and `elGamalKeyGenProb`,
`elGamalEncryptProb`, and `elGamalDecryptDet` realize it on encoded non-identity public keys and
encoded group elements (`eval_fst_elGamalKeyGenProb`, `eval_elGamalEncryptProb_encode`). -/
noncomputable abbrev elGamalProbExplicitCoinPKE (n : ℕ) (d : F.Desc) :
    Protocols.ExplicitCoinPKE (F.Carrier d) (ZMod (F.order d)) (F.Carrier d)
      (ZMod (F.order d)) (F.Carrier d × F.Carrier d) :=
  elGamalExplicitCoinPKEWith (F.order d) (F.generator d)
    ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleNonzeroExp n d)

/-- The public-key output distribution of `elGamalKeyGenProb d n` equals the `(d n, encode ·)`
image of the public key drawn by `(elGamalProbExplicitCoinPKE n (d n)).keyGen`. -/
theorem eval_fst_elGamalKeyGenProb (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp.eval (Prod.fst <$> F.elGamalKeyGenProb d n) =
      ProbComp.eval ((fun keys =>
        encProd F.encDesc encBits (d n, F.encode (d n) keys.1)) <$>
          (F.elGamalProbExplicitCoinPKE n (d n)).keyGen) := by
  simp only [elGamalKeyGenProb, elGamalExplicitCoinPKEWith, encodeElGamalPublicKey_eq_encode,
    pmf_norm]

/-- On a canonical non-identity encoded public key `(d n, encode u)` (`u ≠ 0`) and encoded group
element `encode x`, `elGamalEncryptProb isElem (fun _ w => w)` has the same output distribution as
encoding both components of `(elGamalProbExplicitCoinPKE n (d n)).encrypt u x`. -/
theorem eval_elGamalEncryptProb_encode {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ) (u x : F.Carrier (d n)) (hu : u ≠ 0) :
    ProbComp.eval (F.elGamalEncryptProb isElem (fun _ w => w) d n
        (encProd F.encDesc encBits (d n, F.encode (d n) u)) (F.encode (d n) x)) =
      ProbComp.eval ((fun ct =>
        encProd encBits encBits (F.encode (d n) ct.1, F.encode (d n) ct.2)) <$>
          (F.elGamalProbExplicitCoinPKE n (d n)).encrypt u x) := by
  have hpk : F.isWellFormedElGamalPublicKey isElem (d n)
      (encProd F.encDesc encBits (d n, F.encode (d n) u)) = true :=
    (F.isWellFormedElGamalPublicKey_eq_true_iff hmem (d n) _).mpr ⟨u, hu, rfl⟩
  simp only [elGamalEncryptProb, hpk, ↓reduceIte, elGamalExplicitCoinPKEWith,
    Protocols.ExplicitCoinPKE.encrypt, dropDelimited_encProd_encBits,
    F.encodeElGamalEncrypt_encode, elGamalEncrypt, ElGamal.encrypt, pmf_norm]

end Cslib.Crypto.PrimeOrderGroupFamily
