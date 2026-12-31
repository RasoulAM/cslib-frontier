/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Multiplicative ElGamal is not CCA secure

The native multiplicative ElGamal scheme of
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`,
`(elGamalKeyGenProb d, elGamalEncryptProb isElem encodeMsg d)` with decryption
`elGamalDecryptDet d`,
is IND-CPA secure under DDH (`DDH.indcpa_elGamalBitEncryptProb`,
`DDH.indcpaOn_elGamalEncryptProb`), but it is malleable and therefore not CCA secure. This module
proves that unconditionally, by an explicit strict oracle-PPT adversary with 1CCA advantage exactly
`1` at every security parameter.

* **Statement ([BonehShoup2023], Exercise 12.1, printed p. 512), verbatim:** "Show that
  multiplicative ElGamal from Exercise 11.5 is not CCA secure. Your adversary should have an
  advantage of 1 in the 1CCA attack game."

Multiplicative ElGamal ([BonehShoup2023], Exercise 11.5, p. 459) encrypts `m` as
`(v, e) = (β • g, β • u + m)` (written additively) and decrypts `(v, e)` to `e - α • v`. The
adversary `elGamalMaulAdversary` is the generic malleability adversary `Encryption.maulAdversary`
of `CslibFrontier/Crypto/Computational/Encryption/CCA/Malleability.lean`, instantiated as follows.
It submits two challenge messages encoding distinct group elements `x₀ ≠ x₁`, maps the challenge
ciphertext `(v, e)` to `(v, e + g)` (`elGamalMaulCiphertext`), whose decryption differs because
`g ≠ 0`, asks the Phase 2 decryption oracle for it, receives `x_b + g`, and outputs whether this is
`x₁ + g`. The proofs supply only these malleability facts to the generic lemmas.

## Mapping to the source

* The 1CCA game of [BonehShoup2023], Definition 12.2 (p. 468) is `Encryption.cca2GameOn`, and its
  advantage `|Pr[W₀] - Pr[W₁]|` is the two-world `Game.advantage`; the bound proved is exactly `1`,
  as the exercise asks (`advantage_cca2GameOn_elGamalMaulAdversary`).
* Exercise 11.5's message space is the group. For bit ElGamal (messages `0` and `g` via
  `encodeBit`, the scheme whose IND-CPA security `DDH.indcpa_elGamalBitEncryptProb` proves),
  canonical bit decryption `elGamalBitDecryptOpt d` maps `encode 0` to `some false`, `encode g` to
  `some true`, and rejects all other elements (`none`), so adding `(0, g)` would fall outside
  `{0, g}` when `q ≥ 3`. Instead, `elGamalRerandCiphertext` shifts `(v, e)` by `(g, u)` (with
  `u = dropDelimited pk`), or by `(2 • g, 2 • u)` when `v + g = 0` and `v ≠ g`, producing a
  distinct ciphertext in the honest encryption support of the same bit whenever `3 ≤ F.order (d n)`
  (it does not preserve honest nonzero-ephemeral encryption support at `F.order (d n) = 2`, where
  `1` is the sole nonzero exponent). This refutes `Encryption.INDCCA2` and
  `Encryption.INDCCA2Interleaved` for `elGamalBitDecryptOpt d` and for every correct `Option Bool`
  decryptor (`not_indcca2_elGamalBitEncryptProb_of_correct`, `not_indcca2_elGamalBitEncryptProb`,
  `not_indcca2Interleaved_elGamalBitEncryptProb`) without restricting `F.order (d n)`: schedules
  with `F.order (d n) = 2` infinitely often already break `Encryption.INDCPA` (hence
  `Encryption.INDCCA2` via `INDCCA2.indcpa`) with advantage `1`, while schedules with
  `3 ≤ F.order (d n)` eventually are refuted by `elGamalBitRerandAdversary`. The group-element
  scheme fails as well whenever its admissibility predicate admits the pair `(0, g)` under honest
  public keys (`not_indcca2On_elGamalGroupEncryptProb`,
  `not_indcca2InterleavedOn_elGamalGroupEncryptProb`).
* As in `CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`, the group at parameter `n` is
  the fixed description `d n`, key generation and encryption sample nonzero exponents with
  `F.sampleNonzeroExp`, and encryption validates public keys via `isElem`. The full-group mauling
  attack succeeds on every honest key and encryption coin, and for bit ElGamal the rerandomization
  attack succeeds whenever `3 ≤ F.order (d n)` (while infinitely many `F.order (d n) = 2`
  parameters already refute IND-CPA), so these choices do not weaken the negative CCA results. For
  the full-group scheme, decryption never rejects, as in the source, so the CCA decryptor is
  `elGamalDecryptOpt d = some ∘ elGamalDecryptDet d`; for bit ElGamal, the canonical `Option Bool`
  decryptor is `elGamalBitDecryptOpt d`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecryptOpt`: multiplicative ElGamal decryption as a
  raw group-element `Option (List Bool)`-valued decryptor for the full-group CCA games.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalBitDecryptOpt`: canonical bit ElGamal `Option Bool`
  decryptor returning `some false` on `encode 0`, `some true` on `encode g`, and `none` otherwise.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMaulCiphertext`: the word-level ciphertext map
  `(v, e) ↦ (v, e + g)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalRerandCiphertext`: the deterministic word-level
  ciphertext randomness-shift map shifting `(v, e)` by `(g, u)` (or by `(2 • g, 2 • u)` when
  `v + g = 0` and `v ≠ g`, with `u = dropDelimited pk`), which preserves honest
  `elGamalEncryptProb` support for `3 ≤ F.order (d n)` (not at `F.order (d n) = 2`).
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMaulAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalBitRerandAdversary`: one-query 1CCA adversaries,
  instances of `Cslib.Crypto.Encryption.maulAdversary`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_elGamalBitDecryptOpt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalBitDecryptOpt_elGamalEncryptProb`: polynomial-time
  computability and decryption correctness of `elGamalBitDecryptOpt`.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMaulCiphertext_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMaulCiphertext_ne`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecryptDet_elGamalMaulCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_elGamalMaulCiphertext`: the mauled
  ciphertext differs from the original and decrypts to the message plus `g`; the map is
  polynomial-time.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalRerandCiphertext_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalRerandCiphertext_ne`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_elGamalRerandCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalRerandCiphertext_mem_support_elGamalEncryptProb`: the
  rerandomized ciphertext differs from the original and lies in the honest encryption support for
  the same message whenever `3 ≤ F.order (d n)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_elGamalMaulAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_elGamalBitRerandAdversary`: the adversaries are strict
  oracle PPT.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_cca2GameOn_elGamalMaulAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2GameOn_elGamalMaulAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_cca2Game_elGamalBitRerandAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_cca2Game_elGamalBitRerandAdversary`: in world `b`
  the game outputs `b` with probability `1`, so the advantage is `1` (under `3 ≤ F.order (d n)`
  for the bit rerandomization lemmas).
* `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2On_elGamalEncryptProb`: general form, for any
  efficiently computable admissible pair of messages encoding distinct group elements under
  `elGamalDecryptOpt`.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2_elGamalBitEncryptProb_of_correct`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2_elGamalBitEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2Interleaved_elGamalBitEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2On_elGamalGroupEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.not_indcca2InterleavedOn_elGamalGroupEncryptProb`:
  multiplicative and bit ElGamal are not CCA secure ([BonehShoup2023], Exercise 12.1, p. 512).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.5 (p. 459), Section 12.1 (Attack Game 12.1,
  Definitions 12.1–12.2, pp. 467–468), and Exercise 12.1 (p. 512).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Encryption

variable (F : PrimeOrderGroupFamily)

/-- Multiplicative ElGamal decryption as the `Option`-valued decryptor of the CCA games
(`Encryption.cca2GameOn`): it never rejects and returns `elGamalDecryptDet d n sk ct`, as the
decryption algorithm of [BonehShoup2023], Exercise 11.5 (p. 459) is defined on all of `G²`. -/
@[expose] def elGamalDecryptOpt (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  some (F.elGamalDecryptDet d n sk ct)

/-- Canonical `Option Bool`-valued bit ElGamal decryption for the bit-encryption CCA games
(`Encryption.INDCCA2`, `Encryption.INDCCA2Interleaved`): runs `elGamalDecryptDet d`, returns
`some false` on `encode 0`, `some true` on `encode g`, and rejects (`none`) all other group
elements (including `2 • g` whenever `q ≥ 3`). -/
@[expose] def elGamalBitDecryptOpt (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Option Bool :=
  let w := F.elGamalDecryptDet d n sk ct
  if w == F.encodeBit (d n) false then some false
  else if w == F.encodeBit (d n) true then some true
  else none

/-- `elGamalBitDecryptOpt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_elGamalBitDecryptOpt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => F.elGamalBitDecryptOpt d n sk ct)
      (encKeyedInput encBits) (encSilentOption encBool) := by
  have _ := F.computableInPolyTime_elGamalDecryptDet hd
  have _ := F.computableInPolyTime_encodeBit
  realize_ppt [elGamalBitDecryptOpt]

/-- **Bit ElGamal decryption correctness on `ProbComp` outputs**: for any honest key pair
`(pk, sk)` in the support of `elGamalKeyGenProb d n`, any bit `b`, and any ciphertext `ct` in the
support of `elGamalEncryptProb isElem F.encodeBit d n pk b`,
`elGamalBitDecryptOpt d n sk ct = some b`. -/
theorem elGamalBitDecryptOpt_elGamalEncryptProb
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 b)).support) :
    F.elGamalBitDecryptOpt d n keys.2 ct = some b := by
  have hct' : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1
        (F.encode (d n) (F.bitElement (d n) b)))).support := by
    rwa [← F.encodeBit_eq_encode_bitElement (d n) b]
  have hdec := F.elGamalDecryptDet_elGamalEncryptProb hmem d n hkeys (F.bitElement (d n) b) hct'
  rw [← F.encodeBit_eq_encode_bitElement (d n) b] at hdec
  have hne : F.encodeBit (d n) true ≠ F.encodeBit (d n) false := by
    rw [F.encodeBit_eq_encode_bitElement, F.encodeBit_eq_encode_bitElement]
    exact (F.encode_injective (d n)).ne
      ((F.bitElement_injective (d n)).ne Bool.false_ne_true.symm)
  cases b <;>
    simp only [elGamalBitDecryptOpt, hdec, beq_self_eq_true, beq_false_of_ne hne, ↓reduceIte,
      Bool.false_eq_true]

/-- The word-level malleability map of multiplicative ElGamal: send an encoded ciphertext
`encProd encBits encBits (v, e)` to `encProd encBits encBits (v, F.add (d, e, encode g))`. On
encoded group elements it maps `(v, e)` to `(v, e + g)`, combining the ciphertext with the
randomness-free encryption `(0, g)` of `g` by the homomorphism of [BonehShoup2023],
Exercise 11.5(c) (p. 459). -/
@[expose] def elGamalMaulCiphertext (d : F.Desc) (ct : List Bool) : List Bool :=
  encProd encBits encBits (undelimit ct, F.add (d, dropDelimited ct, F.encode d (F.generator d)))

/-- On encoded group elements, `elGamalMaulCiphertext` maps `(v, e)` to `(v, e + g)`. -/
theorem elGamalMaulCiphertext_encode (d : F.Desc) (v e : F.Carrier d) :
    F.elGamalMaulCiphertext d (encProd encBits encBits (F.encode d v, F.encode d e)) =
      encProd encBits encBits (F.encode d v, F.encode d (e + F.generator d)) := by
  simp only [elGamalMaulCiphertext, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    F.add_encode]

/-- The mauled ciphertext of an encoded ciphertext differs from it, since `g ≠ 0`. -/
theorem elGamalMaulCiphertext_ne (d : F.Desc) (v e : F.Carrier d) :
    F.elGamalMaulCiphertext d (encProd encBits encBits (F.encode d v, F.encode d e)) ≠
      encProd encBits encBits (F.encode d v, F.encode d e) := by
  rw [elGamalMaulCiphertext_encode]
  intro h
  have he := (F.encode_injective d) (congrArg Prod.snd ((encProd encBits encBits).injective h))
  exact F.generator_ne_zero d (add_eq_left.mp he)

/-- **Malleability of multiplicative ElGamal**: the mauled encryption of `m` decrypts to `m + g`
under the matching secret key. -/
theorem elGamalDecryptDet_elGamalMaulCiphertext (d : ℕ → F.Desc) (n a b : ℕ)
    (m : F.Carrier (d n)) :
    F.elGamalDecryptDet d n (encNat a) (F.elGamalMaulCiphertext (d n)
      (encProd encBits encBits
        (F.encodeElGamalEncrypt (d n, F.encodeElGamalPublicKey (d n, a), F.encode (d n) m, b)))) =
      F.encode (d n) (m + F.generator (d n)) := by
  simp only [encodeElGamalPublicKey_eq_encode, encodeElGamalEncrypt_encode,
    elGamalMaulCiphertext_encode, elGamalDecryptDet, ofBits_encNat, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits, decodeElGamal_encode, elGamalDecrypt, ElGamal.decrypt,
    elGamalEncrypt, ElGamal.encrypt, smul_smul, mul_comm (b : ZMod (F.order (d n)))]
  congr 1
  abel

/-- `elGamalMaulCiphertext` is computable in polynomial time. -/
theorem computableInPolyTime_elGamalMaulCiphertext :
    ComputableInPolyTime (fun p : F.Desc × List Bool => F.elGamalMaulCiphertext p.1 p.2)
      (encProd F.encDesc encBits) encBits := by
  have _ := F.computableInPolyTime_add
  have _ := F.computableInPolyTime_generator
  realize_ppt [elGamalMaulCiphertext]

/-- **The 1CCA malleability adversary against multiplicative ElGamal** ([BonehShoup2023],
Exercise 12.1, p. 512): the generic `Encryption.maulAdversary` with messages `(msg₀ n, msg₁ n)`,
transformation `elGamalMaulCiphertext (d n)` and target the encoded decryption
`some (encodeMsg (d n) (msg₁ n) + g)` that world `1` produces. Phase 2 queries the decryption oracle
once, on the mauled challenge, and outputs whether the reply is that target. -/
def elGamalMaulAdversary {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (msg₀ msg₁ : ℕ → Msg) : CCA2AdversaryOf Msg :=
  maulAdversary (fun n _ => msg₀ n) (fun n _ => msg₁ n)
    (fun n _ ct => F.elGamalMaulCiphertext (d n) ct)
    (fun n _ => encSilentOption encBits
      (some (F.add (d n, encodeMsg (d n) (msg₁ n), F.encode (d n) (F.generator (d n))))))

attribute [local fun_prop] computableInPolyTime_add computableInPolyTime_generator
  computableInPolyTime_elGamalMaulCiphertext

/-- `elGamalMaulAdversary` is strict oracle PPT whenever the group family, the message encoder
and both message choices are computable in polynomial time. -/
theorem isPPT_elGamalMaulAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hmsg₀ : ComputableInPolyTime msg₀ encUnary encMsg)
    (hmsg₁ : ComputableInPolyTime msg₁ encUnary encMsg) :
    (F.elGamalMaulAdversary encodeMsg d msg₀ msg₁).IsPPT encMsg :=
  isPPT_maulAdversary (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- Every honest public key of `elGamalKeyGenProb d n` frames the group description `d n`. -/
private theorem valid_of_mem_support_elGamalKeyGenProb {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg} {n : ℕ}
    (hvalid : ∀ u, valid n (encProd F.encDesc encBits (d n, u)) (msg₀ n) (msg₁ n) = true)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support) :
    valid n keys.1 (msg₀ n) (msg₁ n) = true := by
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  exact hvalid _

/-- The malleability conditions of `Encryption.eval_cca2GameOn_maulAdversary` for
`elGamalMaulAdversary`, with the stronger decryption inequality: on every honest key pair and
challenge ciphertext of world `bit`, mauling changes the decryption from `x_b` to `x_b + g`, which
equals the target `x₁ + g` exactly when `bit = true`. -/
private theorem elGamalMaul_conditions {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {encodeMsg : F.Desc → Msg → List Bool}
    {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg} {n : ℕ}
    {x₀ x₁ : F.Carrier (d n)} (hx₀ : encodeMsg (d n) (msg₀ n) = F.encode (d n) x₀)
    (hx₁ : encodeMsg (d n) (msg₁ n) = F.encode (d n) x₁) (hne : x₀ ≠ x₁) (bit : Bool)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (F.elGamalEncryptProb isElem encodeMsg d n keys.1
      (if bit then msg₁ n else msg₀ n))).support) :
    F.elGamalDecryptOpt d n keys.2 (F.elGamalMaulCiphertext (d n) ct) ≠
        F.elGamalDecryptOpt d n keys.2 ct ∧
      (encSilentOption encBits (F.elGamalDecryptOpt d n keys.2 (F.elGamalMaulCiphertext (d n) ct)) =
          encSilentOption encBits (some (F.add (d n, encodeMsg (d n) (msg₁ n),
            F.encode (d n) (F.generator (d n))))) ↔ bit = true) := by
  obtain ⟨xb, hxb, hiff⟩ : ∃ xb, encodeMsg (d n) (if bit then msg₁ n else msg₀ n) =
      F.encode (d n) xb ∧ (xb = x₁ ↔ bit = true) := by
    cases bit
    · exact ⟨x₀, hx₀, by simpa only [Bool.false_eq_true, iff_false] using hne⟩
    · exact ⟨x₁, hx₁, iff_of_true rfl rfl⟩
  have hct' : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) xb))).support := by
    rw [← hxb]
    exact hct
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  have hdec := F.elGamalDecryptDet_elGamalEncryptProb hmem d n hkeys xb hct'
  have hmauldec : F.elGamalDecryptDet d n keys.2 (F.elGamalMaulCiphertext (d n) ct) =
      F.encode (d n) (xb + F.generator (d n)) := by
    supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
    simp only [elGamalEncryptProb, hpk, ↓reduceIte] at hct'
    supp_cases hct' with ⟨b, _, rfl⟩
    simp only [dropDelimited_encProd_encBits]
    exact F.elGamalDecryptDet_elGamalMaulCiphertext d n a b xb
  simp only [elGamalDecryptOpt, hmauldec, hdec, hx₁, F.add_encode, ne_eq, Option.some.injEq,
    EmbeddingLike.apply_eq_iff_eq, (F.encode_injective (d n)).eq_iff, add_left_inj, hiff,
    and_true]
  exact fun h => F.generator_ne_zero (d n) (add_eq_left.mp h)

/-- **World `bit` of the 1CCA game against multiplicative ElGamal outputs `bit`**
([BonehShoup2023], Exercise 12.1, p. 512): if both challenge messages are admissible under every
honest public key and encode distinct group elements, `elGamalMaulAdversary` outputs the challenge
bit with probability `1`. -/
theorem eval_cca2GameOn_elGamalMaulAdversary {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg} {n : ℕ}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hvalid : ∀ u, valid n (encProd F.encDesc encBits (d n, u)) (msg₀ n) (msg₁ n) = true)
    {x₀ x₁ : F.Carrier (d n)} (hx₀ : encodeMsg (d n) (msg₀ n) = F.encode (d n) x₀)
    (hx₁ : encodeMsg (d n) (msg₁ n) = F.encode (d n) x₁) (hne : x₀ ≠ x₁) (bit : Bool) :
    ProbComp.eval (cca2GameOn valid encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem encodeMsg d) (F.elGamalDecryptOpt d)
      (F.elGamalMaulAdversary encodeMsg d msg₀ msg₁) bit n) = PMF.pure bit :=
  eval_cca2GameOn_maulAdversary
    (fun _ hkeys => F.valid_of_mem_support_elGamalKeyGenProb hvalid hkeys)
    fun _ hkeys _ hct =>
      (F.elGamalMaul_conditions hmem hx₀ hx₁ hne bit hkeys hct).imp_left (ne_of_apply_ne _)

/-- **`elGamalMaulAdversary` has 1CCA advantage `1`** against multiplicative ElGamal
([BonehShoup2023], Exercise 12.1, p. 512), under the hypotheses of
`eval_cca2GameOn_elGamalMaulAdversary`. -/
theorem advantage_cca2GameOn_elGamalMaulAdversary {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg} {n : ℕ}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hvalid : ∀ u, valid n (encProd F.encDesc encBits (d n, u)) (msg₀ n) (msg₁ n) = true)
    {x₀ x₁ : F.Carrier (d n)} (hx₀ : encodeMsg (d n) (msg₀ n) = F.encode (d n) x₀)
    (hx₁ : encodeMsg (d n) (msg₁ n) = F.encode (d n) x₁) (hne : x₀ ≠ x₁) :
    Game.advantage
      (ProbComp.eval (cca2GameOn valid encBits (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb isElem encodeMsg d) (F.elGamalDecryptOpt d)
        (F.elGamalMaulAdversary encodeMsg d msg₀ msg₁) false n))
      (ProbComp.eval (cca2GameOn valid encBits (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb isElem encodeMsg d) (F.elGamalDecryptOpt d)
        (F.elGamalMaulAdversary encodeMsg d msg₀ msg₁) true n)) = 1 :=
  advantage_cca2GameOn_maulAdversary
    (fun _ hkeys => F.valid_of_mem_support_elGamalKeyGenProb hvalid hkeys)
    fun bit _ hkeys _ hct =>
      (F.elGamalMaul_conditions hmem hx₀ hx₁ hne bit hkeys hct).imp_left (ne_of_apply_ne _)

/-- **Multiplicative ElGamal is not 1CCA secure, general form** ([BonehShoup2023], Exercise 12.1,
p. 512): for a polynomial-time group family `d`, subgroup membership predicate `isElem`, and
message encoder `encodeMsg`, if polynomial-time message choices `msg₀ msg₁` are admissible under
`valid` at every honest public key and encode distinct group elements at every parameter, then
`(elGamalKeyGenProb d, elGamalEncryptProb isElem encodeMsg d, elGamalDecryptOpt d)` fails
`Encryption.INDCCA2On valid encMsg encBits`. -/
theorem not_indcca2On_elGamalEncryptProb {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {d : ℕ → F.Desc} {msg₀ msg₁ : ℕ → Msg}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hmsg₀ : ComputableInPolyTime msg₀ encUnary encMsg)
    (hmsg₁ : ComputableInPolyTime msg₁ encUnary encMsg)
    (hvalid : ∀ n u, valid n (encProd F.encDesc encBits (d n, u)) (msg₀ n) (msg₁ n) = true)
    (hdistinct : ∀ n, ∃ x₀ x₁ : F.Carrier (d n), encodeMsg (d n) (msg₀ n) = F.encode (d n) x₀ ∧
      encodeMsg (d n) (msg₁ n) = F.encode (d n) x₁ ∧ x₀ ≠ x₁) :
    ¬ INDCCA2On valid encMsg encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem encodeMsg d) (F.elGamalDecryptOpt d) :=
  not_indcca2On_of_maulAdversary (msg₀ := fun n _ => msg₀ n) (msg₁ := fun n _ => msg₁ n)
    (maul := fun n _ ct => F.elGamalMaulCiphertext (d n) ct)
    (target := fun n _ => encSilentOption encBits
      (some (F.add (d n, encodeMsg (d n) (msg₁ n), F.encode (d n) (F.generator (d n))))))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun n _ hkeys => F.valid_of_mem_support_elGamalKeyGenProb (hvalid n) hkeys)
    fun n bit _ hkeys _ hct => by
      obtain ⟨_, _, hx₀, hx₁, hne⟩ := hdistinct n
      exact (F.elGamalMaul_conditions hmem hx₀ hx₁ hne bit hkeys hct).imp_left (ne_of_apply_ne _)

/-- Deterministic word-level ciphertext randomness shift for multiplicative ElGamal: add `(g, u)`
(with `u = dropDelimited pk` the public-key group element) componentwise to `(v, e)`, shifting a
second time by `(g, u)` whenever `v + g = 0` and `v ≠ g` so that for every prime order `q ≥ 3`
the shifted ephemeral component remains nonzero and distinct from `v` (it does not preserve honest
nonzero-ephemeral encryption support at `q = 2`, where `1` is the sole nonzero exponent). -/
@[expose] def elGamalRerandCiphertext (d : F.Desc) (pk ct : List Bool) : List Bool :=
  let v := undelimit ct
  let e := dropDelimited ct
  let g := F.encode d (F.generator d)
  let u := dropDelimited pk
  let v1 := F.add (d, v, g)
  let e1 := F.add (d, e, u)
  if v1 == F.encode d 0 && v != g then
    encProd encBits encBits (F.add (d, v1, g), F.add (d, e1, u))
  else
    encProd encBits encBits (v1, e1)

/-- On an encoded public key and encoded ciphertext, `elGamalRerandCiphertext` shifts `(v, e)` by
`(g, u)`, or by `(2 • g, 2 • u)` when `v + g = 0` and `v ≠ g`. -/
theorem elGamalRerandCiphertext_encode (d : F.Desc) (u v e : F.Carrier d) :
    F.elGamalRerandCiphertext d (encProd F.encDesc encBits (d, F.encode d u))
      (encProd encBits encBits (F.encode d v, F.encode d e)) =
      if v + F.generator d = 0 ∧ v ≠ F.generator d then
        encProd encBits encBits
          (F.encode d (v + F.generator d + F.generator d), F.encode d (e + u + u))
      else
        encProd encBits encBits (F.encode d (v + F.generator d), F.encode d (e + u)) := by
  simp only [elGamalRerandCiphertext, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    F.add_encode, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, (F.encode_injective d).eq_iff,
    (F.encode_injective d).ne_iff]

/-- The rerandomized ciphertext of an encoded ciphertext differs from it, since `g ≠ 0`. -/
theorem elGamalRerandCiphertext_ne (d : F.Desc) (u v e : F.Carrier d) :
    F.elGamalRerandCiphertext d (encProd F.encDesc encBits (d, F.encode d u))
      (encProd encBits encBits (F.encode d v, F.encode d e)) ≠
      encProd encBits encBits (F.encode d v, F.encode d e) := by
  rw [elGamalRerandCiphertext_encode]
  split_ifs with h
  · intro heq
    have hv := (F.encode_injective d) (congrArg Prod.fst ((encProd encBits encBits).injective heq))
    rw [h.1, zero_add] at hv
    exact h.2 hv.symm
  · intro heq
    have hv := (F.encode_injective d) (congrArg Prod.fst ((encProd encBits encBits).injective heq))
    exact F.generator_ne_zero d (add_eq_left.mp hv)

/-- `elGamalRerandCiphertext` is computable in polynomial time. -/
theorem computableInPolyTime_elGamalRerandCiphertext :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.elGamalRerandCiphertext p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
  have _ := F.computableInPolyTime_add
  have _ := F.computableInPolyTime_generator
  have _ : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.encode p.1 0)
      (encProd F.encDesc (encProd encBits encBits)) encBits :=
    computableInPolyTime_encode_zero (by realize_ppt)
  realize_ppt [elGamalRerandCiphertext]

/-- Rerandomizing an honest `elGamalEncryptProb` ciphertext in a group of order `≥ 3` produces a
distinct ciphertext that still lies in the support of `elGamalEncryptProb` for the same message. -/
theorem elGamalRerandCiphertext_mem_support_elGamalEncryptProb {Msg : Type}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ)
    (hq : 3 ≤ F.order (d n))
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {msg : Msg} {m : F.Carrier (d n)} (hmsg : encodeMsg (d n) msg = F.encode (d n) m)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (F.elGamalEncryptProb isElem encodeMsg d n keys.1 msg)).support) :
    F.elGamalRerandCiphertext (d n) keys.1 ct ≠ ct ∧
      F.elGamalRerandCiphertext (d n) keys.1 ct ∈
        (ProbComp.eval (F.elGamalEncryptProb isElem encodeMsg d n keys.1 msg)).support := by
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  simp only [elGamalEncryptProb, hpk, ↓reduceIte] at hct ⊢
  supp_cases hct with ⟨b, hb, rfl⟩
  obtain ⟨hb1, hblt⟩ := F.mem_support_sampleNonzeroExp n (d n) hb
  have hstep (x : F.Carrier (d n)) : (b : ZMod (F.order (d n))) • x + x =
      ((b + 1 : ℕ) : ZMod (F.order (d n))) • x := by
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  simp only [dropDelimited_encProd_encBits, encodeElGamalPublicKey_eq_encode, hmsg,
    F.encodeElGamalEncrypt_encode, elGamalEncrypt, ElGamal.encrypt]
  refine ⟨F.elGamalRerandCiphertext_ne (d n) _ _ _, ?_⟩
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  rw [F.elGamalRerandCiphertext_encode]
  by_cases hlast : b + 1 = F.order (d n)
  · have h0 : (b : ZMod (F.order (d n))) • F.generator (d n) + F.generator (d n) = 0 := by
      rw [hstep, hlast, ZMod.natCast_self, zero_smul]
    have hcond : (b : ZMod (F.order (d n))) • F.generator (d n) + F.generator (d n) = 0 ∧
        (b : ZMod (F.order (d n))) • F.generator (d n) ≠ F.generator (d n) := by
      refine ⟨h0, fun heq => ?_⟩
      have hb1 : (b : ZMod (F.order (d n))) = 1 :=
        F.smul_generator_injective (d n) (by simpa only [one_smul] using heq)
      have hval := congrArg ZMod.val hb1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hblt, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    refine ⟨1, (F.mem_support_sampleNonzeroExp_iff n (d n)).mpr ⟨le_rfl, by omega⟩, ?_⟩
    have hbu : (b : ZMod (F.order (d n))) • ((a : ZMod (F.order (d n))) • F.generator (d n)) +
        (a : ZMod (F.order (d n))) • F.generator (d n) = 0 := by
      rw [hstep, hlast, ZMod.natCast_self, zero_smul]
    have he : (b : ZMod (F.order (d n))) • ((a : ZMod (F.order (d n))) • F.generator (d n)) +
        m + (a : ZMod (F.order (d n))) • F.generator (d n) +
        (a : ZMod (F.order (d n))) • F.generator (d n) =
        (a : ZMod (F.order (d n))) • F.generator (d n) + m := by
      calc _ = ((b : ZMod (F.order (d n))) • ((a : ZMod (F.order (d n))) • F.generator (d n)) +
            (a : ZMod (F.order (d n))) • F.generator (d n)) +
            ((a : ZMod (F.order (d n))) • F.generator (d n) + m) := by abel
        _ = _ := by rw [hbu, zero_add]
    simp only [h0, zero_add, he, Nat.cast_one, one_smul]
  · have hcond : ¬ ((b : ZMod (F.order (d n))) • F.generator (d n) + F.generator (d n) = 0 ∧
        (b : ZMod (F.order (d n))) • F.generator (d n) ≠ F.generator (d n)) := by
      rintro ⟨h0, -⟩
      rw [hstep] at h0
      have hdvd : F.order (d n) ∣ b + 1 := (ZMod.natCast_eq_zero_iff _ _).mp
        ((smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp h0)
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    simp only [hcond, ↓reduceIte]
    refine ⟨b + 1, (F.mem_support_sampleNonzeroExp_iff n (d n)).mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_right_comm]

/-- **The 1CCA rerandomization adversary against bit ElGamal**: chooses `(false, true)`,
rerandomizes the challenge ciphertext via `elGamalRerandCiphertext (d n) pk ct` into a distinct
encryption of the same bit, queries the Phase 2 decryption oracle once on it, and outputs
whether the reply equals `encSilentOption encBool (some true)`. -/
def elGamalBitRerandAdversary (d : ℕ → F.Desc) : CCA2Adversary :=
  maulAdversary (fun _ _ => false) (fun _ _ => true)
    (fun n pk ct => F.elGamalRerandCiphertext (d n) pk ct)
    (fun _ _ => encSilentOption encBool (some true))

/-- `elGamalBitRerandAdversary` is strict oracle PPT whenever `d` is computable in polynomial
time. -/
theorem isPPT_elGamalBitRerandAdversary {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (F.elGamalBitRerandAdversary d).IsPPT := by
  have _ := F.computableInPolyTime_elGamalRerandCiphertext
  exact isPPT_maulAdversary (.const false) (.const true) (by realize_ppt) (.const _)

private theorem elGamalBitRerand_conditions
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc}
    {decrypt : ℕ → List Bool → List Bool → Option Bool} {n : ℕ}
    (hq : 3 ≤ F.order (d n))
    (hcorr : ∀ keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support,
      ∀ (b : Bool), ∀ ct ∈ (ProbComp.eval
        (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 b)).support,
        decrypt n keys.2 ct = some b)
    (bit : Bool) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem F.encodeBit d n keys.1
        (if bit then true else false))).support) :
    F.elGamalRerandCiphertext (d n) keys.1 ct ≠ ct ∧
      (encSilentOption encBool (decrypt n keys.2 (F.elGamalRerandCiphertext (d n) keys.1 ct)) =
        encSilentOption encBool (some true) ↔ bit = true) := by
  have hct' : ct ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 bit)).support := by
    cases bit <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hct
  obtain ⟨hne, hmem'⟩ := F.elGamalRerandCiphertext_mem_support_elGamalEncryptProb hmem F.encodeBit
    d n hq hkeys (F.encodeBit_eq_encode_bitElement (d n) bit) hct'
  rw [hcorr keys hkeys bit _ hmem']
  exact ⟨hne, by simp only [EmbeddingLike.apply_eq_iff_eq, Option.some.injEq]⟩

/-- **World `bit` of the canonical bit 1CCA game against bit ElGamal outputs `bit`** under any
`Option Bool` decryptor correct on honest bit-ElGamal ciphertexts (in groups of order `≥ 3`). -/
theorem eval_cca2Game_elGamalBitRerandAdversary
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    {decrypt : ℕ → List Bool → List Bool → Option Bool} {n : ℕ}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hq : 3 ≤ F.order (d n))
    (hcorr : ∀ keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support,
      ∀ (b : Bool), ∀ ct ∈ (ProbComp.eval
        (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 b)).support,
        decrypt n keys.2 ct = some b)
    (bit : Bool) :
    ProbComp.eval (cca2Game encBool (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem F.encodeBit d) decrypt
      (F.elGamalBitRerandAdversary d) bit n) =
      PMF.pure bit :=
  eval_cca2GameOn_maulAdversary (fun _ _ => rfl) fun _ hkeys _ hct =>
    F.elGamalBitRerand_conditions hmem hq hcorr bit hkeys hct

/-- **`elGamalBitRerandAdversary` has canonical 1CCA advantage `1`** against bit ElGamal under
any `Option Bool` decryptor correct on honest bit-ElGamal ciphertexts (in groups of order `≥ 3`). -/
theorem advantage_cca2Game_elGamalBitRerandAdversary
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    {decrypt : ℕ → List Bool → List Bool → Option Bool} {n : ℕ}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hq : 3 ≤ F.order (d n))
    (hcorr : ∀ keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support,
      ∀ (b : Bool), ∀ ct ∈ (ProbComp.eval
        (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 b)).support,
        decrypt n keys.2 ct = some b) :
    Game.advantage
      (ProbComp.eval (cca2Game encBool (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb isElem F.encodeBit d) decrypt
        (F.elGamalBitRerandAdversary d) false n))
      (ProbComp.eval (cca2Game encBool (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb isElem F.encodeBit d) decrypt
        (F.elGamalBitRerandAdversary d) true n)) =
      1 := by
  rw [F.eval_cca2Game_elGamalBitRerandAdversary hmem hq hcorr false,
    F.eval_cca2Game_elGamalBitRerandAdversary hmem hq hcorr true, Game.advantage_pure_false_left]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Bit ElGamal is not 1CCA secure for any correct `Option Bool` decryptor** ([BonehShoup2023],
Exercise 12.1, p. 512, specialized to bit messages `0` and `g` via `encodeBit`): for every
prime-order group family `F`, polynomial-time group family `d`, subgroup membership predicate
`isElem`, and `Option Bool` decryptor `decrypt` correct on honest
`elGamalEncryptProb isElem F.encodeBit d` ciphertexts, the scheme fails canonical
`Encryption.INDCCA2`. -/
theorem not_indcca2_elGamalBitEncryptProb_of_correct
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    {decrypt : ℕ → List Bool → List Bool → Option Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hcorr : ∀ n, ∀ keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support,
      ∀ (b : Bool), ∀ ct ∈ (ProbComp.eval
        (F.elGamalEncryptProb isElem F.encodeBit d n keys.1 b)).support,
        decrypt n keys.2 ct = some b) :
    ¬ INDCCA2 (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem F.encodeBit d) decrypt := by
  intro hcca
  by_cases h2 : ∃ᶠ n in Filter.atTop, F.order (d n) = 2
  · let A : Encryption.Adversary :=
      { choose := fun _ pk => pure ⟨⟨false, true⟩, pk⟩
        guess := fun n _ ct => pure (dropDelimited ct == F.encodeBit (d n) false) }
    have hA : A.IsPPT :=
      ⟨by realize_ppt [A], by
        have _ := F.computableInPolyTime_encodeBit
        realize_ppt [A]⟩
    have hworld (n : ℕ) (hq2 : F.order (d n) = 2) (bit : Bool) :
        ProbComp.eval (gameOn (fun _ _ _ _ => true) (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb isElem F.encodeBit d) A bit n) = PMF.pure bit := by
      have hsupp {r : ℕ} (hr : r ∈ (ProbComp.eval (F.sampleNonzeroExp n (d n))).support) :
          r = 1 := by
        obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n (d n) hr
        omega
      have h2g : F.generator (d n) + F.generator (d n) = 0 := by
        have h : ((1 + 1 : ℕ) : ZMod (F.order (d n))) • F.generator (d n) = 0 := by
          rw [show 1 + 1 = F.order (d n) by omega, ZMod.natCast_self, zero_smul]
        simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul] using h
      simp only [gameOn, elGamalKeyGenProb, elGamalEncryptProb, A,
        encodeElGamalPublicKey_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, ↓reduceIte]
      refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_const _ _)
      simp only [F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha,
        ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun b hb => ?_).trans (PMF.bind_const _ _)
      cases bit <;>
        simp only [hsupp ha, hsupp hb, Bool.false_eq_true, ↓reduceIte,
          dropDelimited_encProd_encBits, F.encodeBit_eq_encode_bitElement, bitElement,
          F.encodeElGamalEncrypt_encode, elGamalEncrypt, ElGamal.encrypt, Nat.cast_one, one_smul,
          add_zero, h2g, beq_self_eq_true,
          beq_false_of_ne ((F.encode_injective (d n)).ne (F.generator_ne_zero _))]
    exact not_negligible_of_frequently_ge one_ne_zero
      (h2.mono fun n hq2 => by
        dsimp only
        rw [hworld n hq2 false, hworld n hq2 true, Game.advantage_pure_false_left]
        simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, le_rfl])
      (hcca.indcpa A hA)
  · rw [Filter.not_frequently] at h2
    exact not_negligible_of_eventually_eq_one
      (h2.mono fun n hne2 =>
        F.advantage_cca2Game_elGamalBitRerandAdversary hmem
          (by
            have := (F.prime_order (d n)).two_le
            omega)
          (hcorr n))
      (hcca (F.elGamalBitRerandAdversary d) (F.isPPT_elGamalBitRerandAdversary hd))

/-- **Bit ElGamal is not 1CCA secure** ([BonehShoup2023], Exercise 12.1, p. 512, for the bit
messages `0` and `g` of `encodeBit` with canonical bit decryptor `elGamalBitDecryptOpt d`): for
every prime-order group family `F`, subgroup membership predicate `isElem`, and polynomial-time
group family `d`, the scheme `(elGamalKeyGenProb d, elGamalEncryptProb isElem encodeBit d)`, which
is IND-CPA secure under DDH (`DDH.indcpa_elGamalBitEncryptProb`), fails canonical
`Encryption.INDCCA2`. For `3 ≤ F.order (d n)`, `elGamalBitRerandAdversary d` achieves 1CCA
advantage `1`, while infinitely many order-`2` parameters already break `Encryption.INDCPA`. -/
theorem not_indcca2_elGamalBitEncryptProb
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ¬ INDCCA2 (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem F.encodeBit d)
      (F.elGamalBitDecryptOpt d) :=
  F.not_indcca2_elGamalBitEncryptProb_of_correct hmem hd fun n _ hkeys b _ hct =>
    F.elGamalBitDecryptOpt_elGamalEncryptProb hmem d n hkeys b hct

/-- **Bit ElGamal is not CCA secure** in the canonical interleaved multi-challenge sense of
[BonehShoup2023], Attack Game 12.1 and Definition 12.1 (pp. 467-468) with `elGamalBitDecryptOpt d`:
by `INDCCA2InterleavedOn.indcca2On`, from `not_indcca2_elGamalBitEncryptProb`. -/
theorem not_indcca2Interleaved_elGamalBitEncryptProb
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ¬ INDCCA2Interleaved (F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem F.encodeBit d)
      (F.elGamalBitDecryptOpt d) :=
  fun h => F.not_indcca2_elGamalBitEncryptProb hmem hd h.indcca2On

/-- **Group-element ElGamal is not 1CCA secure** ([BonehShoup2023], Exercise 12.1, p. 512): for a
polynomial-time group family `d`, subgroup membership predicate `isElem`, and any admissibility
predicate `valid` that admits the encoded pair `(0, g)` under every honest public key (in
particular any predicate admitting all pairs of group elements, the message space of Exercise
11.5), the scheme `(elGamalKeyGenProb d, elGamalEncryptProb isElem (fun _ m => m) d,
elGamalDecryptOpt d)` fails `Encryption.INDCCA2On valid encBits encBits`. -/
theorem not_indcca2On_elGamalGroupEncryptProb
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n u, valid n (encProd F.encDesc encBits (d n, u)) (F.encode (d n) 0)
      (F.encode (d n) (F.generator (d n))) = true) :
    ¬ INDCCA2On valid encBits encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem (fun _ m => m) d) (F.elGamalDecryptOpt d) := by
  have _ := F.computableInPolyTime_encodeBit
  have hmsg (b : Bool) :
      ComputableInPolyTime (fun n => F.encodeBit (d n) b) encUnary encBits := by
    realize_ppt
  refine F.not_indcca2On_elGamalEncryptProb hmem (.snd F.encDesc encBits) hd (hmsg false)
    (hmsg true) (fun n u => ?_) fun n =>
      ⟨_, _, F.encodeBit_eq_encode_bitElement (d n) false,
        F.encodeBit_eq_encode_bitElement (d n) true,
        (F.bitElement_injective (d n)).ne Bool.false_ne_true⟩
  simpa only [encodeBit_eq_encode_bitElement, bitElement, Bool.false_eq_true, ↓reduceIte] using
    hvalid n u

/-- **Group-element ElGamal is not CCA secure** in the interleaved multi-challenge sense of
[BonehShoup2023], Attack Game 12.1 and Definition 12.1 (pp. 467-468), under the hypotheses of
`not_indcca2On_elGamalGroupEncryptProb`. -/
theorem not_indcca2InterleavedOn_elGamalGroupEncryptProb
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {d : ℕ → F.Desc}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n u, valid n (encProd F.encDesc encBits (d n, u)) (F.encode (d n) 0)
      (F.encode (d n) (F.generator (d n))) = true) :
    ¬ INDCCA2InterleavedOn valid encBits encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem (fun _ m => m) d) (F.elGamalDecryptOpt d) :=
  fun h => F.not_indcca2On_elGamalGroupEncryptProb hmem hd hvalid h.indcca2On

end Cslib.Crypto.PrimeOrderGroupFamily
