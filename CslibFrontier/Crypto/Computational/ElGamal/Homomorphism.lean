/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Homomorphism of Multiplicative ElGamal and Equivalence of Semantic Security with DDH

Multiplicative ElGamal ([BonehShoup2023], Exercise 11.5, printed p. 459) encrypts a group element
`m : F.Carrier d` under public key `u = α • g` as `(v, e) = (β • g, β • u + m)` (written additively
on `F.Carrier d`, matching `CslibFrontier/Crypto/Computational/ElGamal.lean`) and decrypts `(v, e)`
to `e - α • v`. This module formalizes parts (b) and (c) of Exercise 11.5:

1. **Homomorphic ciphertext combination ([BonehShoup2023], Exercise 11.5(c), p. 459):**
   Adding two algebraic ciphertexts on `F.Carrier d × F.Carrier d` adds both their plaintexts and
   their randomness exponents (`elGamalEncrypt_add`), and decryption is a homomorphism
   (`elGamalDecrypt_add`). On encoded ciphertexts, `elGamalAddCiphertext` applies `F.add` to the two
   framed components in polynomial time (`computableInPolyTime_elGamalAddCiphertext`). Combining any
   two ciphertexts in the support of `elGamalEncryptProb` under an honest public key decrypts to
   `encode (m₁ + m₂)` unconditionally (`elGamalDecryptDet_elGamalAddCiphertext`), and lies in the
   support of `elGamalEncryptProb` for `m₁ + m₂` whenever the combined ephemeral component is
   non-identity (`elGamalAddCiphertext_mem_support_elGamalEncryptProb`).

2. **Semantic security implies DDH ([BonehShoup2023], Exercise 11.5(b), p. 459):**
   Given a word-level DDH distinguisher `W` and group schedule `d : ℕ → F.Desc`, the two-stage
   adversary `ddhWordToElGamalAdversary d W` samples `c ← F.sampleExp n (d n)`, submits the
   challenge pair `(encode 0, encode (c • g))` with saved state `pk`, and runs `W` on `(d n, u, v,
   e)`. In world `false`, the unused draw `c` drops out and `(u, v, e) = (α • g, β • g,
   (α * β) • g)` reproduces `ddhRealGame` (`ddhRealGame_eq_elGamalGroupCPAGameOn_false`). In world
   `true`, `e = (α * β) • g + c • g` is within statistical distance `1 / 2 ^ n` of a uniform group
   element (`ddhRandomGame`, `advantage_elGamalGroupCPAGameOn_true_ddhRandomGame_le`), and within
   `4 * (F.order (d n))⁻¹ + 5 / 2 ^ n` in the native `Encryption.gameOn` experiment
   (`advantage_ddhGame_le_gameOn`, adding `2 * (F.order (d n))⁻¹ + 2 / 2 ^ n` in each world for
   `elGamalKeyGenProb` and `elGamalEncryptProb`). Through `ddh_iff_encoded` (with negligible
   inverse order discharged directly from `INDCPAOn` via a unit-exponent distinguisher), semantic
   security therefore implies `F.DDH` (`ddh_of_indcpaOn_elGamalGroupEncryptProb`), yielding the
   two-sided characterization `indcpaOn_elGamalGroupEncryptProb_iff_ddh` over a
   `DecodablePrimeOrderGroupFamily`. Here each public group `F.Carrier (d n)` carries a constant
   effective-length function (§2.3.2, Definition 2.9 and Example 2.13(4), pp. 30-31; Attack Game
   11.1 and Definition 11.3(2), pp. 436-438), so `elGamalGroupValid` admits every encoded
   group-element pair, including `(encode 0, encode (c • g))` when serialized wire lengths differ,
   rather than requiring equal serialized bit lengths. The equivalence is asymptotic; the exact
   forward `2ε` bound of Exercise 11.5(a) remains open. Callers obtain `¬ DDH → ¬ INDCPAOn` via `mt`
   (`mt (F.indcpaOn_elGamalGroupEncryptProb_iff_ddh hd).mp`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalAddCiphertext`: polynomial-time componentwise addition
  of encoded multiplicative ElGamal ciphertexts ([BonehShoup2023], Exercise 11.5(c), p. 459).
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhWordToElGamalAdversary`: chosen-plaintext adversary
  reducing word-level DDH to group-element multiplicative ElGamal IND-CPA ([BonehShoup2023],
  Exercise 11.5(b), p. 459).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt_add`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecrypt_add`: algebraic homomorphisms of ElGamal
  encryption and decryption.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_elGamalAddCiphertext`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalAddCiphertext_encodeElGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalAddCiphertext_mem_support_elGamalEncryptProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecryptDet_elGamalAddCiphertext`: polynomial-time
  word-level homomorphism, support closure on `elGamalEncryptProb`, and decryption correctness
  ([BonehShoup2023], Exercise 11.5(c), p. 459).
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhWordToElGamalAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhGame_le_gameOn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddh_of_indcpaOn_elGamalGroupEncryptProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.indcpaOn_elGamalGroupEncryptProb_iff_ddh`: uniform
  strict-PPT certificate, native `Encryption.gameOn` bound, and equivalence between native
  `INDCPAOn` security and DDH ([BonehShoup2023], Exercise 11.5(a)–(b), p. 459).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.5(a)–(c) (printed p. 459).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-! ### Multiplicative homomorphism ([BonehShoup2023], Exercise 11.5(c)) -/

/-- **Algebraic homomorphism of multiplicative ElGamal encryption** ([BonehShoup2023],
Exercise 11.5(c), p. 459, written additively): componentwise addition of two ciphertexts under the
same public key `u` yields the encryption of `m₁ + m₂` with randomness `β₁ + β₂`. -/
theorem elGamalEncrypt_add (d : F.Desc) (u m₁ m₂ : F.Carrier d)
    (β₁ β₂ : ZMod (F.order d)) :
    F.elGamalEncrypt d u m₁ β₁ + F.elGamalEncrypt d u m₂ β₂ =
      F.elGamalEncrypt d u (m₁ + m₂) (β₁ + β₂) :=
  ElGamal.encrypt_add (F.generator d) u m₁ m₂ β₁ β₂

/-- **Algebraic homomorphism of multiplicative ElGamal decryption** ([BonehShoup2023],
Exercise 11.5(c), p. 459, written additively): decrypting the sum of two ciphertexts equals the sum
of their decryptions. -/
theorem elGamalDecrypt_add (d : F.Desc) (α : ZMod (F.order d))
    (ct₁ ct₂ : F.Carrier d × F.Carrier d) :
    F.elGamalDecrypt d α (ct₁ + ct₂) =
      F.elGamalDecrypt d α ct₁ + F.elGamalDecrypt d α ct₂ :=
  ElGamal.decrypt_add α ct₁ ct₂

/-- Word-level homomorphic ciphertext combination for multiplicative ElGamal ([BonehShoup2023],
Exercise 11.5(c), p. 459): add both framed group-element components of `ct₁` and `ct₂` using
`F.add`. -/
@[expose] def elGamalAddCiphertext (d : F.Desc) (ct₁ ct₂ : List Bool) : List Bool :=
  encProd encBits encBits
    (F.add (d, undelimit ct₁, undelimit ct₂), F.add (d, dropDelimited ct₁, dropDelimited ct₂))

/-- On encoded group elements, `elGamalAddCiphertext` adds both ciphertext components in
`F.Carrier d`. -/
theorem elGamalAddCiphertext_encode (d : F.Desc) (v₁ e₁ v₂ e₂ : F.Carrier d) :
    F.elGamalAddCiphertext d
      (encProd encBits encBits (F.encode d v₁, F.encode d e₁))
      (encProd encBits encBits (F.encode d v₂, F.encode d e₂)) =
      encProd encBits encBits (F.encode d (v₁ + v₂), F.encode d (e₁ + e₂)) := by
  simp only [elGamalAddCiphertext, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    F.add_encode]

/-- `elGamalAddCiphertext` is computable in polynomial time. -/
theorem computableInPolyTime_elGamalAddCiphertext :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.elGamalAddCiphertext p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
  realize_ppt [elGamalAddCiphertext]

/-- **Word-level encryption homomorphism** ([BonehShoup2023], Exercise 11.5(c), p. 459): combining
two `encodeElGamalEncrypt` ciphertexts under `encode u` with exponents `b₁, b₂ : ℕ` yields the
`encodeElGamalEncrypt` ciphertext for `m₁ + m₂` with exponent `b₁ + b₂`. -/
theorem elGamalAddCiphertext_encodeElGamalEncrypt (d : F.Desc) (u m₁ m₂ : F.Carrier d)
    (b₁ b₂ : ℕ) :
    F.elGamalAddCiphertext d
      (encProd encBits encBits (F.encodeElGamalEncrypt (d, F.encode d u, F.encode d m₁, b₁)))
      (encProd encBits encBits (F.encodeElGamalEncrypt (d, F.encode d u, F.encode d m₂, b₂))) =
      encProd encBits encBits
        (F.encodeElGamalEncrypt (d, F.encode d u, F.encode d (m₁ + m₂), b₁ + b₂)) := by
  simp only [encodeElGamalEncrypt_encode, elGamalAddCiphertext_encode, ← Prod.fst_add,
    ← Prod.snd_add, elGamalEncrypt_add, Nat.cast_add]

/-- **Homomorphic support closure on `elGamalEncryptProb`** ([BonehShoup2023], Exercise 11.5(c),
p. 459): for any honest key pair `(pk, sk)` in the support of `elGamalKeyGenProb d n` and any
ciphertexts `ct₁`, `ct₂` in the supports of `elGamalEncryptProb isElem` for `encode m₁` and
`encode m₂` whose combined ephemeral component is non-identity (`hnc`),
`elGamalAddCiphertext (d n) ct₁ ct₂` lies in the support of `elGamalEncryptProb isElem` for
`encode (m₁ + m₂)`. -/
theorem elGamalAddCiphertext_mem_support_elGamalEncryptProb
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {m₁ m₂ : F.Carrier (d n)} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) m₁))).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) m₂))).support)
    (hnc : F.add (d n, undelimit ct₁, undelimit ct₂) ≠ F.encode (d n) 0) :
    F.elGamalAddCiphertext (d n) ct₁ ct₂ ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1
        (F.encode (d n) (m₁ + m₂)))).support := by
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  simp only [elGamalEncryptProb, hpk, ↓reduceIte] at hct₁ hct₂ ⊢
  supp_cases hct₁ with ⟨b₁, _, rfl⟩
  supp_cases hct₂ with ⟨b₂, _, rfl⟩
  have hmod_ne : (b₁ + b₂) % F.order (d n) ≠ 0 := by
    intro h0
    apply hnc
    simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits,
      encodeElGamalPublicKey_eq_encode, encodeElGamalEncrypt_encode, elGamalEncrypt,
      ElGamal.encrypt, F.add_encode, ← add_smul, ← Nat.cast_add]
    rw [← ZMod.natCast_mod (b₁ + b₂) (F.order (d n)), h0, Nat.cast_zero, zero_smul]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, dropDelimited_encProd_encBits, encodeElGamalPublicKey_eq_encode]
  refine ⟨(b₁ + b₂) % F.order (d n),
    (F.mem_support_sampleNonzeroExp_iff n (d n)).mpr
      ⟨Nat.pos_of_ne_zero hmod_ne, Nat.mod_lt _ (F.prime_order (d n)).pos⟩, ?_⟩
  rw [F.elGamalAddCiphertext_encodeElGamalEncrypt]
  simp only [encodeElGamalEncrypt_encode, ZMod.natCast_mod]

/-- **Decryption of homomorphically combined `elGamalEncryptProb` ciphertexts**
([BonehShoup2023], Exercise 11.5(c), p. 459): for any honest key pair `(pk, sk)` and honest
encryptions `ct₁`, `ct₂` of `encode m₁`, `encode m₂`, decrypting
`elGamalAddCiphertext (d n) ct₁ ct₂` recovers `encode (m₁ + m₂)` unconditionally (even when
ephemeral exponents cancel modulo `F.order (d n)`). -/
theorem elGamalDecryptDet_elGamalAddCiphertext
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support)
    {m₁ m₂ : F.Carrier (d n)} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) m₁))).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval
      (F.elGamalEncryptProb isElem (fun _ x => x) d n keys.1 (F.encode (d n) m₂))).support) :
    F.elGamalDecryptDet d n keys.2 (F.elGamalAddCiphertext (d n) ct₁ ct₂) =
      F.encode (d n) (m₁ + m₂) := by
  have hpk := F.isWellFormedElGamalPublicKey_elGamalKeyGenProb hmem d n hkeys
  supp_cases hkeys [elGamalKeyGenProb] with ⟨a, _, rfl⟩
  simp only [elGamalEncryptProb, hpk, ↓reduceIte] at hct₁ hct₂
  supp_cases hct₁ with ⟨b₁, _, rfl⟩
  supp_cases hct₂ with ⟨b₂, _, rfl⟩
  simp only [dropDelimited_encProd_encBits, encodeElGamalPublicKey_eq_encode,
    F.elGamalAddCiphertext_encodeElGamalEncrypt, elGamalDecryptDet, ofBits_encNat]
  rw [← encodeElGamalPublicKey_eq_encode, ← Prod.mk.eta (p := F.encodeElGamalEncrypt _)]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  exact F.decodeElGamal_encodeElGamalEncrypt (d n) a (b₁ + b₂) (m₁ + m₂)

/-! ### Semantic security implies DDH ([BonehShoup2023], Exercise 11.5(b)) -/

/-- Chosen-plaintext adversary reducing word-level DDH to group-element multiplicative ElGamal
([BonehShoup2023], Exercise 11.5(b), p. 459): for group schedule `d : ℕ → F.Desc` and word-level DDH
distinguisher `W`, `choose` samples `c ← F.sampleExp n (d n)` and submits
`(encode 0, encode (c • g))` with saved state `pk`, and `guess` runs `W` on `(d n, u, v, e)` where
`u = dropDelimited pk`, `v = undelimit ct`, and `e = dropDelimited ct`. -/
noncomputable def ddhWordToElGamalAdversary (d : ℕ → F.Desc)
    (W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) :
    Encryption.WordAdversary where
  choose n pk := do
    let c ← F.sampleExp n (d n)
    return
      { msg₀ := F.encode (d n) 0,
        msg₁ := F.smul (d n, c, F.encode (d n) (F.generator (d n))), state := pk }
  guess n pk ct :=
    W n (d n, dropDelimited pk, undelimit ct, dropDelimited ct)

/-- `ddhWordToElGamalAdversary` is uniform strict PPT whenever `d` is computable in polynomial time
and `W` is uniform strict PPT. -/
theorem isPPT_ddhWordToElGamalAdversary {d : ℕ → F.Desc}
    {W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hW : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
      encBool (fun x => W x.1 x.2)) :
    (F.ddhWordToElGamalAdversary d W).IsPPT :=
  ⟨by realize_ppt [ddhWordToElGamalAdversary], by realize_ppt [ddhWordToElGamalAdversary]⟩

/-- In world `false` (`m₀ = 0`), `ddhWordToElGamalAdversary` ignores its sampled exponent `c` and
passes `(α • g, β • g, (α * β) • g)` to `W`, matching `ddhRealGame` with zero sampling loss. -/
private theorem ddhRealGame_eq_elGamalGroupCPAGameOn_false
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc)
    (W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    F.ddhRealGame (fun m => PMF.pure (d m))
      (fun m d' u v w => W m (d', F.encode d' u, F.encode d' v, F.encode d' w)) n =
      F.elGamalGroupCPAGameOn valid (fun m => PMF.pure (d m))
        (F.ddhWordToElGamalAdversary d W) false n := by
  simp only [ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment, elGamalGroupCPAGameOn,
    elGamalMsgCPAGameOn, ddhWordToElGamalAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  simp only [F.smul_encode, hvalid, ↓reduceIte, F.add_encode, add_zero,
    dropDelimited_encProd_encBits, undelimit_encProd_encBits, PMF.bind_const]

/-- In world `true` (`m₁ = c • g`), `ddhWordToElGamalAdversary` masks `(α * β) • g` by `c • g` for
`c ← F.sampleExp n (d n)`, matching `ddhRandomGame` within statistical distance `1 / 2 ^ n`. -/
private theorem advantage_elGamalGroupCPAGameOn_true_ddhRandomGame_le
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc)
    (W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    Game.advantage
      (F.elGamalGroupCPAGameOn valid (fun m => PMF.pure (d m))
        (F.ddhWordToElGamalAdversary d W) true n)
      (F.ddhRandomGame (fun m => PMF.pure (d m))
        (fun m d' u v w => W m (d', F.encode d' u, F.encode d' v, F.encode d' w)) n) ≤
      1 / 2 ^ n := by
  simp only [elGamalGroupCPAGameOn, elGamalMsgCPAGameOn, ddhRandomGame_eq,
    Game.withSetup_pure, eval_ddhRandomExperiment, ddhWordToElGamalAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, ↓reduceIte]
  peel_binds α
  simp only [F.smul_encode, hvalid, ↓reduceIte, F.add_encode,
    dropDelimited_encProd_encBits, undelimit_encProd_encBits]
  peel_binds β
  have hmask := F.uniform_smul_generator_add (d n) ((α * β) • F.generator (d n)) fun z =>
    ProbComp.eval (W n (d n, F.encode (d n) (α • F.generator (d n)),
      F.encode (d n) (β • F.generator (d n)), F.encode (d n) z))
  rw [← hmask]
  simp only [add_comm ((α * β) • F.generator (d n))]
  exact F.advantage_bind_sampleExp_le n (d n) fun γ => ProbComp.eval
    (W n (d n, F.encode (d n) (α • F.generator (d n)),
      F.encode (d n) (β • F.generator (d n)),
      F.encode (d n) (γ • F.generator (d n) + (α * β) • F.generator (d n))))

/-- **Quantitative reduction from word-level DDH to native `Encryption.gameOn`** (after
[BonehShoup2023], Exercise 11.5(b), p. 459; this step bounds DDH advantage with
`4 * (F.order (d n))⁻¹ + 5 / 2 ^ n` nonzero-exponent and fair-coin sampling slack rather than
stating the asymptotic contrapositive): on a parameterized group family `d : ℕ → F.Desc`, DDH
advantage is at most the native CPA advantage of `ddhWordToElGamalAdversary d W` plus
`4 * (F.order (d n))⁻¹ + 5 / 2 ^ n`. -/
theorem advantage_ddhGame_le_gameOn
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc)
    (W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    Game.advantage
      (F.ddhRealGame (fun m => PMF.pure (d m))
        (fun m d' u v w => W m (d', F.encode d' u, F.encode d' v, F.encode d' w)) n)
      (F.ddhRandomGame (fun m => PMF.pure (d m))
        (fun m d' u v w => W m (d', F.encode d' u, F.encode d' v, F.encode d' w)) n) ≤
      Game.advantage
        (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb isElem (fun _ m => m) d)
          (F.ddhWordToElGamalAdversary d W) false n))
        (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb isElem (fun _ m => m) d)
          (F.ddhWordToElGamalAdversary d W) true n)) +
      (4 * (F.order (d n) : ℝ≥0)⁻¹ + 5 / 2 ^ n) := by
  let adv := F.ddhWordToElGamalAdversary d W
  rw [F.ddhRealGame_eq_elGamalGroupCPAGameOn_false valid d W n hvalid]
  game_trans using
    [F.advantage_gameOn_elGamalMsgCPAGameOn_le isElem hmem valid (fun _ m => m) d adv false n,
      le_rfl,
      F.advantage_gameOn_elGamalMsgCPAGameOn_le isElem hmem valid (fun _ m => m) d adv true n,
      F.advantage_elGamalGroupCPAGameOn_true_ddhRandomGame_le valid d W n hvalid]

/-- Strict-PPT unit-exponent distinguisher against group-element ElGamal submitting `(0, g)` and
checking whether `v = g` and `e = u + g`. -/
private def elGamalUnitExpGroupAdversary (d : ℕ → F.Desc) : Encryption.WordAdversary where
  choose n pk := pure
    { msg₀ := F.encode (d n) 0, msg₁ := F.encode (d n) (F.generator (d n)), state := pk }
  guess n pk ct := pure <|
    decide (undelimit ct = F.encode (d n) (F.generator (d n))) &&
    decide (dropDelimited ct =
      F.add (d n, dropDelimited pk, F.encode (d n) (F.generator (d n))))

private theorem isPPT_elGamalUnitExpGroupAdversary {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (F.elGamalUnitExpGroupAdversary d).IsPPT := by
  have _ : ComputableInPolyTime (fun n => F.encode (d n) 0) encUnary encBits :=
    computableInPolyTime_encode_zero hd
  have _ := F.computableInPolyTime_add
  have _ := F.computableInPolyTime_generator
  exact ⟨by realize_ppt [elGamalUnitExpGroupAdversary],
    by realize_ppt [elGamalUnitExpGroupAdversary]⟩

private theorem eval_gameOn_unitExpGroup_false
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem (fun _ m => m) d)
      (F.elGamalUnitExpGroupAdversary d) false n) = PMF.pure false := by
  simp only [gameOn, elGamalKeyGenProb, elGamalEncryptProb, elGamalUnitExpGroupAdversary,
    encodeElGamalPublicKey_eq_encode, pmf_norm, Bool.false_eq_true, ↓reduceIte]
  refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_const _ _)
  simp only [F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha, hvalid,
    ↓reduceIte, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    encodeElGamalEncrypt_encode, elGamalEncrypt, ElGamal.encrypt, F.add_encode, add_zero,
    (F.encode_injective (d n)).eq_iff, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => congrArg PMF.pure ?_).trans
    (PMF.bind_const _ _)
  refine Bool.eq_false_iff.mpr fun h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hb1 : (b : ZMod (F.order (d n))) = 1 :=
    F.smul_generator_injective (d n) (by simpa only [one_smul] using h.1)
  have heq := h.2
  rw [hb1, one_smul] at heq
  exact F.generator_ne_zero (d n) (add_eq_left.mp heq.symm)

private theorem eval_gameOn_unitExpGroup_true
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem (fun _ m => m) d)
      (F.elGamalUnitExpGroupAdversary d) true n) =
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
        PMF.pure (decide ((b : ZMod (F.order (d n))) = 1)) := by
  simp only [gameOn, elGamalKeyGenProb, elGamalEncryptProb, elGamalUnitExpGroupAdversary,
    encodeElGamalPublicKey_eq_encode, pmf_norm, ↓reduceIte]
  refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_const _ _)
  simp only [F.isWellFormedElGamalPublicKey_of_mem_sampleNonzeroExp hmem n (d n) ha, hvalid,
    ↓reduceIte, dropDelimited_encProd_encBits, undelimit_encProd_encBits,
    encodeElGamalEncrypt_encode, elGamalEncrypt, ElGamal.encrypt, F.add_encode,
    (F.encode_injective (d n)).eq_iff, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => F.smul_generator_injective (d n) (by simpa only [one_smul] using h.1)
  · rintro hb
    simp [hb]

private theorem inv_order_le_advantage_unitExpGroup
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (d : ℕ → F.Desc) (n : ℕ)
    (hvalid : ∀ u m₀ m₁ : F.Carrier (d n),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true) :
    (F.order (d n) : ℝ≥0)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb isElem (fun _ m => m) d)
          (F.elGamalUnitExpGroupAdversary d) false n))
        (ProbComp.eval (gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb isElem (fun _ m => m) d)
          (F.elGamalUnitExpGroupAdversary d) true n)) + 1 / 2 ^ n := by
  rw [F.eval_gameOn_unitExpGroup_false hmem valid d n hvalid, Game.advantage_pure_false_left,
    F.eval_gameOn_unitExpGroup_true hmem valid d n hvalid]
  exact F.inv_order_le_succProbability_sampleNonzeroExp_eq_one_add n (d n)

/-- **Native `INDCPAOn` security of group-element multiplicative ElGamal implies DDH**
([BonehShoup2023], Exercise 11.5(b), p. 459): for a polynomial-time group description family
`d : ℕ → F.Desc`, subgroup membership predicate `isElem`, and any admissibility predicate `valid`
admitting all pairs of encoded group elements at `d n`, `INDCPAOn valid encBits
(F.elGamalKeyGenProb d) (F.elGamalEncryptProb isElem (fun _ m => m) d)` implies
`F.DDH (fun n => PMF.pure (d n))` (without needing a decoder for `F.encDesc` or
`DecodablePrimeOrderGroupFamily`). Admitting every encoded group-element pair, so the reduction's
`(encode 0, encode (c • g))` is valid even when serialized wire lengths differ, models Attack Game
11.1 and Definition 11.3(2) (pp. 436-438) under a constant effective-length function on each public
group `F.Carrier (d n)` (§2.3.2, Definition 2.9 and Example 2.13(4), pp. 30-31), as opposed to
equality of serialized bit lengths. Callers obtain `¬ DDH → ¬ INDCPAOn` via `mt`. -/
theorem ddh_of_indcpaOn_elGamalGroupEncryptProb
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n (u m₀ m₁ : F.Carrier (d n)),
      valid n (encProd F.encDesc encBits (d n, F.encode (d n) u))
        (F.encode (d n) m₀) (F.encode (d n) m₁) = true)
    (hcpa : INDCPAOn valid encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb isElem (fun _ m => m) d)) :
    F.DDH (fun n => PMF.pure (d n)) := by
  have hunit := hcpa _ (F.isPPT_elGamalUnitExpGroupAdversary hd)
  have hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ := by
    negligible using fun n => F.inv_order_le_advantage_unitExpGroup hmem valid d n (hvalid n)
  rw [F.ddh_iff_encoded]
  intro W hW
  have _ := hcpa _ (F.isPPT_ddhWordToElGamalAdversary hd hW)
  negligible using fun n => F.advantage_ddhGame_le_gameOn isElem hmem valid d W n (hvalid n)

end PrimeOrderGroupFamily

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- **Native `Encryption.INDCPAOn` security of group-element multiplicative ElGamal is equivalent
to DDH** ([BonehShoup2023], Exercise 11.5(a)-(b), p. 459): for any `DecodablePrimeOrderGroupFamily`
and polynomial-time group description family `d : ℕ → F.Desc`, `(F.elGamalKeyGenProb d,
F.elGamalEncryptProb F.isElem (fun _ m => m) d)` satisfies `INDCPAOn (F.elGamalGroupValid d)
encBits` if and only if `F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))` holds. Here
`elGamalGroupValid` accepts every pair of encoded elements of `F.Carrier (d n)`, modeling Attack
Game 11.1 and Definition 11.3(2) (pp. 436-438) under a constant effective-length function on each
public group (§2.3.2, Definition 2.9 and Example 2.13(4), pp. 30-31), so
`(encode 0, encode (c • g))` is admissible in the reverse reduction even when serialized wire
lengths differ, rather than requiring equal serialized bit lengths. This equivalence is asymptotic;
the exact concrete forward bound `2ε` of Exercise 11.5(a) remains open. When DDH fails in `d`,
multiplicative ElGamal is not semantically secure
(`mt (F.indcpaOn_elGamalGroupEncryptProb_iff_ddh hd).mp`). -/
theorem indcpaOn_elGamalGroupEncryptProb_iff_ddh {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPAOn (F.elGamalGroupValid d) encBits (F.elGamalKeyGenProb d)
        (F.elGamalEncryptProb F.isElem (fun _ m => m) d) ↔
      F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)) :=
  ⟨F.toPrimeOrderGroupFamily.ddh_of_indcpaOn_elGamalGroupEncryptProb F.isElem_eq_true_iff hd
      fun _ _ m₀ m₁ => by simp only [elGamalGroupValid, F.isElem_encode, Bool.and_self],
   fun hDDH => DDH.indcpaOn_elGamalGroupEncryptProb hDDH hd⟩

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
