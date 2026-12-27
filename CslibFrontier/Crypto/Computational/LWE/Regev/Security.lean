/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Computational.LWE.Regev
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Generated-key Regev security from decision LWE

The serialized Regev encryption program validates positive sample count `0 < m`, positive modulus
width `0 < w`, and exact canonical public-key bit length `m * (n + 1) * w` (the fixed-width
row-major encoding of `Matrix.toBinary`), then samples `m` fair coins and writes the `n + 1`
ciphertext residues with `w` bits each; empty, zero-sample, width-zero, truncated, and
trailing-padded public-key words are rejected with `pure []`. Key generation is the shared
serialized LWE key generator `LWE.keyGenSerialized`, whose public word maps an exact decision-LWE
sample through `LWE.clampPublicWord` to exclude the degenerate all-zero public matrix, and
`Regev.decryptSerialized` validates `0 < w`, `secretWord.length = n * w`, and
`ciphertextWord.length = (n + 1) * w` before rounding the inner-product residue with `(1, -t)` to
`some μ` in polynomial time (returning `none` on width zero or any bit-length mismatch).

## Scope and source deviations

The typed scheme in [Regev2009, Section 5] and [Peikert2016, Section 5.2.1] operates on vectors
and matrices over `ℤ_q` without specifying bit-level wire framing or malformed-word handling.
Beyond the typed sources (alongside the power-of-two modulus `2 ^ w` and centered-binomial error
law `LWE.noiseLaw`), `LWE.keyGenSerialized` applies a distributional `A = 0` clamp to the fixed
publicly known fallback pair `(LWE.clampPublicWord n m w [], LWE.secretSerialized n w [1])` (which
is nonzero when `0 < m` and `0 < w`, zero-error and non-confidential for `0 < n`, adds `0 < n` to
generated-key decryption correctness, and still replaces `inputs.secret` when `m = 0 ∨ w = 0`).
Separately, as bit-level wire-length checks, `Regev.encryptSerialized` rejects empty, zero-sample
(`m = 0`), width-zero (`w = 0`), and non-canonically sized public-key words with `pure []` rather
than zero-padding or truncating (while still accepting canonical-length all-zero public-key words),
and `Regev.decryptSerialized` returns `Option Bool` (`none` when `w = 0`, `secretWord.length ≠
n * w`, or `ciphertextWord.length ≠ (n + 1) * w`).

All honest programs are strict PPT / polynomial-time. For single-challenge IND-CPA, the reduction
`lweDistinguisher` pre-composes `Encryption.keyDistinguisher` with `LWE.clampPublicWord` to match
`LWE.keyGenSerialized` as one uniform strict PPT distinguisher to decision LWE with loss two, and
the remaining statistical term is the leftover-hash bound `sqrt(2 ^ ((n + 1) * w) / 2 ^ m)` of
`Regev.challengeGame_uniform_advantage_le` and
`Regev.lorGame_clampPublicMatrix_uniform_advantage_le` ([Regev2009, Section 5];
[Peikert2016, Section 5.2.1]). For adaptive `Q`-query left-or-right security
(`Encryption.LoRAdversary`, `lorGameSerialized`), both the per-bit reductions
`lorDistinguisherSerialized` (pre-composing `Encryption.lorDistinguisher` with
`LWE.clampPublicWord` to match `Regev.lorDistinguisher` on `LWE.clampPublicMatrix`) and the single
hidden-bit reduction `lorLweDistinguisher` (pre-composing `Encryption.lorKeyDistinguisher` with
`LWE.clampPublicWord`) are uniform strict PPT whenever `Q` is polynomial-time computable
(`isPPT_lorDistinguisherSerialized`, `isPPT_lorLweDistinguisher`), yielding asymptotic `Q`-query
left-or-right security under `DecisionLWE` (`lorIndCPA_of_decisionLWE`).

## Main definitions

* `Regev.serializeCiphertext`, `Regev.decodeCiphertext`: canonical ciphertext words and total
  decoder.
* `Regev.encryptWithCoinsSerialized`, `Regev.encryptSerialized`, `Regev.decryptResidue`,
  `Regev.decryptSerialized`: word-level encryption and decryption.
* `Regev.lweDistinguisher`: the uniform single-challenge hidden-bit reduction.
* `Regev.typedAdversary`: a word-level adversary at one parameter, as a typed two-stage adversary
  on public matrices and ciphertexts through their canonical encodings.
* `Regev.hidingError`: the explicit statistical term.
* `Regev.typedLoRAdversary`, `Regev.lorDistinguisherSerialized`, `Regev.lorLweDistinguisher`,
  `Regev.lorGameSerialized`, `Regev.LoRINDCPA`: word-level adaptive `Q`-query left-or-right
  experiments, `DecisionLWE` reductions, and asymptotic security notion over
  `Encryption.LoRAdversary`.

## Main results

* `Regev.decodeCiphertext_serializeCiphertext`, `Regev.encryptWithCoinsSerialized_eq`,
  `Regev.eval_encryptSerialized_toBinary`, `Regev.decryptSerialized_eq`,
  `Regev.keyGenSerialized_encryptSerialized_correct`: exact bridges to typed encryption and
  decryption, and zero-error decryption correctness.
* `Regev.isPPTOn_encryptSerialized`, `Regev.computableInPolyTime_decryptSerialized`,
  `Regev.isPPT_lweDistinguisher`, `Regev.isPPT_lorDistinguisherSerialized`,
  `Regev.isPPT_lorLweDistinguisher`: native polynomial-time / strict PPT certificates.
* `Regev.advantage_publicKeyGame_realEnsemble_le`, `Regev.indCPA_publicKeyGame_of_decisionLWE`:
  single-challenge concrete bound and security on the abstract key law `LWE.realEnsemble`, for an
  arbitrary modular error law.
* `Regev.advantage_game_le`, `Regev.indCPA_of_decisionLWE`: single-challenge concrete bound and
  IND-CPA under decision LWE with an eventual entropy margin.
* `Regev.lorGameSerialized_advantage_le`, `Regev.lorGameSerialized_advantage_le_two_mul`,
  `Regev.lorIndCPA_of_decisionLWE`: adaptive `Q`-query concrete bounds and asymptotic
  left-or-right security under decision LWE.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
* [C. Peikert, *A Decade of Lattice Cryptography*, Section 5.2.1][Peikert2016]
-/

@[expose] public section

namespace Cslib.Crypto.Regev

open Probability BitString Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- Canonical ciphertext words: `n + 1` residues, `w` low-order-first bits each. -/
def serializeCiphertext {n w : ℕ} (c : Ciphertext n w) : List Bool :=
  Cslib.Matrix.toBinary (Matrix.of fun _ : Fin 1 => c)

/-- Total ciphertext decoder reading `n + 1` residue words of width `w`, padding absent bits with
zero. -/
def decodeCiphertext (n w : ℕ) (word : List Bool) : Ciphertext n w :=
  Cslib.Matrix.ofBinary 1 (n + 1) w word 0

/-- Canonical ciphertext words roundtrip through `decodeCiphertext`. -/
@[simp] theorem decodeCiphertext_serializeCiphertext {n w : ℕ} (c : Ciphertext n w) :
    decodeCiphertext n w (serializeCiphertext c) = c :=
  congrArg (fun M => M 0) (Cslib.Matrix.ofBinary_toBinary (Matrix.of fun _ : Fin 1 => c))

/-- A serialized ciphertext has exact bit length `(n + 1) * w`. -/
@[simp] theorem length_serializeCiphertext {n w : ℕ} (c : Ciphertext n w) :
    (serializeCiphertext c).length = (n + 1) * w := by
  simpa only [serializeCiphertext, Nat.one_mul] using
    Cslib.Matrix.length_toBinary (Matrix.of fun _ : Fin 1 => c)

/-- Column `j` of `xᵀ A + (μ * 2 ^ (w - 1), 0, …, 0)`, read from an arbitrary public word and
arbitrary coins, as a canonical residue. -/
def encryptEntry (n m w : ℕ) (publicWord : List Bool) (message : Bool) (coins : List Bool)
    (j : ℕ) : ℕ :=
  (((List.range m).map fun r =>
      if coins.getD r false then Cslib.Matrix.binaryEntry (n + 1) w publicWord r j else 0).sum +
    if j = 0 then message.toNat * 2 ^ (w - 1) else 0) % 2 ^ w

/-- Compute every ciphertext bit from the public word, the message and the coins. -/
def encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : List Bool) : List Bool :=
  (List.range (n + 1)).flatMap fun j => lowBits w (encryptEntry n m w publicWord message coins j)

/-- Sample `m` fair coins and run the word encryption when `0 < m`, `0 < w`, and `publicWord` has
exact canonical bit length `m * (n + 1) * w`; reject empty, zero-sample, width-zero, or
non-canonically sized public-key words with `pure []` (a library-hardening deviation beyond the
typed presentation of [Regev2009, Section 5] and [Peikert2016, Section 5.2.1]). -/
noncomputable def encryptSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp (List Bool) :=
  if 0 < m ∧ 0 < w ∧ publicWord.length = m * (n + 1) * w then do
    let coins ← OracleComp.replicate m (ProbComp.uniform Bool)
    return encryptWithCoinsSerialized n m w publicWord message coins
  else
    return []

private theorem encryptSerialized_zero_samples (n w : ℕ) (publicWord : List Bool)
    (message : Bool) :
    encryptSerialized n 0 w publicWord message = pure [] := by
  simp [encryptSerialized]

/-- A computed entry is the canonical residue of the typed ciphertext entry. -/
theorem encryptEntry_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : List Bool) (j : Fin (n + 1)) :
    encryptEntry n m w publicWord message coins j.val =
      (encryptWithCoins (Cslib.Matrix.ofBinary m (n + 1) w publicWord) message
        (fun r => coins.getD r.val false) j).val := by
  unfold encryptEntry
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_add, Nat.cast_sum, encryptWithCoins, Pi.add_apply,
    Matrix.vecMul, dotProduct, coinVector]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (by by_cases hj : j = 0 <;> simp [hj, LWE.encodeBit])
  rw [Cslib.Matrix.ofBinary_apply]
  cases coins.getD r.val false <;> simp

/-- The word encryption is the typed encryption of the decoded public matrix and coins. -/
theorem encryptWithCoinsSerialized_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : List Bool) :
    encryptWithCoinsSerialized n m w publicWord message coins = serializeCiphertext
      (encryptWithCoins (Cslib.Matrix.ofBinary m (n + 1) w publicWord) message
        (fun r => coins.getD r.val false)) := by
  unfold encryptWithCoinsSerialized serializeCiphertext
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn, encryptEntry_eq,
    Matrix.of_apply, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- On canonical public words with `0 < m` samples, the word encryption has the typed encryption
law. -/
theorem eval_encryptSerialized_toBinary {n m w : ℕ} (hm : 0 < m) (A : PublicKey n m w)
    (message : Bool) :
    ProbComp.eval (encryptSerialized n m w (Cslib.Matrix.toBinary A) message) =
      (ProbComp.eval (encrypt A message)).map serializeCiphertext := by
  by_cases hw : 0 < w
  · have hcond :
        0 < m ∧ 0 < w ∧ (Cslib.Matrix.toBinary A).length = m * (n + 1) * w :=
      ⟨hm, hw, Cslib.Matrix.length_toBinary A⟩
    rw [encryptSerialized, ite_eq_left hcond, eval_encrypt, PMF.map_comp,
      ← PMF.pi_uniformOfFintype]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate,
      ProbComp.eval_uniform, PMF.bind_map, Function.comp_def, encryptWithCoinsSerialized_eq,
      Cslib.Matrix.ofBinary_toBinary]
    congr 1 with x : 1
    simp [List.getD_eq_getElem?_getD]
  · have hw0 : w = 0 := Nat.eq_zero_of_not_pos hw
    subst hw0
    have hser : (serializeCiphertext : Ciphertext n 0 → List Bool) = fun _ => [] :=
      funext fun c => List.eq_nil_of_length_eq_zero (by simp)
    rw [eval_encrypt, hser, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
    simp [encryptSerialized]

/-- Every serialized ciphertext produced by `encryptWithCoinsSerialized` has exact bit length
`(n + 1) * w`. -/
@[simp] theorem length_encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool)
    (message : Bool) (coins : List Bool) :
    (encryptWithCoinsSerialized n m w publicWord message coins).length = (n + 1) * w := by
  rw [encryptWithCoinsSerialized_eq, length_serializeCiphertext]

/-- Every ciphertext in the support of `encryptSerialized n m w publicWord message` on a
canonically sized public word with `0 < m` samples has exact bit length `(n + 1) * w`. -/
theorem length_of_mem_support_encryptSerialized {n m w : ℕ} {publicWord : List Bool}
    {message : Bool} {c : List Bool} (hm : 0 < m) (hpk : publicWord.length = m * (n + 1) * w)
    (hc : c ∈ (ProbComp.eval (encryptSerialized n m w publicWord message)).support) :
    c.length = (n + 1) * w := by
  by_cases hw : 0 < w
  · have hcond : 0 < m ∧ 0 < w ∧ publicWord.length = m * (n + 1) * w := ⟨hm, hw, hpk⟩
    rw [encryptSerialized, ite_eq_left hcond] at hc
    supp_cases hc [] with ⟨coins, -, rfl⟩
    exact length_encryptWithCoinsSerialized n m w publicWord message coins
  · have hw0 : w = 0 := Nat.eq_zero_of_not_pos hw
    subst hw0
    have hc0 : c = [] := by simpa [encryptSerialized] using hc
    simp [hc0]

/-- Compute the canonical residue of `c ⬝ᵥ (1, -t)` modulo `2 ^ w` from raw secret and ciphertext
words using signed binary subtraction. -/
def decryptResidue (n w : ℕ) (secretWord ciphertextWord : List Bool) : ℕ :=
  LWE.secretProductResidue n w 0 secretWord ciphertextWord

/-- At width zero, the Regev decryption residue is zero. -/
@[simp] theorem decryptResidue_zero (n : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue n 0 secretWord ciphertextWord = 0 := by
  simp [decryptResidue]

/-- Decrypt a serialized Regev ciphertext word under a serialized secret word by validating `0 < w`,
`secretWord.length = n * w`, and `ciphertextWord.length = (n + 1) * w` and rounding
`decryptResidue` via `LWE.decodeResidue`; return `none` on width zero or any bit-length mismatch (a
library-hardening deviation beyond the typed presentation of [Regev2009, Section 5] and
[Peikert2016, Section 5.2.1]). -/
def decryptSerialized (n w : ℕ) (secretWord ciphertextWord : List Bool) : Option Bool :=
  if 0 < w ∧ secretWord.length = n * w ∧ ciphertextWord.length = (n + 1) * w then
    some (LWE.decodeResidue w (decryptResidue n w secretWord ciphertextWord))
  else
    none

/-- Signed word arithmetic computes the canonical residue of `c ⬝ᵥ (1, -t)` on the decoded secret
and ciphertext. -/
theorem decryptResidue_eq (n w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue n w secretWord ciphertextWord =
      (decodeCiphertext n w ciphertextWord ⬝ᵥ
        LWE.secretVector (LWE.decodeSecret n w secretWord)).val :=
  LWE.secretProductResidue_eq_dotProduct n w (0 : Fin 1) secretWord ciphertextWord

/-- Serialized Regev decryption returns `some` of typed `Regev.decrypt` on canonically sized secret
and ciphertext words at positive modulus width `0 < w`, and `none` otherwise. -/
theorem decryptSerialized_eq (n w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptSerialized n w secretWord ciphertextWord =
      if 0 < w ∧ secretWord.length = n * w ∧ ciphertextWord.length = (n + 1) * w then
        some (decrypt (LWE.decodeSecret n w secretWord) (decodeCiphertext n w ciphertextWord))
      else
        none := by
  simp only [decryptSerialized, decrypt, LWE.decode, decryptResidue_eq]

/-- Canonical secret and ciphertext words decrypt to `some (decrypt secret ciphertext)` at positive
modulus width `0 < w`, and to `none` at `w = 0`. -/
@[simp] theorem decryptSerialized_serialize {n w : ℕ} (secret : Fin n → ZMod (2 ^ w))
    (ciphertext : Ciphertext n w) :
    decryptSerialized n w (LWE.serializeSecret secret) (serializeCiphertext ciphertext) =
      if 0 < w then some (decrypt secret ciphertext) else none := by
  simp [decryptSerialized_eq]

/-- Every key pair generated by `LWE.keyGenSerialized` in positive dimension `0 < n` with `0 < m`
samples and `0 < w` modulus width and every supported ciphertext of `Regev.encryptSerialized`
decrypt to `some μ` with zero error when `4 * (m * η) < 2 ^ w`. -/
theorem keyGenSerialized_encryptSerialized_correct {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : 0 < w) (hmargin : 4 * (m * η) < 2 ^ w) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support) (μ : Bool)
    {ciphertext : List Bool}
    (hc : ciphertext ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ)).support) :
    decryptSerialized n w keys.2 ciphertext = some μ := by
  supp_cases hkeys [LWE.eval_keyGenSerialized] with ⟨typedKeys, htypedKeys, rfl⟩
  supp_cases hc [LWE.serializePublicMatrix, eval_encryptSerialized_toBinary hm] with
    ⟨typedCiphertext, htypedCiphertext, rfl⟩
  rw [decryptSerialized_serialize, ite_eq_left hw]
  exact congrArg some (keyGen_encrypt_correct hn hw hmargin htypedKeys μ htypedCiphertext)

variable {α : Type} {input : α ↪ List Bool} {n m w j : α → ℕ}

/-- One ciphertext entry is polynomial-time in the dimensions, the public word and the coins. -/
@[fun_prop]
theorem computableInPolyTime_encryptEntry
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encBits)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => encryptEntry (n a) (m a) (w a) (publicWord a) (message a) (coins a) (j a))
      input encNat := by
  realize_ppt [encryptEntry]

/-- The word encryption is polynomial-time on arbitrary public words and coins, charging the
complete ciphertext output. -/
@[fun_prop]
theorem computableInPolyTime_encryptWithCoinsSerialized
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime
      (fun a => encryptWithCoinsSerialized (n a) (m a) (w a) (publicWord a) (message a)
        (coins a)) input encBits := by
  realize_ppt [encryptWithCoinsSerialized]

/-- The complete encryption program is strict PPT on arbitrary public words and messages. -/
@[fun_prop]
theorem isPPTOn_encryptSerialized {publicWord : α → List Bool} {message : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool) :
    IsPPTOn input encBits
      (fun a => encryptSerialized (n a) (m a) (w a) (publicWord a) (message a)) := by
  realize_ppt [encryptSerialized]

/-- Compute the Regev decryption residue `c ⬝ᵥ (1, -t)` modulo `2 ^ w` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decryptResidue
    {secretWord ciphertextWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptResidue (n a) (w a) (secretWord a) (ciphertextWord a))
      input encNat := by
  fun_prop [decryptResidue]

/-- Serialized Regev decryption is computable in polynomial time on arbitrary secret and
ciphertext words. -/
@[fun_prop]
theorem computableInPolyTime_decryptSerialized
    {secretWord ciphertextWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptSerialized (n a) (w a) (secretWord a) (ciphertextWord a))
      input (encOption encBool) := by
  realize_ppt [decryptSerialized]

/-- The single-challenge leftover-hash term `sqrt(2 ^ ((n + 1) * w) / 2 ^ m)`. -/
noncomputable def hidingError (n m w : ℕ) : ℝ≥0 :=
  NNReal.sqrt ((2 : ℝ≥0) ^ ((n + 1) * w) / 2 ^ m)

/-- The uniform hidden-bit reduction running the actual word encryption on the nonzero-clamped
public word matching `LWE.keyGenSerialized`. -/
noncomputable def lweDistinguisher (n m w : ℕ → ℕ) (adversary : Encryption.Adversary) :
    Distinguisher :=
  fun security pk =>
    Encryption.keyDistinguisher
      (fun security => encryptSerialized (n security) (m security) (w security))
      adversary security (LWE.clampPublicWord (n security) (m security) (w security) pk)

/-- Efficient dimensions make the reduction one uniform strict PPT distinguisher. -/
theorem isPPT_lweDistinguisher {n m w : ℕ → ℕ} {adversary : Encryption.Adversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hadversary : adversary.IsPPT) : IsPPT encBool (lweDistinguisher n m w adversary) := by
  have hkd : IsPPT encBool (Encryption.keyDistinguisher
      (fun security => encryptSerialized (n security) (m security) (w security)) adversary) :=
    Encryption.isPPT_keyDistinguisher (by realize_ppt) hadversary
  exact hkd.on.preprocess
    (prepare := fun p : ℕ × List Bool =>
      (p.1, LWE.clampPublicWord (n p.1) (m p.1) (w p.1) p.2))
    (by fun_prop)

/-- The word-level adversary at parameter `security` as a typed two-stage adversary: it reads the
public matrix through `Matrix.toBinary` and the challenge ciphertext through
`serializeCiphertext`. -/
noncomputable def typedAdversary {n m w : ℕ} (adversary : Encryption.Adversary) (security : ℕ) :
    TwoStage (PublicKey n m w) (MessagePair Bool) (Ciphertext n w) Bool (List Bool) where
  choose A := (adversary.toTwoStage security).choose (Cslib.Matrix.toBinary A)
  guess state c := (adversary.toTwoStage security).guess state (serializeCiphertext c)

/-- Under the uniform decision-LWE ensemble with `0 < m security` samples, the word experiment is
the typed single-challenge experiment of `typedAdversary`. -/
theorem publicKeyGame_uniformEnsemble (n m w : ℕ → ℕ) (adversary : Encryption.Adversary)
    (bit : Bool) (security : ℕ) (hm : 0 < m security) :
    Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
      (fun k => encryptSerialized (n k) (m k) (w k)) adversary bit security =
        challengeGame (PMF.uniformOfFintype (PublicKey (n security) (m security) (w security)))
          (typedAdversary adversary security) bit := by
  cases bit <;>
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, LWE.uniformEnsemble,
      challengeGame, Game.withSetup, lrExperiment, typedAdversary,
      Encryption.AdversaryOf.toTwoStage,
      MessagePair.select_false, MessagePair.select_true, Bool.false_eq_true, ↓reduceIte,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_bind,
      ProbComp.eval_map, eval_encryptSerialized_toBinary hm]

/-- Under the uniform ensemble, the advantage is at most the leftover-hash term. -/
theorem advantage_uniformEnsemble_le (n m w : ℕ → ℕ) (adversary : Encryption.Adversary)
    (security : ℕ) :
    Game.advantage
      (Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
          hidingError (n security) (m security) (w security) := by
  by_cases hm : 0 < m security
  · apply NNReal.coe_le_coe.mp
    rw [publicKeyGame_uniformEnsemble n m w adversary false security hm,
      publicKeyGame_uniformEnsemble n m w adversary true security hm]
    simpa only [hidingError, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using
      challengeGame_uniform_advantage_le _
  · have hm0 : m security = 0 := Nat.eq_zero_of_not_pos hm
    have heq : Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security =
        Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security := by
      simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, hm0,
        encryptSerialized_zero_samples, ↓reduceIte]
    rw [heq]
    simp only [Game.advantage, nnDist_self, zero_le]

/-- Single-challenge IND-CPA bound on the abstract key law `LWE.realEnsemble` for an arbitrary
modular error law `noise`: the `Encryption.publicKeyGame` advantage is at most twice the
`DecisionLWE` advantage of `Encryption.keyDistinguisher` plus `hidingError`. No efficiency is
needed. -/
theorem advantage_publicKeyGame_realEnsemble_le (n m w : ℕ → ℕ)
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) (adversary : Encryption.Adversary) (security : ℕ) :
    Game.advantage
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
      2 * Game.advantage
          (distinguishingGame (LWE.realEnsemble n m w noise security)
            (Encryption.keyDistinguisher
              (fun k => encryptSerialized (n k) (m k) (w k)) adversary security))
          (distinguishingGame (LWE.uniformEnsemble n m w security)
            (Encryption.keyDistinguisher
              (fun k => encryptSerialized (n k) (m k) (w k)) adversary security)) +
        hidingError (n security) (m security) (w security) :=
  (Encryption.advantage_publicKeyGame_le _ (LWE.uniformEnsemble n m w security)
    _ adversary security).trans
    (add_le_add le_rfl (advantage_uniformEnsemble_le n m w adversary security))

private theorem publicKeyGame_clampedUniformEnsemble (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) (bit : Bool) (security : ℕ) (hm : 0 < m security) :
    Encryption.publicKeyGame
      ((LWE.uniformEnsemble n m w security).map
        (LWE.clampPublicWord (n security) (m security) (w security)))
      (fun k => encryptSerialized (n k) (m k) (w k)) adversary bit security =
        challengeGame
          ((PMF.uniformOfFintype (PublicKey (n security) (m security) (w security))).map
            (LWE.clampPublicMatrix (n security) (m security) (w security)))
          (typedAdversary adversary security) bit := by
  cases bit <;>
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, LWE.uniformEnsemble,
      challengeGame, Game.withSetup, lrExperiment, typedAdversary,
      Encryption.AdversaryOf.toTwoStage, MessagePair.select_false, MessagePair.select_true,
      Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.map_comp, PMF.bind_map,
      Function.comp_def, LWE.clampPublicWord_toBinary, ProbComp.eval_bind, ProbComp.eval_map,
      eval_encryptSerialized_toBinary hm]

/-- One uniform reduction bounds the actual IND-CPA advantage by twice its decision-LWE
advantage plus the leftover-hash term. No efficiency is needed for this inequality. -/
theorem advantage_game_le (n m w η : ℕ → ℕ) (adversary : Encryption.Adversary) (security : ℕ) :
    Encryption.advantage
      (Encryption.game (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary) security ≤
      2 * Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweDistinguisher n m w adversary security))
        (distinguishingGame (LWE.uniformEnsemble n m w security)
          (lweDistinguisher n m w adversary security)) +
        hidingError (n security) (m security) (w security) := by
  have huniform :
      Game.advantage
        (Encryption.publicKeyGame
          ((LWE.uniformEnsemble n m w security).map
            (LWE.clampPublicWord (n security) (m security) (w security)))
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
        (Encryption.publicKeyGame
          ((LWE.uniformEnsemble n m w security).map
            (LWE.clampPublicWord (n security) (m security) (w security)))
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
        hidingError (n security) (m security) (w security) := by
    by_cases hm : 0 < m security
    · apply NNReal.coe_le_coe.mp
      rw [publicKeyGame_clampedUniformEnsemble n m w adversary false security hm,
        publicKeyGame_clampedUniformEnsemble n m w adversary true security hm,
        ← lorGame_ofChallenge, ← lorGame_ofChallenge]
      simpa only [hidingError, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
        Nat.cast_one, one_mul] using
        lorGame_clampPublicMatrix_uniform_advantage_le 1
          (LoRAdversary.ofChallenge (typedAdversary adversary security))
    · have hm0 : m security = 0 := Nat.eq_zero_of_not_pos hm
      have heq :
          Encryption.publicKeyGame
            ((LWE.uniformEnsemble n m w security).map
              (LWE.clampPublicWord (n security) (m security) (w security)))
            (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security =
          Encryption.publicKeyGame
            ((LWE.uniformEnsemble n m w security).map
              (LWE.clampPublicWord (n security) (m security) (w security)))
            (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security := by
        simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, hm0,
          encryptSerialized_zero_samples, ↓reduceIte]
      rw [heq]
      simp only [Game.advantage, nnDist_self, zero_le]
  rw [Encryption.advantage, Encryption.eval_game_eq_publicKeyGame,
    Encryption.eval_game_eq_publicKeyGame, LWE.eval_keyGenSerialized_publicWord]
  refine (Encryption.advantage_publicKeyGame_le _
    ((LWE.uniformEnsemble n m w security).map
      (LWE.clampPublicWord (n security) (m security) (w security)))
    _ adversary security).trans ?_
  simpa only [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def,
    lweDistinguisher] using add_le_add le_rfl huniform

open Filter in
/-- Single-challenge IND-CPA security on the abstract key law: for an arbitrary modular error law
`noise`, the `Encryption.publicKeyGame` advantage over `LWE.realEnsemble` (a `PMF` key law, not a
`ProbComp` key generator as in `Encryption.INDCPA`) is negligible under `DecisionLWE`, for
efficient dimensions with an eventual entropy surplus of twice the security parameter. -/
theorem indCPA_publicKeyGame_of_decisionLWE {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w noise)
    (adversary : Encryption.Adversary) (hadversary : adversary.IsPPT) :
    Negligible fun security => Game.advantage
      (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) := by
  have hsource := hLWE.encoded
    (Encryption.keyDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) adversary)
    (Encryption.isPPT_keyDistinguisher (by realize_ppt) hadversary)
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError] using advantage_publicKeyGame_realEnsemble_le n m w noise adversary

open Filter in
/-- Regev encryption is IND-CPA secure under decision LWE for its exact centered-binomial error
law, for efficient dimensions with an eventual entropy surplus of twice the security parameter. -/
theorem indCPA_of_decisionLWE {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    Encryption.INDCPA (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (fun k => encryptSerialized (n k) (m k) (w k)) := by
  intro adversary hadversary
  have hsource := hLWE.encoded (lweDistinguisher n m w adversary)
    (isPPT_lweDistinguisher hn hm hw hadversary)
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError] using advantage_game_le n m w η adversary

/-! ### Adaptive multi-challenge left-or-right security -/

/-- View a stateful `Encryption.LoRAdversary` at security parameter `security` as a typed
`Regev.LoRAdversary` whose state `(state, transcript)` pairs the adversary's saved state word with
the reverse list of serialized challenge ciphertexts. -/
noncomputable def typedLoRAdversary {n m w : ℕ} (adversary : Encryption.LoRAdversary)
    (security : ℕ) : LoRAdversary n m w (List Bool × List (List Bool)) where
  start A := (ProbComp.eval (adversary.start security (Cslib.Matrix.toBinary A))).map
    fun st₀ => (st₀, [])
  query st := (ProbComp.eval (adversary.query security st.1 st.2)).map
    fun choice => (choice.toMessagePair, (choice.state, st.2))
  receive st c := (st.1, serializeCiphertext c :: st.2)
  guess st := ProbComp.eval (adversary.guess security st.1 st.2)

/-- The serialized `Q`-query decision-LWE distinguisher for challenge bit `bit`, pre-composing
`Encryption.lorDistinguisher` with `LWE.clampPublicWord` to match `LWE.keyGenSerialized`. -/
noncomputable def lorDistinguisherSerialized (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (bit : Bool) : Distinguisher :=
  fun security pk =>
    Encryption.lorDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary bit
      security (LWE.clampPublicWord (n security) (m security) (w security) pk)

/-- The single uniform hidden-bit `DecisionLWE` distinguisher for `Q`-query left-or-right security:
clamp the public word via `LWE.clampPublicWord`, sample a random challenge bit `bit`, run the
`Q`-query interaction with `bit`, and output `guess ^^ bit`. -/
noncomputable def lorLweDistinguisher (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) : Distinguisher :=
  fun security pk =>
    Encryption.lorKeyDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary
      security (LWE.clampPublicWord (n security) (m security) (w security) pk)

/-- The executable adaptive `Q`-query left-or-right experiment with generated LWE keys. -/
noncomputable abbrev lorGameSerialized (n m w η Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (bit : Bool) (security : ℕ) : ProbComp Bool :=
  Encryption.lorGame (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
    (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary bit security

private theorem lorDistinguisher_encryptSerialized_eq_of_samples_eq_zero (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) {security : ℕ} (hm0 : m security = 0) :
    Encryption.lorDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary
        false security =
      Encryption.lorDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary
        true security := by
  funext pk
  have hstep : Encryption.lorStepOn (fun _ _ _ _ => true)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary security pk false =
      Encryption.lorStepOn (fun _ _ _ _ => true)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary security pk true := by
    funext loopState
    simp only [Encryption.lorStepOn, hm0, encryptSerialized_zero_samples, ↓reduceIte]
  simp only [Encryption.lorDistinguisher, Encryption.lorDistinguisherOn, Encryption.lorRunOn, hstep]

private theorem eval_lorRun_encryptSerialized_toBinary (n m w : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) {security : ℕ} (hm : 0 < m security)
    (A : PublicKey (n security) (m security) (w security)) (bit : Bool) (q : ℕ)
    (loopState : List Bool × List (List Bool)) :
    ProbComp.eval (Encryption.lorRun (fun k => encryptSerialized (n k) (m k) (w k))
        adversary security (Cslib.Matrix.toBinary A) bit q loopState) =
      lorRun (m := m security) (fun μ => ProbComp.eval (encrypt A μ))
        (typedLoRAdversary adversary security) bit q loopState := by
  induction q generalizing loopState with
  | zero =>
    simp [Encryption.lorRun, Encryption.lorRunOn, lorRun]
  | succ q ih =>
    unfold Encryption.lorRun Encryption.lorRunOn
    rw [OracleComp.iterate_succ_bind]
    simp only [Encryption.lorStepOn, ↓reduceIte, lorRun, typedLoRAdversary,
      bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def, eval_encryptSerialized_toBinary hm]
    refine congrArg (PMF.bind _ ·) (funext fun choice => ?_)
    cases bit <;> exact congrArg (PMF.bind _ ·) (funext fun c =>
      ih (choice.state, serializeCiphertext c :: loopState.2))

/-- On canonical public-matrix words with `0 < m security` samples, `lorDistinguisherSerialized`
has the exact distribution of typed `Regev.lorDistinguisher` on the nonzero-clamped matrix
`LWE.clampPublicMatrix`. -/
theorem eval_lorDistinguisherSerialized_toBinary (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (bit : Bool) (security : ℕ) (hm : 0 < m security)
    (A : PublicKey (n security) (m security) (w security)) :
    ProbComp.eval (lorDistinguisherSerialized n m w Q adversary bit security
        (Cslib.Matrix.toBinary A)) =
      lorDistinguisher (Q security) (typedLoRAdversary adversary security) bit
        (LWE.clampPublicMatrix (n security) (m security) (w security) A) := by
  simp [lorDistinguisherSerialized, LWE.clampPublicWord_toBinary, Encryption.lorDistinguisher,
    Encryption.lorDistinguisherOn, eval_lorRun_encryptSerialized_toBinary n m w adversary hm,
    lorDistinguisher, lorGame, typedLoRAdversary, PMF.bind_map, Function.comp_def]

/-- On canonical public-matrix words with `0 < m security` samples, the hidden-bit reduction
`lorLweDistinguisher` draws a fair challenge bit `bit` and outputs the guess of typed
`Regev.lorDistinguisher` on the nonzero-clamped matrix at `bit`, XOR `bit`. -/
theorem eval_lorLweDistinguisher_toBinary (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (security : ℕ) (hm : 0 < m security)
    (A : PublicKey (n security) (m security) (w security)) :
    ProbComp.eval (lorLweDistinguisher n m w Q adversary security (Cslib.Matrix.toBinary A)) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (lorDistinguisher (Q security) (typedLoRAdversary adversary security) bit
          (LWE.clampPublicMatrix (n security) (m security) (w security) A)).map
            fun guess => guess ^^ bit := by
  simp [← eval_lorDistinguisherSerialized_toBinary n m w Q adversary _ security hm,
    lorDistinguisherSerialized, lorLweDistinguisher, Encryption.lorKeyDistinguisher,
    Encryption.lorKeyDistinguisherOn, ← PMF.bind_pure_comp]

/-- Under the real `DecisionLWE` ensemble with `0 < m security` samples,
`lorDistinguisherSerialized` realizes typed `Regev.lorDistinguisher` over the nonzero-clamped real
public-matrix law. -/
theorem distinguishingGame_realEnsemble_lorDistinguisherSerialized (n m w η Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (bit : Bool) (security : ℕ) (hm : 0 < m security) :
    distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (lorDistinguisherSerialized n m w Q adversary bit security) =
      ((LWE.publicMatrixLaw (n security) (m security)
          (LWE.noiseLaw (w security) (η security))).map
            (LWE.clampPublicMatrix (n security) (m security) (w security))).bind
        (lorDistinguisher (Q security) (typedLoRAdversary adversary security) bit) := by
  simp [distinguishingGame, Game.withSetup, LWE.realEnsemble, PMF.bind_map, Function.comp_def,
    eval_lorDistinguisherSerialized_toBinary n m w Q adversary bit security hm]

/-- Under the uniform `DecisionLWE` ensemble with `0 < m security` samples,
`lorDistinguisherSerialized` realizes typed `Regev.lorDistinguisher` over the nonzero-clamped
uniform public-matrix law. -/
theorem distinguishingGame_uniformEnsemble_lorDistinguisherSerialized (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (bit : Bool) (security : ℕ) (hm : 0 < m security) :
    distinguishingGame (LWE.uniformEnsemble n m w security)
        (lorDistinguisherSerialized n m w Q adversary bit security) =
      ((PMF.uniformOfFintype (PublicKey (n security) (m security) (w security))).map
          (LWE.clampPublicMatrix (n security) (m security) (w security))).bind
        (lorDistinguisher (Q security) (typedLoRAdversary adversary security) bit) := by
  simp [distinguishingGame, Game.withSetup, LWE.uniformEnsemble, PMF.bind_map, Function.comp_def,
    eval_lorDistinguisherSerialized_toBinary n m w Q adversary bit security hm]

/-- With `0 < m security` samples, evaluating `lorGameSerialized` matches typed `Regev.lorGame`
over the nonzero-clamped real public-matrix law on `typedLoRAdversary`. -/
theorem eval_lorGameSerialized (n m w η Q : ℕ → ℕ) (adversary : Encryption.LoRAdversary)
    (bit : Bool) (security : ℕ) (hm : 0 < m security) :
    ProbComp.eval (lorGameSerialized n m w η Q adversary bit security) =
      lorGame
        ((LWE.publicMatrixLaw (n security) (m security)
            (LWE.noiseLaw (w security) (η security))).map
          (LWE.clampPublicMatrix (n security) (m security) (w security)))
        (Q security) (typedLoRAdversary adversary security) bit := by
  rw [lorGameSerialized, Encryption.eval_lorGame_eq_distinguishingGame,
    LWE.eval_keyGenSerialized_publicWord]
  have hdist :
      distinguishingGame
        ((LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security).map
          (LWE.clampPublicWord (n security) (m security) (w security)))
        (Encryption.lorDistinguisher (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary
          bit security) =
      distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (lorDistinguisherSerialized n m w Q adversary bit security) := by
    simp [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def,
      lorDistinguisherSerialized]
  rw [hdist,
    distinguishingGame_realEnsemble_lorDistinguisherSerialized n m w η Q adversary bit security hm,
    ← lorGame_eq_bind_lorDistinguisher]

private theorem isPPTOn_encryptSerialized_keyed {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨security, pk, msg⟩ =>
        encryptSerialized (n security) (m security) (w security) pk msg) := by
  realize_ppt

/-- Parameterized strict PPT certificate for `lorDistinguisherSerialized` with a computed challenge
bit. -/
theorem isPPTOn_lorDistinguisherSerialized {n m w Q : ℕ → ℕ} {adversary : Encryption.LoRAdversary}
    {security : α → ℕ} {publicWord : α → List Bool} {bit : α → Bool}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT)
    (hsecurity : ComputableInPolyTime security input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool
      (fun a => lorDistinguisherSerialized n m w Q adversary (bit a)
        (security a) (publicWord a)) :=
  Encryption.isPPTOn_lorDistinguisher
    (isPPTOn_encryptSerialized_keyed hn hm hw)
    hQ hadversary hsecurity (by realize_ppt) hbit

/-- Efficient dimension and query-count schedules make `lorDistinguisherSerialized` one uniform
strict PPT distinguisher. -/
theorem isPPT_lorDistinguisherSerialized {n m w Q : ℕ → ℕ} {adversary : Encryption.LoRAdversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT) (bit : Bool) :
    IsPPT encBool (lorDistinguisherSerialized n m w Q adversary bit) :=
  isPPTOn_lorDistinguisherSerialized hn hm hw hQ hadversary
    (ComputableInPolyTime.fst encUnary encBits) (ComputableInPolyTime.snd encUnary encBits)
    (ComputableInPolyTime.const bit)

/-- Efficient dimension and query-count schedules make `lorLweDistinguisher` one uniform strict PPT
distinguisher. -/
theorem isPPT_lorLweDistinguisher {n m w Q : ℕ → ℕ} {adversary : Encryption.LoRAdversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hadversary : adversary.IsPPT) :
    IsPPT encBool (lorLweDistinguisher n m w Q adversary) := by
  have hkd : IsPPT encBool
      (Encryption.lorKeyDistinguisher
        (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary) :=
    Encryption.isPPT_lorKeyDistinguisher (isPPTOn_encryptSerialized_keyed hn hm hw) hQ hadversary
  exact hkd.on.preprocess
    (prepare := fun p : ℕ × List Bool =>
      (p.1, LWE.clampPublicWord (n p.1) (m p.1) (w p.1) p.2))
    (by fun_prop)

private theorem advantage_uniformEnsemble_lorDistinguisherSerialized_le (n m w Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (security : ℕ) :
    Game.advantage
      (distinguishingGame (LWE.uniformEnsemble n m w security)
        (lorDistinguisherSerialized n m w Q adversary false security))
      (distinguishingGame (LWE.uniformEnsemble n m w security)
        (lorDistinguisherSerialized n m w Q adversary true security)) ≤
      Q security * hidingError (n security) (m security) (w security) := by
  by_cases hm : 0 < m security
  · apply NNReal.coe_le_coe.mp
    simpa only [
      distinguishingGame_uniformEnsemble_lorDistinguisherSerialized n m w Q adversary _ security hm,
      ← lorGame_eq_bind_lorDistinguisher, hidingError, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using
      lorGame_clampPublicMatrix_uniform_advantage_le (Q security)
        (typedLoRAdversary adversary security)
  · have h0 : lorDistinguisherSerialized n m w Q adversary false security =
        lorDistinguisherSerialized n m w Q adversary true security :=
      funext fun pk => congrFun
        (lorDistinguisher_encryptSerialized_eq_of_samples_eq_zero n m w Q adversary
          (Nat.eq_zero_of_not_pos hm)) _
    rw [h0, Game.advantage_self]
    exact zero_le

/-- Concrete adaptive `Q`-query left-or-right security for `lorGameSerialized`: the advantage is at
most the sum of the `DecisionLWE` advantages of `lorDistinguisherSerialized` at `false` and `true`
plus `Q * hidingError`. -/
theorem lorGameSerialized_advantage_le (n m w η Q : ℕ → ℕ) (adversary : Encryption.LoRAdversary)
    (security : ℕ) :
    Game.advantage (ProbComp.eval (lorGameSerialized n m w η Q adversary false security))
        (ProbComp.eval (lorGameSerialized n m w η Q adversary true security)) ≤
      Game.advantage
          (distinguishingGame
            (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
            (lorDistinguisherSerialized n m w Q adversary false security))
          (distinguishingGame (LWE.uniformEnsemble n m w security)
            (lorDistinguisherSerialized n m w Q adversary false security)) +
        Game.advantage
          (distinguishingGame
            (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
            (lorDistinguisherSerialized n m w Q adversary true security))
          (distinguishingGame (LWE.uniformEnsemble n m w security)
            (lorDistinguisherSerialized n m w Q adversary true security)) +
        Q security * hidingError (n security) (m security) (w security) := by
  have hreal (bit : Bool) :
      ProbComp.eval (lorGameSerialized n m w η Q adversary bit security) =
        distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lorDistinguisherSerialized n m w Q adversary bit security) := by
    rw [lorGameSerialized, Encryption.eval_lorGame_eq_distinguishingGame,
      LWE.eval_keyGenSerialized_publicWord]
    simp [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def,
      lorDistinguisherSerialized]
  rw [hreal false, hreal true]
  game_trans using [le_rfl,
    advantage_uniformEnsemble_lorDistinguisherSerialized_le n m w Q adversary security, le_rfl]

/-- Concrete adaptive `Q`-query left-or-right security for `lorGameSerialized` via the single
hidden-bit reduction `lorLweDistinguisher`: the advantage is at most twice its `DecisionLWE`
advantage plus `Q * hidingError`. -/
theorem lorGameSerialized_advantage_le_two_mul (n m w η Q : ℕ → ℕ)
    (adversary : Encryption.LoRAdversary) (security : ℕ) :
    Game.advantage (ProbComp.eval (lorGameSerialized n m w η Q adversary false security))
        (ProbComp.eval (lorGameSerialized n m w η Q adversary true security)) ≤
      2 * Game.advantage
          (distinguishingGame
            (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
            (lorLweDistinguisher n m w Q adversary security))
          (distinguishingGame (LWE.uniformEnsemble n m w security)
            (lorLweDistinguisher n m w Q adversary security)) +
        Q security * hidingError (n security) (m security) (w security) := by
  have huniform :=
    advantage_uniformEnsemble_lorDistinguisherSerialized_le n m w Q adversary security
  rw [lorGameSerialized, Encryption.eval_lorGame_eq_distinguishingGame,
    Encryption.eval_lorGame_eq_distinguishingGame, LWE.eval_keyGenSerialized_publicWord]
  have hrep := Encryption.advantage_lorDistinguisher_le
    ((LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security).map
      (LWE.clampPublicWord (n security) (m security) (w security)))
    ((LWE.uniformEnsemble n m w security).map
      (LWE.clampPublicWord (n security) (m security) (w security)))
    (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary security
  have hdistK (D : PMF (List Bool)) :
      distinguishingGame (D.map (LWE.clampPublicWord (n security) (m security) (w security)))
        (Encryption.lorKeyDistinguisher
          (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary security) =
      distinguishingGame D (lorLweDistinguisher n m w Q adversary security) := by
    simp [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def, lorLweDistinguisher]
  have hdistB (bit : Bool) :
      distinguishingGame
        ((LWE.uniformEnsemble n m w security).map
          (LWE.clampPublicWord (n security) (m security) (w security)))
        (Encryption.lorDistinguisher
          (fun k => encryptSerialized (n k) (m k) (w k)) Q adversary bit security) =
      distinguishingGame (LWE.uniformEnsemble n m w security)
        (lorDistinguisherSerialized n m w Q adversary bit security) := by
    simp [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def,
      lorDistinguisherSerialized]
  rw [hdistK, hdistK, hdistB false, hdistB true] at hrep
  exact hrep.trans (add_le_add le_rfl huniform)

/-- Adaptive `Q`-query left-or-right IND-CPA security for serialized Regev encryption against all
uniform strict PPT `Encryption.LoRAdversary` adversaries. -/
abbrev LoRINDCPA (n m w η Q : ℕ → ℕ) : Prop :=
  Encryption.LoRINDCPA (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
    (fun k => encryptSerialized (n k) (m k) (w k)) Q

open Filter in
/-- Adaptive `Q`-query left-or-right security of serialized Regev encryption under `DecisionLWE`
for any polynomial-time query schedule `Q`. -/
theorem lorIndCPA_of_decisionLWE {n m w η Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    LoRINDCPA n m w η Q := by
  intro adversary hadversary
  have hsource := hLWE.encoded (lorLweDistinguisher n m w Q adversary)
    (isPPT_lorLweDistinguisher hn hm hw hQ hadversary)
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError] using lorGameSerialized_advantage_le_two_mul n m w η Q adversary

end Cslib.Crypto.Regev
