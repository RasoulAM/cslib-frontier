/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.PackBits
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generated-key dual-Regev IND-CPA security from decision LWE

Serializes `DualRegev` public keys `(A, u)` as the `(m + 1) × n` row-major matrix `[u; A]` and
ciphertexts `(b, c₀)` as the `(m + 1)`-entry row vector `(c₀, b)` modulo `2 ^ w`. This embeds
an `(m + 1)`-sample `DecisionLWE` matrix `M = [B * s + e | B]` directly into a challenge pair
`(pk, c)`: columns `1..n` of `M` supply `(u; A)` and column `0` shifted at coordinate `0` by
`μ * 2 ^ (w - 1)` supplies `(c₀, b)`.

## Scope and source deviations

The typed scheme in [GentryPeikertVaikuntanathan2008, Section 7.1] and [Peikert2016, Section 5.2.2]
operates on typed vectors and matrices without specifying bit-level wire framing or degenerate
zero-key handling. Beyond the typed sources (alongside the binary secret, power-of-two modulus
`2 ^ w`, and centered-binomial error law `LWE.noiseLaw`), the serialized scheme applies three
library-hardening guards:

* `DualRegev.keyGenSerialized` validates `0 < n ∧ 0 < m ∧ 0 < w` (returning `([], [])` otherwise),
  samples a nonzero binary secret `e ∈ {0, 1}^m \ {0}` via `ProbComp.sampleModNat (2 * m + 3)` and
  a nonzero syndrome `u ∈ (ZMod (2 ^ w))^n \ {0}` via `ProbComp.sampleModNat (n * w + m + 3)`, and
  solves for the pivot row of `A` so `eᵀ A = u`. Every supported key pair in positive dimensions
  has a nonzero secret and a nonzero syndrome.
* `DualRegev.encryptSerialized` validates `DualRegev.validPublicKeyWord` (`0 < n`, `0 < m`,
  `0 < w`, exact bit length `(m + 1) * n * w`, and a nonzero leading `n * w`-bit syndrome),
  failing closed to `pure []` on empty, degenerate, wrong-length, or zero-syndrome public keys.
* `DualRegev.decryptSerialized` returns `Option Bool`, validating `DualRegev.validSecretWord`
  (`0 < m`, exact length `m`, and at least one `true` bit) and `DualRegev.validCiphertextWord`
  (`0 < m`, `0 < w`, and exact length `(m + 1) * w`), and failing closed to `none` on any
  malformed, empty, all-zero-secret, width-zero, or suffix-padded input.

Under `DecisionLWE` with `m + 1` samples and error distribution `LWE.noiseLaw w η`, conditioning on
nonzero secrets and nonzero syndromes together with `DualRegev.dist_keyGen_uniform_le` bounds the
IND-CPA advantage by at most `4` times the `DecisionLWE` advantage of `DualRegev.lweDistinguisher`
plus `3 * DualRegev.hidingError` (`DualRegev.advantage_game_le`, `DualRegev.indCPA_of_decisionLWE`).

## Main definitions

* `DualRegev.serializePublicKey`, `DualRegev.decodePublicKey`: row-major public-key bit codecs.
* `DualRegev.serializeSecret`, `DualRegev.decodeSecret`: binary secret-key bit codecs.
* `DualRegev.serializeCiphertext`, `DualRegev.decodeCiphertext`: fixed-width ciphertext codecs.
* `DualRegev.validPublicKeyWord`, `DualRegev.validSecretWord`, `DualRegev.validCiphertextWord`:
  canonical bit-length and nonzero-key/syndrome wire validators.
* `DualRegev.SerializedKeyInputs`, `DualRegev.encSerializedKeyInputs`,
  `DualRegev.SerializedEncCoins`, `DualRegev.encSerializedEncCoins`: serialized key-input and
  encryption-coin structures with `enc_structure` encodings.
* `DualRegev.sampleKeyInputsSerialized`, `DualRegev.adjustedPublicRowEntry`,
  `DualRegev.publicKeyFromSyndrome`, `DualRegev.secretSerialized`, `DualRegev.keyGenSerialized`:
  strict-PPT nonzero-secret and nonzero-syndrome serialized key generation.
* `DualRegev.sampleEncCoinsSerialized`, `DualRegev.encryptEntry`,
  `DualRegev.encryptWithCoinsSerialized`, `DualRegev.encryptSerialized`: strict-PPT validated
  serialized encryption.
* `DualRegev.decryptResidue`, `DualRegev.decryptSerialized`: polynomial-time validated serialized
  decryption returning `Option Bool`.
* `DualRegev.lweExtractPublicKey`, `DualRegev.lweExtractChallenge`,
  `DualRegev.lweDistinguisher`: uniform hidden-bit `DecisionLWE` reduction with `m + 1` samples.
* `DualRegev.hidingError`: leftover-hash term `sqrt(2 ^ (w * n) / 2 ^ m)`.

## Main results

* `DualRegev.decodePublicKey_serializePublicKey`, `DualRegev.length_serializePublicKey`,
  `DualRegev.decodeSecret_serializeSecret`, `DualRegev.length_serializeSecret`,
  `DualRegev.decodeCiphertext_serializeCiphertext`, `DualRegev.length_serializeCiphertext`: exact
  roundtrips and canonical bit lengths for all dimensions and widths.
* `DualRegev.validPublicKeyWord_nil`, `DualRegev.validPublicKeyWord_serializePublicKey_iff`,
  `DualRegev.validSecretWord_nil`, `DualRegev.validSecretWord_replicate_false`,
  `DualRegev.validSecretWord_serializeSecret_iff`, `DualRegev.validCiphertextWord_nil`,
  `DualRegev.validCiphertextWord_serializeCiphertext_iff`: exact wire-validation characterizations.
* `DualRegev.mem_support_keyGenSerialized`, `DualRegev.encryptSerialized_eq_pure_nil_of_invalid`,
  `DualRegev.eval_encryptSerialized_of_valid`,
  `DualRegev.eval_encryptSerialized_serializePublicKey`,
  `DualRegev.lweExtractChallenge_toBinary`, `DualRegev.decryptResidue_eq`,
  `DualRegev.decryptSerialized_eq`, `DualRegev.decryptSerialized_serialize`,
  `DualRegev.keyGenSerialized_encryptSerialized_correct`: support guarantees, distributional and
  decryption bridges, and zero-error decryption correctness.
* `DualRegev.computableInPolyTime_validPublicKeyWord`,
  `DualRegev.computableInPolyTime_validSecretWord`,
  `DualRegev.computableInPolyTime_validCiphertextWord`,
  `DualRegev.isPPTOn_sampleKeyInputsSerialized`,
  `DualRegev.computableInPolyTime_adjustedPublicRowEntry`,
  `DualRegev.computableInPolyTime_publicKeyFromSyndrome`,
  `DualRegev.computableInPolyTime_secretSerialized`, `DualRegev.isPPTOn_keyGenSerialized`,
  `DualRegev.isPPTOn_sampleEncCoinsSerialized`, `DualRegev.computableInPolyTime_encryptEntry`,
  `DualRegev.computableInPolyTime_encryptWithCoinsSerialized`,
  `DualRegev.isPPTOn_encryptSerialized`, `DualRegev.computableInPolyTime_decryptResidue`,
  `DualRegev.computableInPolyTime_decryptSerialized`, `DualRegev.isPPT_lweDistinguisher`:
  uniform strict PPT / polynomial-time certificates.
* `DualRegev.advantage_game_eq_zero_of_degenerate`,
  `DualRegev.advantage_game_le`, `DualRegev.indCPA_of_decisionLWE`: degenerate-dimension
  fail-closed advantage, concrete IND-CPA reduction bound, and asymptotic IND-CPA security under
  `DecisionLWE` with `m + 1` samples and entropy margin `w * n + 2 * k ≤ m`.

## References

* [C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, Section 7.1][GentryPeikertVaikuntanathan2008]
* [C. Peikert, *A Decade of Lattice Cryptography*, Section 5.2.2][Peikert2016]
-/

@[expose] public section

namespace Cslib.Crypto.DualRegev

open ProbComp Probability BitString Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal Cslib.Probability.PMF Cslib.Crypto.Encryption

/-! ### Serialization, canonical decoding, and wire validation -/

/-- Canonical public keys stack the syndrome row `u` ahead of the `m` rows of `A`, encoded as an
`(m + 1) × n` binary matrix modulo `2 ^ w`. -/
def serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) : List Bool :=
  Cslib.Matrix.toBinary
    (_root_.Matrix.of
      (Fin.cons (α := fun _ => Fin n → ZMod (2 ^ w)) pk.syndrome (fun r => pk.matrix r)))

/-- Total public-key decoder reading the first `n` entries as `u` and the next `m × n` entries as
`A`, padding absent bits with zero. -/
def decodePublicKey (n m w : ℕ) (word : List Bool) : PublicKey n m w :=
  let M := Cslib.Matrix.ofBinary (m + 1) n w word
  ⟨_root_.Matrix.of (fun i j => M i.succ j), fun j => M 0 j⟩

/-- Canonical public-key words roundtrip through `decodePublicKey`. -/
@[simp] theorem decodePublicKey_serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) :
    decodePublicKey n m w (serializePublicKey pk) = pk := by
  ext i j <;> simp [decodePublicKey, serializePublicKey, Cslib.Matrix.ofBinary_toBinary]

/-- A serialized public key has exact bit length `(m + 1) * n * w`. -/
@[simp] theorem length_serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) :
    (serializePublicKey pk).length = (m + 1) * n * w :=
  Cslib.Matrix.length_toBinary _

/-- Canonical ciphertexts write `c₀` followed by the `m` entries of `b` modulo `2 ^ w`. -/
def serializeCiphertext {m w : ℕ} (c : Ciphertext m w) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c.scalar c.vector)

/-- Total ciphertext decoder reading `c₀` from index `0` and `b` from indices `1..m`. -/
def decodeCiphertext (m w : ℕ) (word : List Bool) : Ciphertext m w :=
  let row := Cslib.Matrix.ofBinary 1 (m + 1) w word 0
  ⟨fun i => row i.succ, row 0⟩

/-- Canonical ciphertext words roundtrip through `decodeCiphertext`. -/
@[simp] theorem decodeCiphertext_serializeCiphertext {m w : ℕ} (c : Ciphertext m w) :
    decodeCiphertext m w (serializeCiphertext c) = c := by
  ext i <;> simp [decodeCiphertext, serializeCiphertext, Cslib.Matrix.ofBinary_toBinary]

/-- A serialized ciphertext has exact bit length `(m + 1) * w`. -/
@[simp] theorem length_serializeCiphertext {m w : ℕ} (c : Ciphertext m w) :
    (serializeCiphertext c).length = (m + 1) * w := by
  dsimp only [serializeCiphertext]
  rw [Cslib.Matrix.length_toBinary, Nat.one_mul]

/-- Canonical binary secret words list the `m` Boolean secret coordinates in order (`0` as `false`,
nonzero as `true`). -/
def serializeSecret {m : ℕ} (e : Fin m → ℤ) : List Bool :=
  List.ofFn fun i => decide (e i ≠ 0)

/-- Total binary secret decoder reading the first `m` bits of `word` as `{0, 1}` integer entries
and padding absent bits with zero. -/
def decodeSecret (m : ℕ) (word : List Bool) : Fin m → ℤ :=
  fun i => (word.getD i.val false).toNat

/-- Canonical binary secret words roundtrip through `decodeSecret`. -/
@[simp]
theorem decodeSecret_serializeSecret {m : ℕ} (bits : Fin m → Bool) :
    decodeSecret m (serializeSecret fun i => ((bits i).toNat : ℤ)) =
      fun i => ((bits i).toNat : ℤ) := by
  funext i
  cases h : bits i <;> simp [decodeSecret, serializeSecret, h]

/-- A serialized binary secret has exact bit length `m`. -/
@[simp] theorem length_serializeSecret {m : ℕ} (e : Fin m → ℤ) :
    (serializeSecret e).length = m :=
  List.length_ofFn

/-- Validate a serialized dual-Regev public-key word: positive dimensions `(n, m, w)`, exact
canonical bit length `(m + 1) * n * w`, and a nonzero leading `n * w`-bit syndrome. -/
def validPublicKeyWord (n m w : ℕ) (publicWord : List Bool) : Bool :=
  decide (0 < n ∧ 0 < m ∧ 0 < w ∧ publicWord.length = (m + 1) * n * w) &&
    (publicWord.take (n * w)).any id

/-- Validate a serialized dual-Regev binary secret word: positive sample count `m`, exact bit
length `m`, and at least one `true` bit (excluding the all-zero secret `0^m`). -/
def validSecretWord (m : ℕ) (secretWord : List Bool) : Bool :=
  decide (0 < m ∧ secretWord.length = m) && secretWord.any id

/-- Validate a serialized dual-Regev ciphertext word: positive sample count `m`, positive width `w`,
and exact canonical bit length `(m + 1) * w`. -/
def validCiphertextWord (m w : ℕ) (ciphertextWord : List Bool) : Bool :=
  decide (0 < m ∧ 0 < w ∧ ciphertextWord.length = (m + 1) * w)

/-- The empty word is never a valid dual-Regev public-key word. -/
@[simp]
theorem validPublicKeyWord_nil (n m w : ℕ) : validPublicKeyWord n m w [] = false := by
  simp [validPublicKeyWord]

/-- The empty word is never a valid dual-Regev secret word. -/
@[simp]
theorem validSecretWord_nil (m : ℕ) : validSecretWord m [] = false := by
  simp [validSecretWord]

/-- The all-zero binary secret `List.replicate m false` is never a valid dual-Regev secret word. -/
@[simp]
theorem validSecretWord_replicate_false (m : ℕ) :
    validSecretWord m (List.replicate m false) = false := by
  simp [validSecretWord]

/-- The empty word is never a valid dual-Regev ciphertext word. -/
@[simp]
theorem validCiphertextWord_nil (m w : ℕ) : validCiphertextWord m w [] = false := by
  by_cases hm : 0 < m
  · by_cases hw : 0 < w
    · have hne : (0 : ℕ) ≠ (m + 1) * w := (Nat.mul_pos (Nat.succ_pos m) hw).ne
      simp [validCiphertextWord, hne]
    · simp [validCiphertextWord, hw]
  · simp [validCiphertextWord, hm]

private theorem take_serializePublicKey {n m w : ℕ} (pk : PublicKey n m w) :
    (serializePublicKey pk).take (n * w) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => pk.syndrome) := by
  unfold serializePublicKey
  rw [Cslib.Matrix.toBinary_eq, Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    _root_.Matrix.of_apply, Fin.cons_zero]
  have hlen : ((List.ofFn fun j : Fin n =>
      List.ofFn fun k : Fin w => (pk.syndrome j).val.testBit k.val).flatten).length = n * w := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  rw [List.take_left' hlen]

private theorem pos_of_syndrome_ne_zero {n w : ℕ} {u : Fin n → ZMod (2 ^ w)} (hu : u ≠ 0) :
    0 < n ∧ 0 < w := by
  refine ⟨Nat.pos_of_ne_zero fun h => hu ?_, Nat.pos_of_ne_zero fun h => hu ?_⟩
  · subst h
    funext j
    exact j.elim0
  · subst h
    funext j
    exact @Subsingleton.elim (ZMod 1) _ (u j) 0

/-- A serialized public key passes `validPublicKeyWord` iff `0 < m` and its syndrome is nonzero
(which automatically implies `0 < n` and `0 < w`). -/
theorem validPublicKeyWord_serializePublicKey_iff {n m w : ℕ} (pk : PublicKey n m w) :
    validPublicKeyWord n m w (serializePublicKey pk) = true ↔
      0 < m ∧ pk.syndrome ≠ 0 := by
  unfold validPublicKeyWord
  rw [Bool.and_eq_true, decide_eq_true_eq, length_serializePublicKey, take_serializePublicKey,
    Cslib.Matrix.any_toBinary_eq_decide_ne_zero, decide_eq_true_eq]
  have hsyn : (_root_.Matrix.of fun _ : Fin 1 => pk.syndrome) ≠ 0 ↔ pk.syndrome ≠ 0 := by
    refine not_congr ⟨fun h => funext fun j => ?_, fun h => ?_⟩
    · simpa using congrFun (congrFun h 0) j
    · ext i j
      exact congrFun h j
  rw [hsyn]
  refine ⟨fun ⟨⟨_, hm, _, _⟩, hne⟩ => ⟨hm, hne⟩, fun ⟨hm, hne⟩ => ?_⟩
  obtain ⟨hn, hw⟩ := pos_of_syndrome_ne_zero hne
  exact ⟨⟨hn, hm, hw, rfl⟩, hne⟩

/-- A serialized binary secret passes `validSecretWord` iff at least one bit is `true` (which
automatically implies `0 < m`). -/
theorem validSecretWord_serializeSecret_iff {m : ℕ} (bits : Fin m → Bool) :
    validSecretWord m (serializeSecret fun i => ((bits i).toNat : ℤ)) = true ↔
      ∃ i : Fin m, bits i = true := by
  unfold validSecretWord serializeSecret
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, and_true, List.any_eq_true,
    List.mem_ofFn, id_eq]
  refine ⟨fun ⟨_, _, ⟨i, hi⟩, hb⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ =>
    ⟨Fin.pos i, true, ⟨i, by simp [hi]⟩, rfl⟩⟩
  subst hb
  cases h : bits i
  · simp [h] at hi
  · rfl

/-- A serialized ciphertext passes `validCiphertextWord` iff `0 < m` and `0 < w`. -/
theorem validCiphertextWord_serializeCiphertext_iff {m w : ℕ} (c : Ciphertext m w) :
    validCiphertextWord m w (serializeCiphertext c) = true ↔ 0 < m ∧ 0 < w := by
  simp [validCiphertextWord]

/-! ### Serialized key generation (nonzero secret and nonzero syndrome) -/

/-- Random inputs for serialized dual-Regev key generation: `m` rows of `n` residues and `m`
secret bits. -/
@[ext]
structure SerializedKeyInputs where
  /-- List of public-matrix rows (`m` rows of `n` residue representatives). -/
  publicPart : List (List ℕ)
  /-- List of binary secret bits. -/
  bits : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding for serialized key-generation inputs. -/
enc_structure encSerializedKeyInputs : SerializedKeyInputs where
  publicPart : (encList (encList encNat)), bits : encBits

attribute [fun_prop] encSerializedKeyInputs_publicPart_polyTime
  encSerializedKeyInputs_bits_polyTime encSerializedKeyInputs_mk_polyTime

/-- Independently sample the `m × n` public-matrix entries and a nonzero `m`-bit binary secret
vector via `ProbComp.sampleModNat (2 * m + 3) (2 ^ m - 1)` when `0 < m` (and `[]` when `m = 0`).
-/
noncomputable def sampleKeyInputsSerialized (n m w : ℕ) : ProbComp SerializedKeyInputs :=
  if 0 < m then do
    let publicPart ← OracleComp.replicate m (OracleComp.replicate n (sampleBinaryNat w))
    let eRaw ← sampleModNat (2 * m + 3) (2 ^ m - 1)
    return { publicPart, bits := lowBits m (eRaw + 1) }
  else
    return { publicPart := [], bits := [] }

/-- Compute entry `(i, j)` of the public matrix `A` with row `pivot` solved so `eᵀ A = u` for the
target syndrome word `uBits`. -/
def adjustedPublicRowEntry (m n w pivot : ℕ) (inputs : SerializedKeyInputs) (uBits : List Bool)
    (i j : ℕ) : ℕ :=
  if i = pivot then
    let rest := ((List.range m).map fun r =>
      if r ≠ pivot ∧ inputs.bits.getD r false then
        (inputs.publicPart.getD r []).getD j 0
      else 0).sum % 2 ^ w
    (Cslib.Matrix.binaryEntry n w uBits 0 j + (2 ^ w - rest)) % 2 ^ w
  else
    (inputs.publicPart.getD i []).getD j 0 % 2 ^ w

/-- Construct the canonical public-key word `[u; A]` from `inputs` and target syndrome bits `uBits`,
adjusting row `inputs.bits.findIdx id` of `inputs.publicPart` so `eᵀ A = u`. -/
def publicKeyFromSyndrome (n m w : ℕ) (inputs : SerializedKeyInputs) (uBits : List Bool) :
    List Bool :=
  let pivot := inputs.bits.findIdx id
  (List.range n).flatMap (fun j => lowBits w (Cslib.Matrix.binaryEntry n w uBits 0 j)) ++
    (List.range m).flatMap fun i =>
      (List.range n).flatMap fun j =>
        lowBits w (adjustedPublicRowEntry m n w pivot inputs uBits i j)

/-- Normalize the binary secret list to length `m`. -/
def secretSerialized (m : ℕ) (bits : List Bool) : List Bool :=
  (List.range m).map fun i => bits.getD i false

/-- Executable serialized dual-Regev key generation: when `0 < n ∧ 0 < m ∧ 0 < w`, samples a
nonzero binary secret `e ∈ {0, 1}^m \ {0}` and a nonzero syndrome `u ∈ (ZMod (2 ^ w))^n \ {0}`
via `ProbComp.sampleModNat`, solves for the pivot row of `A` so `eᵀ A = u`, and emits `(pk, sk)`;
fails closed to `([], [])` on degenerate zero dimensions. -/
noncomputable def keyGenSerialized (n m w : ℕ) : ProbComp (List Bool × List Bool) :=
  if 0 < n ∧ 0 < m ∧ 0 < w then do
    let inputs ← sampleKeyInputsSerialized n m w
    let uRaw ← sampleModNat (n * w + m + 3) (2 ^ (n * w) - 1)
    let uBits := lowBits (n * w) (uRaw + 1)
    return (publicKeyFromSyndrome n m w inputs uBits, secretSerialized m inputs.bits)
  else
    return ([], [])

private def decodeKeyInputs (n m w : ℕ) (inputs : SerializedKeyInputs) :
    _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin m → Bool) :=
  (fun i j => ((inputs.publicPart.getD i.val []).getD j.val 0 : ZMod (2 ^ w)),
    fun i => inputs.bits.getD i.val false)

private def decodeSyndromeWord (n w : ℕ) (uBits : List Bool) : Fin n → ZMod (2 ^ w) :=
  fun j => Cslib.Matrix.ofBinary 1 n w uBits 0 j

private def adjustMatrix {n m w : ℕ} (b : Fin m → Bool) (i₀ : Fin m)
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (u : Fin n → ZMod (2 ^ w)) :
    _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) :=
  fun i j =>
    if i = i₀ then
      u j - ∑ r ∈ Finset.univ.erase i₀, if b r then A r j else 0
    else
      A i j

private theorem vecMul_adjustMatrix {n m w : ℕ} (b : Fin m → Bool) {i₀ : Fin m}
    (hi₀ : b i₀ = true) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (u : Fin n → ZMod (2 ^ w)) :
    castVector w (fun i => ((b i).toNat : ℤ)) ᵥ* adjustMatrix b i₀ A u = u := by
  ext j
  simp only [_root_.Matrix.vecMul, dotProduct, castVector, Int.cast_natCast]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest :
      (∑ r ∈ Finset.univ.erase i₀, ((b r).toNat : ZMod (2 ^ w)) * adjustMatrix b i₀ A u r j) =
        ∑ r ∈ Finset.univ.erase i₀, if b r then A r j else 0 :=
    Finset.sum_congr rfl fun r hr => by
      have hne : r ≠ i₀ := (Finset.mem_erase.mp hr).1
      cases b r <;> simp [adjustMatrix, hne]
  rw [hrest]
  simp [adjustMatrix, hi₀]

private theorem adjustedPublicRowEntry_cast {n m w : ℕ} (inputs : SerializedKeyInputs)
    (uBits : List Bool) (i₀ : Fin m) (i : Fin m) (j : Fin n) :
    (adjustedPublicRowEntry m n w i₀.val inputs uBits i.val j.val : ZMod (2 ^ w)) =
      adjustMatrix (decodeKeyInputs n m w inputs).2 i₀
        (decodeKeyInputs n m w inputs).1 (decodeSyndromeWord n w uBits) i j := by
  unfold adjustedPublicRowEntry adjustMatrix decodeKeyInputs decodeSyndromeWord
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Cslib.Matrix.ofBinary_apply,
      Fin.val_zero]
    set rest := ((List.range m).map fun r =>
      if r ≠ i.val ∧ inputs.bits.getD r false then
        (inputs.publicPart.getD r []).getD j.val 0
      else 0).sum % 2 ^ w
    have hrest_lt : rest < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hsub : ((2 ^ w - rest : ℕ) : ZMod (2 ^ w)) = -(rest : ZMod (2 ^ w)) := by
      have hadd : ((2 ^ w - rest : ℕ) : ZMod (2 ^ w)) + (rest : ZMod (2 ^ w)) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hrest_lt.le]
        simp
      exact eq_neg_of_add_eq_zero_left hadd
    rw [hsub, ← sub_eq_add_neg]
    congr 1
    simp only [rest, ZMod.natCast_mod, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : r.val ≠ i.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    cases inputs.bits.getD r.val false <;> simp [hne]
  · have hne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
    simp [hi, hne]

private theorem publicKeyFromSyndrome_eq {n m w : ℕ} (inputs : SerializedKeyInputs)
    (uBits : List Bool) (i₀ : Fin m) (hpivot : inputs.bits.findIdx id = i₀.val) :
    publicKeyFromSyndrome n m w inputs uBits = serializePublicKey
      ⟨adjustMatrix (decodeKeyInputs n m w inputs).2 i₀
          (decodeKeyInputs n m w inputs).1 (decodeSyndromeWord n w uBits),
        decodeSyndromeWord n w uBits⟩ := by
  unfold publicKeyFromSyndrome serializePublicKey
  rw [hpivot, Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.flatten_cons, _root_.Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ]
  congr 1
  · simp only [List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn_val]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
    simp [decodeSyndromeWord, Cslib.Matrix.ofBinary_apply]
  · simp only [List.flatMap_def, List.map_range_eq_ofFn, lowBits_eq_ofFn_val,
      adjustedPublicRowEntry_cast]

private theorem decodeSyndromeWord_ne_zero {n w u : ℕ} (hu0 : 0 < u) (hult : u < 2 ^ (n * w)) :
    decodeSyndromeWord n w (lowBits (n * w) u) ≠ 0 := by
  intro hzero
  have hof : (_root_.Matrix.of fun _ : Fin 1 => decodeSyndromeWord n w (lowBits (n * w) u)) =
      Cslib.Matrix.ofBinary 1 n w (lowBits (n * w) u) :=
    Matrix.ext fun i _ => by
      rw [Fin.eq_zero i]
      rfl
  have hany := Cslib.Matrix.any_toBinary_eq_decide_ne_zero
    (_root_.Matrix.of fun _ : Fin 1 => decodeSyndromeWord n w (lowBits (n * w) u))
  rw [hof, Cslib.Matrix.toBinary_ofBinary (by simp), any_id_lowBits_of_lt hult,
    show Cslib.Matrix.ofBinary 1 n w (lowBits (n * w) u) = 0 from
      hof ▸ Matrix.ext fun _ j => congrFun hzero j] at hany
  simp [hu0.ne'] at hany

private theorem findIdx_lt_of_any_id {bits : List Bool} (hany : bits.any id = true) :
    bits.findIdx id < bits.length ∧ bits.getD (bits.findIdx id) false = true := by
  have hlt : bits.findIdx id < bits.length := List.findIdx_lt_length.mpr (by simpa using hany)
  refine ⟨hlt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.findIdx_getElem (w := hlt)

/-- Every key pair in the support of `keyGenSerialized n m w` in positive dimensions `(n, m, w)`
passes both `validPublicKeyWord` and `validSecretWord` (excluding `0^m` secrets and zero syndromes)
and satisfies the exact canonical relation `pk = serializePublicKey (publicKeyOf pk.matrix e)`. -/
theorem mem_support_keyGenSerialized {n m w : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : 0 < w)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized n m w)).support) :
    validPublicKeyWord n m w keys.1 = true ∧
      validSecretWord m keys.2 = true ∧
      keys.1 = serializePublicKey (decodePublicKey n m w keys.1) ∧
      decodePublicKey n m w keys.1 =
        publicKeyOf (decodePublicKey n m w keys.1).matrix (decodeSecret m keys.2) := by
  have hcond : 0 < n ∧ 0 < m ∧ 0 < w := ⟨hn, hm, hw⟩
  rw [keyGenSerialized, ite_eq_left hcond] at hkeys
  supp_cases hkeys with ⟨inputs, hinputs, uRaw, huRaw, rfl⟩
  rw [sampleKeyInputsSerialized, ite_eq_left hm] at hinputs
  supp_cases hinputs with ⟨pub, -, eRaw, heRaw, rfl⟩
  have he_lt : eRaw + 1 < 2 ^ m := by
    have hpos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')
    have h := ProbComp.lt_of_mem_support_sampleModNat hpos heRaw
    omega
  have hu_lt : uRaw + 1 < 2 ^ (n * w) := by
    have hpos : 0 < 2 ^ (n * w) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.mul_pos hn hw).ne')
    have h := ProbComp.lt_of_mem_support_sampleModNat hpos huRaw
    omega
  set inputs : SerializedKeyInputs := ⟨pub, lowBits m (eRaw + 1)⟩
  set uBits := lowBits (n * w) (uRaw + 1)
  have he_any : inputs.bits.any id = true := by
    simp [inputs, any_id_lowBits_of_lt he_lt]
  have ⟨hpiv_lt, hpiv_true⟩ := findIdx_lt_of_any_id he_any
  have hpiv_m : inputs.bits.findIdx id < m := by simpa [inputs] using hpiv_lt
  let i₀ : Fin m := ⟨inputs.bits.findIdx id, hpiv_m⟩
  have hpk_eq := publicKeyFromSyndrome_eq (n := n) (w := w) inputs uBits i₀ rfl
  have hsec_eq : secretSerialized m inputs.bits = inputs.bits := by
    apply List.ext_getElem (by simp [secretSerialized, inputs])
    intro k hk _
    have hk' : k < inputs.bits.length := by simpa [secretSerialized, inputs] using hk
    simp only [secretSerialized, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk']
    rfl
  have hsyn_ne : decodeSyndromeWord n w uBits ≠ 0 :=
    decodeSyndromeWord_ne_zero (Nat.succ_pos uRaw) hu_lt
  have hpk_valid : validPublicKeyWord n m w (publicKeyFromSyndrome n m w inputs uBits) = true := by
    rw [hpk_eq, validPublicKeyWord_serializePublicKey_iff]
    exact ⟨hm, hsyn_ne⟩
  have hsk_valid : validSecretWord m (secretSerialized m inputs.bits) = true := by
    rw [hsec_eq]
    simp [validSecretWord, hm, inputs, he_any]
  have hdec_pk : decodePublicKey n m w (publicKeyFromSyndrome n m w inputs uBits) =
      ⟨adjustMatrix (decodeKeyInputs n m w inputs).2 i₀
          (decodeKeyInputs n m w inputs).1 (decodeSyndromeWord n w uBits),
        decodeSyndromeWord n w uBits⟩ := by
    rw [hpk_eq, decodePublicKey_serializePublicKey]
  have hdec_sk : decodeSecret m (secretSerialized m inputs.bits) =
      fun i => (((decodeKeyInputs n m w inputs).2 i).toNat : ℤ) := by
    funext i
    rw [hsec_eq]
    rfl
  refine ⟨hpk_valid, hsk_valid, by rw [hdec_pk, hpk_eq], ?_⟩
  rw [hdec_pk, hdec_sk]
  exact PublicKey.ext rfl (vecMul_adjustMatrix _ hpiv_true _ _).symm

/-! ### Serialized encryption -/

/-- Coins `(secret, error, scalarError)` for serialized dual-Regev encryption. -/
@[ext]
structure SerializedEncCoins where
  /-- List of binary secret vector representatives `s`. -/
  secret : List ℕ
  /-- List of signed integer vector errors `x`. -/
  error : List ℤ
  /-- Signed integer scalar error `x₀`. -/
  scalarError : ℤ
  deriving DecidableEq, Repr

/-- Framing encoding for serialized encryption coins. -/
enc_structure encSerializedEncCoins : SerializedEncCoins where
  secret : (encList encNat), error : (encList encIntBin), scalarError : encIntBin

attribute [fun_prop] encSerializedEncCoins_secret_polyTime
  encSerializedEncCoins_error_polyTime encSerializedEncCoins_scalarError_polyTime
  encSerializedEncCoins_mk_polyTime

/-- Independently sample the uniform secret `s`, error vector `x`, and scalar error `x₀`. -/
noncomputable def sampleEncCoinsSerialized (n m w η : ℕ) : ProbComp SerializedEncCoins := do
  let secret ← OracleComp.replicate n (sampleBinaryNat w)
  let error ← OracleComp.replicate m (sampleCenteredBinomial η)
  let scalarError ← sampleCenteredBinomial η
  return { secret, error, scalarError }

/-- Coordinate `idx` (`0` for `c₀`, `i + 1` for `b i`) of the ciphertext modulo `2 ^ w`. -/
def encryptEntry (n w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) (idx : ℕ) : ℕ :=
  (((((List.range n).map fun j =>
      Cslib.Matrix.binaryEntry n w publicWord idx j * coins.secret.getD j 0).sum : ℕ) +
    if idx = 0 then coins.scalarError + ((message.toNat : ℤ) * 2 ^ (w - 1))
    else coins.error.getD (idx - 1) 0 : ℤ) % (2 ^ w : ℤ)).toNat

/-- Compute all ciphertext bits from an arbitrary public word, message, and coins. -/
def encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) : List Bool :=
  (List.range (m + 1)).flatMap fun idx => lowBits w (encryptEntry n w publicWord message coins idx)

/-- Executable serialized dual-Regev encryption: validates `validPublicKeyWord n m w publicWord`
and fails closed to `pure []` on empty, degenerate, wrong-length, or zero-syndrome public keys. -/
noncomputable def encryptSerialized (n m w η : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp (List Bool) :=
  if validPublicKeyWord n m w publicWord then do
    let coins ← sampleEncCoinsSerialized n m w η
    return encryptWithCoinsSerialized n m w publicWord message coins
  else
    return []

/-- Invalid public-key words fail closed to `pure []` in `encryptSerialized`. -/
theorem encryptSerialized_eq_pure_nil_of_invalid {n m w η : ℕ} {publicWord : List Bool}
    (hinv : validPublicKeyWord n m w publicWord = false) (message : Bool) :
    encryptSerialized n m w η publicWord message = pure [] := by
  simp [encryptSerialized, hinv]

private def decodeEncSecret (n w : ℕ) (coins : SerializedEncCoins) : Fin n → ZMod (2 ^ w) :=
  fun j => (coins.secret.getD j.val 0 : ZMod (2 ^ w))

private def decodeEncError (m : ℕ) (coins : SerializedEncCoins) : Fin m → ℤ :=
  fun i => coins.error.getD i.val 0

private theorem encryptEntry_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedEncCoins) (idx : Fin (m + 1)) :
    encryptEntry n w publicWord message coins idx.val =
      (Fin.cons (α := fun _ => ZMod (2 ^ w))
        (encryptWithCoins (decodePublicKey n m w publicWord) message
          (decodeEncSecret n w coins) (decodeEncError m coins) coins.scalarError).scalar
        (encryptWithCoins (decodePublicKey n m w publicWord) message
          (decodeEncSecret n w coins) (decodeEncError m coins)
          coins.scalarError).vector idx).val := by
  rcases coins with ⟨s, x, x₀⟩
  unfold encryptEntry decodeEncSecret decodeEncError encryptWithCoins decodePublicKey
  dsimp only
  rw [List.map_range_eq_ofFn, List.sum_ofFn]
  have hcast := congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w)
    (((∑ j : Fin n, Cslib.Matrix.binaryEntry n w publicWord idx.val j.val *
        s.getD j.val 0 : ℕ) : ℤ) +
      if idx.val = 0 then x₀ + (message.toNat : ℤ) * 2 ^ (w - 1)
      else x.getD (idx.val - 1) 0))
  rw [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast]
  congr 1
  simp only [Int.cast_add, Nat.cast_sum, Nat.cast_mul, Cslib.Matrix.ofBinary_apply]
  refine Fin.cases (by simp [dotProduct, LWE.encodeBit, add_assoc])
    (fun _ => by simp [Matrix.mulVec, dotProduct, castVector]) idx

private theorem encryptWithCoinsSerialized_eq (n m w : ℕ) (publicWord : List Bool)
    (message : Bool) (coins : SerializedEncCoins) :
    encryptWithCoinsSerialized n m w publicWord message coins = serializeCiphertext
      (encryptWithCoins (decodePublicKey n m w publicWord) message
        (decodeEncSecret n w coins) (decodeEncError m coins) coins.scalarError) := by
  unfold encryptWithCoinsSerialized serializeCiphertext
  rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.flatMap_def, List.map_range_eq_ofFn, encryptEntry_eq,
    lowBits_eq_ofFn, _root_.Matrix.of_apply]

/-- On valid public-key words, serialized encryption has the typed encryption distribution of the
decoded public key. -/
theorem eval_encryptSerialized_of_valid {n m w η : ℕ} {publicWord : List Bool}
    (hvalid : validPublicKeyWord n m w publicWord = true) (message : Bool) :
    ProbComp.eval (encryptSerialized n m w η publicWord message) =
      (ProbComp.eval (encrypt η (decodePublicKey n m w publicWord) message)).map
        serializeCiphertext := by
  have hx := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (sampleCenteredBinomial η))).symm m
  simp only [pmf_norm, encryptSerialized, hvalid, ↓reduceIte, sampleEncCoinsSerialized,
    ProbComp.eval_replicate_sampleBinaryNat, hx, encrypt, LWE.eval_sampleVector,
    Function.comp_def, encryptWithCoinsSerialized_eq]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun x =>
    congrArg (PMF.bind _) (funext fun x₀ => ?_)))
  refine congrArg (PMF.pure ∘ serializeCiphertext) ?_
  congr 1 <;> ext k <;> simp only [decodeEncSecret, decodeEncError, List.getD_ofFn,
    ZMod.natCast_zmod_val, id_eq]

/-- On canonical public-key words with `0 < m` and nonzero syndrome (which implies `0 < n` and
`0 < w`), serialized encryption matches typed `DualRegev.encrypt`. -/
theorem eval_encryptSerialized_serializePublicKey {n m w η : ℕ} (hm : 0 < m)
    {pk : PublicKey n m w} (hsyn : pk.syndrome ≠ 0) (message : Bool) :
    ProbComp.eval (encryptSerialized n m w η (serializePublicKey pk) message) =
      (ProbComp.eval (encrypt η pk message)).map serializeCiphertext := by
  rw [eval_encryptSerialized_of_valid
      ((validPublicKeyWord_serializePublicKey_iff pk).mpr ⟨hm, hsyn⟩),
    decodePublicKey_serializePublicKey]

/-! ### Serialized decryption and correctness -/

/-- Compute the canonical residue of `c₀ - ⟨e, b⟩` modulo `2 ^ w` from a binary secret word and
ciphertext word using signed binary subtraction. -/
def decryptResidue (m w : ℕ) (secretWord ciphertextWord : List Bool) : ℕ :=
  (((Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 0 : ℤ) -
    (((List.range m).map fun i =>
      if secretWord.getD i false then
        Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 (i + 1)
      else 0).sum : ℕ)) % (2 ^ w : ℤ)).toNat

/-- At width zero, the dual-Regev decryption residue is zero. -/
@[simp] theorem decryptResidue_zero (m : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue m 0 secretWord ciphertextWord = 0 := by
  simp [decryptResidue]

/-- Decrypt a serialized dual-Regev ciphertext word under a binary secret word: validates
`validSecretWord m secretWord` (positive `m`, exact length `m`, nonzero secret) and
`validCiphertextWord m w ciphertextWord` (positive `m`, positive `w`, exact length `(m + 1) * w`),
rounding `decryptResidue` via `LWE.decodeResidue` and returning `none` on any invalid word. -/
def decryptSerialized (m w : ℕ) (secretWord ciphertextWord : List Bool) : Option Bool :=
  if validSecretWord m secretWord && validCiphertextWord m w ciphertextWord then
    some (LWE.decodeResidue w (decryptResidue m w secretWord ciphertextWord))
  else
    none

/-- Signed word arithmetic computes the canonical residue of `c₀ - ⟨e, b⟩` on the decoded binary
secret and ciphertext. -/
theorem decryptResidue_eq (m w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptResidue m w secretWord ciphertextWord =
      ((decodeCiphertext m w ciphertextWord).scalar -
        castVector w (decodeSecret m secretWord) ⬝ᵥ
          (decodeCiphertext m w ciphertextWord).vector).val := by
  unfold decryptResidue
  rw [List.map_range_eq_ofFn, List.sum_ofFn]
  have hcast : (((Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 0 : ℤ) -
      ((∑ i : Fin m, if secretWord.getD i.val false then
        Cslib.Matrix.binaryEntry (m + 1) w ciphertextWord 0 (i.val + 1) else 0 : ℕ) : ℤ) : ℤ) :
      ZMod (2 ^ w)) = (decodeCiphertext m w ciphertextWord).scalar -
        castVector w (decodeSecret m secretWord) ⬝ᵥ
          (decodeCiphertext m w ciphertextWord).vector := by
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, Nat.cast_sum, decodeCiphertext,
      decodeSecret, castVector, dotProduct, Cslib.Matrix.ofBinary_apply, Fin.val_zero, Fin.val_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by cases secretWord.getD i.val false <;> simp)
  rw [← hcast]
  simpa only [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    (congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w) _)).symm

/-- Serialized dual-Regev decryption returns `some` of typed `DualRegev.decrypt` on valid secret
and ciphertext words, and `none` otherwise. -/
theorem decryptSerialized_eq (m w : ℕ) (secretWord ciphertextWord : List Bool) :
    decryptSerialized m w secretWord ciphertextWord =
      if validSecretWord m secretWord && validCiphertextWord m w ciphertextWord then
        some (decrypt (decodeSecret m secretWord) (decodeCiphertext m w ciphertextWord))
      else
        none := by
  simp only [decryptSerialized, decrypt, LWE.decode, decryptResidue_eq]

/-- Canonical nonzero binary secret and ciphertext words decrypt to `some` of typed
`DualRegev.decrypt` at positive width `0 < w` (with `0 < m` implied by a nonzero secret), and
`none` otherwise. -/
@[simp] theorem decryptSerialized_serialize {m w : ℕ} (bits : Fin m → Bool)
    (ciphertext : Ciphertext m w) :
    decryptSerialized m w (serializeSecret fun i => ((bits i).toNat : ℤ))
      (serializeCiphertext ciphertext) =
      if 0 < w ∧ ∃ i : Fin m, bits i = true then
        some (decrypt (fun i => ((bits i).toNat : ℤ)) ciphertext)
      else
        none := by
  rw [decryptSerialized_eq, decodeSecret_serializeSecret, decodeCiphertext_serializeCiphertext]
  by_cases h : 0 < w ∧ ∃ i : Fin m, bits i = true
  · obtain ⟨hw, ⟨i, hi⟩⟩ := h
    have hsk : validSecretWord m (serializeSecret fun i => ((bits i).toNat : ℤ)) = true :=
      (validSecretWord_serializeSecret_iff bits).mpr ⟨i, hi⟩
    have hct : validCiphertextWord m w (serializeCiphertext ciphertext) = true :=
      (validCiphertextWord_serializeCiphertext_iff ciphertext).mpr ⟨Fin.pos i, hw⟩
    simp [hw, hsk, hct, show ∃ j : Fin m, bits j = true from ⟨i, hi⟩]
  · have hfalse :
        (validSecretWord m (serializeSecret fun i => ((bits i).toNat : ℤ)) &&
          validCiphertextWord m w (serializeCiphertext ciphertext)) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      rw [Bool.and_eq_true, validSecretWord_serializeSecret_iff,
        validCiphertextWord_serializeCiphertext_iff] at htrue
      exact h ⟨htrue.2.2, htrue.1⟩
    simp [h, hfalse]

/-- Every key pair generated by `DualRegev.keyGenSerialized` in positive dimensions `(n, m, w)` and
every supported ciphertext of `DualRegev.encryptSerialized` decrypt to `some μ` with zero error when
`4 * (m * η + η) < 2 ^ w`. -/
theorem keyGenSerialized_encryptSerialized_correct {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : 0 < w) (hmargin : 4 * (m * η + η) < 2 ^ w) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized n m w)).support) (μ : Bool)
    {ciphertext : List Bool}
    (hc : ciphertext ∈ (ProbComp.eval (encryptSerialized n m w η keys.1 μ)).support) :
    decryptSerialized m w keys.2 ciphertext = some μ := by
  obtain ⟨hpkValid, hskValid, -, hpkEq⟩ := mem_support_keyGenSerialized hn hm hw hkeys
  rw [eval_encryptSerialized_of_valid hpkValid, PMF.mem_support_map_iff] at hc
  obtain ⟨typedCt, htypedCt, rfl⟩ := hc
  obtain ⟨s, x, x₀, hx, hx₀, rfl⟩ := mem_support_encrypt htypedCt
  rw [decryptSerialized_eq, hskValid,
    (validCiphertextWord_serializeCiphertext_iff _).mpr ⟨hm, hw⟩, Bool.true_and, ite_eq_left rfl,
    decodeCiphertext_serializeCiphertext]
  conv_lhs => rw [hpkEq]
  exact congrArg some <| decrypt_encryptWithCoins _ _ μ s x x₀ hw
    (fun i => by simpa [decodeSecret] using Bool.toNat_le _) hx hx₀ (by simpa using hmargin)

/-! ### Uniform polynomial-time certificates for honest algorithms -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool} {n m w η j idx : α → ℕ}

/-- Validate a serialized dual-Regev public-key word in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validPublicKeyWord {publicWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits) :
    ComputableInPolyTime (fun a => validPublicKeyWord (n a) (m a) (w a) (publicWord a))
      input encBool := by
  unfold validPublicKeyWord
  realize_ppt

/-- Validate a serialized dual-Regev secret word in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validSecretWord {secretWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits) :
    ComputableInPolyTime (fun a => validSecretWord (m a) (secretWord a)) input encBool := by
  unfold validSecretWord
  realize_ppt

/-- Validate a serialized dual-Regev ciphertext word in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_validCiphertextWord {ciphertextWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime (fun a => validCiphertextWord (m a) (w a) (ciphertextWord a))
      input encBool := by
  unfold validCiphertextWord
  realize_ppt

/-- Uniform strict PPT generation of serialized dual-Regev key inputs with nonzero binary secret. -/
@[fun_prop]
theorem isPPTOn_sampleKeyInputsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsPPTOn input encSerializedKeyInputs
      (fun a => sampleKeyInputsSerialized (n a) (m a) (w a)) := by
  have hpub := (hw.sampleBinaryNat.replicate hn).replicate hm
  have hmod : IsPPTOn (encProd input (encList (encList encNat))) encNat
      (fun p : α × List (List ℕ) => sampleModNat (2 * m p.1 + 3) (2 ^ m p.1 - 1)) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  unfold sampleKeyInputsSerialized
  refine IsPPTOn.ite (by realize_ppt) ?_
    (ComputableInPolyTime.const ({ publicPart := [], bits := [] } : SerializedKeyInputs)).isPPTOn
  exact hpub.bind_with (hmod.bind_with (ComputableInPolyTime.isPPTOn (by fun_prop)))

/-- Compute one adjusted public-matrix entry in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_adjustedPublicRowEntry {pivot i : α → ℕ}
    {inputs : α → SerializedKeyInputs} {uBits : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpivot : ComputableInPolyTime pivot input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs)
    (huBits : ComputableInPolyTime uBits input encBits)
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => adjustedPublicRowEntry (m a) (n a) (w a) (pivot a) (inputs a) (uBits a) (i a) (j a))
      input encNat := by
  unfold adjustedPublicRowEntry
  realize_ppt

/-- Construct the serialized dual-Regev public-key word `[u; A]` from `inputs` and `uBits` in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_publicKeyFromSyndrome {inputs : α → SerializedKeyInputs}
    {uBits : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hinputs : ComputableInPolyTime inputs input encSerializedKeyInputs)
    (huBits : ComputableInPolyTime uBits input encBits) :
    ComputableInPolyTime (fun a => publicKeyFromSyndrome (n a) (m a) (w a) (inputs a) (uBits a))
      input encBits := by
  have _ : ComputableInPolyTime (fun a => (inputs a).bits.findIdx id) input encUnary :=
    ComputableInPolyTime.findIdxWithInput
      (ComputableInPolyTime.bitsToList.comp (encSerializedKeyInputs_bits_polyTime hinputs))
      (by fun_prop)
  unfold publicKeyFromSyndrome
  realize_ppt

/-- Normalize the binary secret list to length `m` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_secretSerialized {bits : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hbits : ComputableInPolyTime bits input encBits) :
    ComputableInPolyTime (fun a => secretSerialized (m a) (bits a)) input encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.unary_range' hm)
    (ComputableInPolyTime.bitsGetDWithInput
      (hbits.comp' (ComputableInPolyTime.fst input encUnary))
      (ComputableInPolyTime.snd input encUnary) false)

/-- Serialized dual-Regev key generation is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_keyGenSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsPPTOn input (encProd encBits encBits)
      (fun a => keyGenSerialized (n a) (m a) (w a)) := by
  have hu : IsPPTOn (encProd input encSerializedKeyInputs) encNat
      (fun p : α × SerializedKeyInputs =>
        sampleModNat (n p.1 * w p.1 + m p.1 + 3) (2 ^ (n p.1 * w p.1) - 1)) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  unfold keyGenSerialized
  refine IsPPTOn.ite (by realize_ppt) ?_ (ComputableInPolyTime.const ([], [])).isPPTOn
  exact (isPPTOn_sampleKeyInputsSerialized hn hm hw).bind_with
    (hu.bind_with (ComputableInPolyTime.isPPTOn (by fun_prop)))

/-- Uniform strict PPT generation of serialized dual-Regev encryption coins. -/
@[fun_prop]
theorem isPPTOn_sampleEncCoinsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input encSerializedEncCoins
      (fun a => sampleEncCoinsSerialized (n a) (m a) (w a) (η a)) := by
  have _ := hw.sampleBinaryNat.replicate hn
  have _ := (hη.comp (ComputableInPolyTime.fst input (encList encNat)))
    |>.sampleCenteredBinomial.replicate
    (hm.comp (ComputableInPolyTime.fst input (encList encNat)))
  fun_prop [sampleEncCoinsSerialized]

/-- Compute one coordinate of the serialized dual-Regev ciphertext in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encryptEntry
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedEncCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedEncCoins)
    (hidx : ComputableInPolyTime idx input encUnary) :
    ComputableInPolyTime
      (fun a => encryptEntry (n a) (w a) (publicWord a) (message a) (coins a) (idx a))
      input encNat := by
  open ComputableInPolyTime in
  unfold encryptEntry
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  have h1 := fst input encUnary
  exact intBin_emodNat' (intBin_add'
    (intBin_natCast.comp' (binary_sum.comp' (mapWithInput (unary_range' hn) <| binary_mul'
      (matrixBinaryEntry (hn.comp' h1) (hw.comp' h1) (hpublicWord.comp' h1) (hidx.comp' h1)
        (snd input encUnary))
      (listGetDWithInput (encSerializedEncCoins_secret_polyTime (hcoins.comp' h1))
        (snd input encUnary) 0))))
    (ite_decide (decide_eq' hidx (const 0))
      (intBin_add' (encSerializedEncCoins_scalarError_polyTime hcoins)
        (intBin_mul' (intBin_natCast_unary.comp' (bool_toUnary.comp' hmessage))
          (intBin_natCast.comp' (binary_two_pow.comp' (unary_sub' hw (const 1))))))
      (listGetDWithInput (encSerializedEncCoins_error_polyTime hcoins)
        (unary_sub' hidx (const 1)) 0)))
    (binary_two_pow.comp' hw)

/-- Assemble all serialized dual-Regev ciphertext bits deterministically in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encryptWithCoinsSerialized
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedEncCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedEncCoins) :
    ComputableInPolyTime
      (fun a => encryptWithCoinsSerialized (n a) (m a) (w a) (publicWord a) (message a) (coins a))
      input encBits := by
  open ComputableInPolyTime in
  unfold encryptWithCoinsSerialized
  exact flatMapToBitsWithInput (unary_range' (unary_add' hm (const 1))) <|
    bitsLow (hw.comp' (fst input encUnary)) (computableInPolyTime_encryptEntry
      (hn.comp' (fst input encUnary)) (hw.comp' (fst input encUnary))
      (hpublicWord.comp' (fst input encUnary)) (hmessage.comp' (fst input encUnary))
      (hcoins.comp' (fst input encUnary)) (snd input encUnary))

/-- Serialized dual-Regev encryption is uniform strict PPT on arbitrary public-key words. -/
@[fun_prop]
theorem isPPTOn_encryptSerialized
    {publicWord : α → List Bool} {message : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool) :
    IsPPTOn input encBits
      (fun a => encryptSerialized (n a) (m a) (w a) (η a) (publicWord a) (message a)) := by
  realize_ppt [encryptSerialized]

/-- Compute the dual-Regev decryption residue `c₀ - ⟨e, b⟩` modulo `2 ^ w` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decryptResidue
    {secretWord ciphertextWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptResidue (m a) (w a) (secretWord a) (ciphertextWord a))
      input encNat := by
  fun_prop [decryptResidue]

/-- Serialized dual-Regev decryption is computable in polynomial time on arbitrary secret and
ciphertext words. -/
@[fun_prop]
theorem computableInPolyTime_decryptSerialized
    {secretWord ciphertextWord : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecretWord : ComputableInPolyTime secretWord input encBits)
    (hciphertextWord : ComputableInPolyTime ciphertextWord input encBits) :
    ComputableInPolyTime
      (fun a => decryptSerialized (m a) (w a) (secretWord a) (ciphertextWord a))
      input (encOption encBool) := by
  realize_ppt [decryptSerialized]

end PolyTime

/-! ### Reduction from `(m + 1)`-sample Decision LWE -/

/-- Extract the `(m + 1) × n` public key `[u; A]` from columns `1..n` of an `(m + 1)`-sample
decision-LWE word. -/
def lweExtractPublicKey (n m w : ℕ) (lweWord : List Bool) : List Bool :=
  (List.range (m + 1)).flatMap fun i =>
    (List.range n).flatMap fun j =>
      lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord i (j + 1))

/-- Extract the challenge ciphertext `(b, c₀)` from column `0` of an `(m + 1)`-sample decision-LWE
word, adding `message * 2 ^ (w - 1)` to row `0`. -/
def lweExtractChallenge (m n w : ℕ) (lweWord : List Bool) (message : Bool) : List Bool :=
  lowBits w ((Cslib.Matrix.binaryEntry (n + 1) w lweWord 0 0 +
      message.toNat * 2 ^ (w - 1)) % 2 ^ w) ++
    (List.range m).flatMap fun i =>
      lowBits w (Cslib.Matrix.binaryEntry (n + 1) w lweWord (i + 1) 0)

private theorem lweExtractPublicKey_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) :
    lweExtractPublicKey n m w (Cslib.Matrix.toBinary M) =
      serializePublicKey ⟨fun i j => M i.succ j.succ, fun j => M 0 j.succ⟩ := by
  unfold lweExtractPublicKey
  conv_rhs => unfold serializePublicKey; rw [Cslib.Matrix.toBinary_eq]
  simp only [List.flatMap_def, List.map_range_eq_ofFn, _root_.Matrix.of_apply]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))))
  rw [← lowBits_val_natCast, ← Fin.val_succ j, Cslib.Matrix.binaryEntry_toBinary M i j.succ,
    lowBits_eq_ofFn]
  refine Fin.cases rfl (fun _ => rfl) i

/-- Extracting the challenge ciphertext from a canonical `(m + 1) × (n + 1)` binary matrix word
yields the serialized ciphertext `(M_{1..m, 0}, M_{0, 0} + encodeBit w message)`. -/
theorem lweExtractChallenge_toBinary {n m w : ℕ}
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) (message : Bool) :
    lweExtractChallenge m n w (Cslib.Matrix.toBinary M) message =
      serializeCiphertext ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w message⟩ := by
  unfold lweExtractChallenge
  conv_rhs => unfold serializeCiphertext; rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.flatMap_def, List.map_range_eq_ofFn, _root_.Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  congr 1
  · have h0 := Cslib.Matrix.binaryEntry_toBinary M 0 0
    simp only [Fin.val_zero] at h0
    rw [lowBits_mod_two_pow, ← lowBits_val_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, h0, lowBits_eq_ofFn]
    cases message <;> simp [LWE.encodeBit]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    have hi := Cslib.Matrix.binaryEntry_toBinary M i.succ 0
    simp only [Fin.val_zero] at hi
    rw [← lowBits_val_natCast, ← Fin.val_succ i, hi, lowBits_eq_ofFn]

/-- Uniform hidden-bit reduction turning an `(m + 1)`-sample `DecisionLWE` challenge matrix word
into a dual-Regev IND-CPA challenge, matching `encryptSerialized`'s `validPublicKeyWord` guard. -/
noncomputable def lweDistinguisher (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Distinguisher := fun security lweWord => do
  let pkWord := lweExtractPublicKey (n security) (m security) (w security) lweWord
  let choice ← adversary.choose security pkWord
  let bit ← ProbComp.uniform Bool
  let msg := if bit then choice.msg₁ else choice.msg₀
  let ctWord :=
    if validPublicKeyWord (n security) (m security) (w security) pkWord then
      lweExtractChallenge (m security) (n security) (w security) lweWord msg
    else
      []
  let guess ← adversary.guess security choice.state ctWord
  return guess ^^ bit

section DistinguisherPolyTime

variable {α : Type} {input : α ↪ List Bool} {n m w : α → ℕ}

/-- Extract the serialized dual-Regev public key `[u; A]` from a Decision-LWE word in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lweExtractPublicKey {lweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlweWord : ComputableInPolyTime lweWord input encBits) :
    ComputableInPolyTime (fun a => lweExtractPublicKey (n a) (m a) (w a) (lweWord a))
      input encBits := by
  open ComputableInPolyTime in
  unfold lweExtractPublicKey
  have h1 := fst input encUnary
  have h11 := h1.comp' (fst (encProd input encUnary) encUnary)
  exact flatMapToBitsWithInput (unary_range' (unary_add' hm (const 1))) <|
    flatMapToBitsWithInput (unary_range' (hn.comp' h1)) <| bitsLow (hw.comp' h11) <|
      matrixBinaryEntry (unary_add' (hn.comp' h11) (const 1)) (hw.comp' h11) (hlweWord.comp' h11)
        ((snd input encUnary).comp' (fst (encProd input encUnary) encUnary))
        (unary_add' (snd _ _) (const 1))

/-- Extract the serialized dual-Regev challenge ciphertext from column `0` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lweExtractChallenge {lweWord : α → List Bool} {message : α → Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hlweWord : ComputableInPolyTime lweWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool) :
    ComputableInPolyTime (fun a => lweExtractChallenge (m a) (n a) (w a) (lweWord a) (message a))
      input encBits := by
  open ComputableInPolyTime in
  unfold lweExtractChallenge
  exact bitsAppend (bitsLow hw <| binary_mod' (binary_add'
      (matrixBinaryEntry (unary_add' hn (const 1)) hw hlweWord (const 0) (const 0))
      (binary_mul' (unary_to_binary.comp' (bool_toUnary.comp' hmessage))
        (binary_two_pow.comp' (unary_sub' hw (const 1)))))
    (binary_two_pow.comp' hw)) (flatMapToBitsWithInput (unary_range' hm) <|
      bitsLow (hw.comp' (fst input encUnary)) <| matrixBinaryEntry
        (unary_add' (hn.comp' (fst input encUnary)) (const 1)) (hw.comp' (fst input encUnary))
        (hlweWord.comp' (fst input encUnary)) (unary_add' (snd input encUnary) (const 1)) (const 0))

end DistinguisherPolyTime

/-- Efficient parameter schedules make `lweDistinguisher` one uniform strict PPT distinguisher. -/
theorem isPPT_lweDistinguisher {n m w : ℕ → ℕ} {adversary : Encryption.Adversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hadversary : adversary.IsPPT) : IsPPT encBool (lweDistinguisher n m w adversary) := by
  unfold lweDistinguisher
  refine IsPPTOn.bind_with
    (IsPPTOn.preprocess hadversary.choose (prepare := fun p : ℕ × List Bool =>
      (p.1, lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2)) (by fun_prop))
    ((isPPTOn_uniform_bool _).bind_with <|
      (IsPPTOn.preprocess hadversary.guess
        (prepare := fun p : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          (p.1.1.1, p.1.2.state,
            if validPublicKeyWord (n p.1.1.1) (m p.1.1.1) (w p.1.1.1)
                (lweExtractPublicKey (n p.1.1.1) (m p.1.1.1) (w p.1.1.1) p.1.1.2) then
              lweExtractChallenge (m p.1.1.1) (n p.1.1.1) (w p.1.1.1) p.1.1.2
                (if p.2 = true then p.1.2.msg₁ else p.1.2.msg₀)
            else []))
        (by realize_ppt)).bind_with (by fun_prop))

/-! ### Exact game identities and hybrid security proof -/

/-- On real `(m + 1)`-sample LWE instances, `lweDistinguisher` simulates `Encryption.publicKeyGame`
over a uniform serialized public key `(A, u)` with a uniformly chosen hidden challenge bit. -/
private theorem distinguishingGame_realEnsemble (n m w η : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    distinguishingGame
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
        (lweDistinguisher n m w adversary security) =
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        (Encryption.publicKeyGame
          ((PMF.uniformOfFintype (PublicKey (n security) (m security) (w security))).map
            serializePublicKey)
          (fun k => encryptSerialized (n k) (m k) (w k) (η k))
          adversary bit security).map fun guess => guess ^^ bit) := by
  simp only [distinguishingGame_eq_bind, lweDistinguisher, LWE.realEnsemble, LWE.publicMatrixLaw,
    LWE.publicMatrix, Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte, PMF.map,
    rhl_inline, lweExtractPublicKey_toBinary, lweExtractChallenge_toBinary, ProbComp.eval_uniform]
  rw [PMF.pi_fin_succ (m security) (LWE.noiseLaw (w security) (η security)),
    ← LWE.eval_errorVector_mod (m security) (w security) (η security)]
  simp only [LWE.noiseLaw, PMF.map, rhl_inline, Fin.cons_zero, Fin.cons_succ]
  rw [← uniform_split_publicKey (m := m security) (n := n security) (w := w security)]
  simp only [rhl_inline]
  rhl_swap left bit to_front
  rhl_swap left publicPart after bit
  rhl_swap left choice after publicPart
  refine congrArg (PMF.bind _) (funext fun bit => congrArg (PMF.bind _) (funext fun M =>
    congrArg (PMF.bind _) (funext fun choice => ?_)))
  have hser : serializePublicKey
      (⟨fun i j => M i.succ j, fun j => M 0 j⟩ :
        PublicKey (n security) (m security) (w security)) = Cslib.Matrix.toBinary M :=
    congrArg Cslib.Matrix.toBinary (Matrix.ext fun i j => Fin.cases rfl (fun _ => rfl) i)
  rw [hser]
  by_cases hval : validPublicKeyWord (n security) (m security) (w security)
      (Cslib.Matrix.toBinary M) = true
  · rw [eval_encryptSerialized_of_valid hval, ← hser, decodePublicKey_serializePublicKey]
    simp only [hser, hval, ↓reduceIte, encrypt, LWE.eval_sampleVector, PMF.map, rhl_inline]
    rhl_swap right x₀ after s
    rfl
  · have hinv := Bool.eq_false_iff.mpr hval
    simp only [encryptSerialized_eq_pure_nil_of_invalid hinv, hinv, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

/-- Under a uniform serialized public key `(A, u)`, any IND-CPA adversary's distinguishing
advantage is at most twice the `(m + 1)`-sample `DecisionLWE` advantage of `lweDistinguisher`. -/
private theorem advantage_publicKeyGame_uniform_le (n m w η : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    let unifPK := (PMF.uniformOfFintype (PublicKey (n security) (m security) (w security))).map
      serializePublicKey
    let enc := fun k => encryptSerialized (n k) (m k) (w k) (η k)
    Game.advantage
        (Encryption.publicKeyGame unifPK enc adversary false security)
        (Encryption.publicKeyGame unifPK enc adversary true security) ≤
      2 * Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweDistinguisher n m w adversary security))
        (distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweDistinguisher n m w adversary security)) := by
  intro unifPK enc
  let idealCipher : Game := do
    let pk ← PMF.uniformOfFintype (PublicKey (n security) (m security) (w security))
    let choice ← ProbComp.eval (adversary.choose security (serializePublicKey pk))
    let c ← PMF.uniformOfFintype (Ciphertext (m security) (w security))
    ProbComp.eval (adversary.guess security choice.state
      (if validPublicKeyWord (n security) (m security) (w security) (serializePublicKey pk) then
        serializeCiphertext c else []))
  have hunif : distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security)
        (lweDistinguisher n m w adversary security) =
      ((PMF.uniformOfFintype Bool).bind fun bit => idealCipher.map (· ^^ bit)) := by
    simp only [distinguishingGame_eq_bind, lweDistinguisher, LWE.uniformEnsemble, idealCipher,
      rhl_inline, lweExtractPublicKey_toBinary, lweExtractChallenge_toBinary, ProbComp.eval_uniform]
    rw [← uniform_split_lweMatrix]
    simp only [rhl_inline, _root_.Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rhl_swap left bit to_front
    rhl_swap left choice after pk
    refine congrArg (PMF.bind _) (funext fun bit => congrArg (PMF.bind _) (funext fun pk =>
      congrArg (PMF.bind _) (funext fun choice => ?_)))
    by_cases hval : validPublicKeyWord (n security) (m security) (w security)
        (serializePublicKey pk) = true
    · simp only [hval, ↓reduceIte, PMF.map, Function.comp_def]
      let pad := LWE.encodeBit (w security) (if bit then choice.msg₁ else choice.msg₀)
      relabel_uniform (Equiv.mk (fun c : Ciphertext _ _ => ⟨c.vector, c.scalar + pad⟩)
        (fun c => ⟨c.vector, c.scalar - pad⟩)
        (fun _ => by ext <;> simp) (fun _ => by ext <;> simp)) with c
    · simp only [Bool.eq_false_iff.mpr hval, Bool.false_eq_true, ↓reduceIte, PMF.map,
        Function.comp_def]
  rw [distinguishingGame_realEnsemble, hunif]
  simpa only [Game.advantage_self, add_zero] using Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => Encryption.publicKeyGame unifPK enc adversary bit security) (fun _ => idealCipher)

private theorem any_id_ofFn_of_ne_false {m : ℕ} {b : Fin m → Bool} (hb : b ≠ fun _ => false) :
    (List.ofFn b).any id = true := by
  by_contra h
  apply hb
  funext i
  simp only [Bool.not_eq_true, List.any_eq_false, List.mem_ofFn, id_eq,
    forall_exists_index, forall_apply_eq_imp_iff] at h
  exact h i

private def pivotOf {m : ℕ} (b : {b : Fin m → Bool // b ≠ fun _ => false}) : Fin m :=
  ⟨(List.ofFn b.val).findIdx id,
    (findIdx_lt_of_any_id (any_id_ofFn_of_ne_false b.property)).1.trans_eq List.length_ofFn⟩

private theorem pivotOf_true {m : ℕ} (b : {b : Fin m → Bool // b ≠ fun _ => false}) :
    b.val (pivotOf b) = true := by
  have hget := (findIdx_lt_of_any_id (any_id_ofFn_of_ne_false b.property)).2
  have hlt : (List.ofFn b.val).findIdx id < m := (pivotOf b).isLt
  simpa [pivotOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt] using hget

private def nonzeroEquivOfEquivFin {α : Type*} {k : ℕ} (e : α ≃ Fin (2 ^ k)) {z : α}
    (hz : e z = 0) : Fin (2 ^ k - 1) ≃ {x : α // x ≠ z} :=
  let c : Fin (2 ^ k - 1 + 1) ≃ Fin (2 ^ k) := finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  { toFun := fun r => ⟨e.symm (c r.succ), fun h =>
      Fin.succ_ne_zero r (c.injective
        ((show c r.succ = 0 by simpa [hz] using congrArg e h).trans (by simp [c])))⟩
    invFun := fun x => (c.symm (e x.val)).pred fun h =>
      x.property (e.injective (hz ▸ c.symm.injective (h.trans (by simp [c]))))
    left_inv := fun r => by simp
    right_inv := fun x => Subtype.ext (by simp) }

private def nonzeroBitsEquiv (m : ℕ) :
    Fin (2 ^ m - 1) ≃ {b : Fin m → Bool // b ≠ fun _ => false} :=
  nonzeroEquivOfEquivFin (BitString.equivFin m) (Fin.ext (BitString.val_equivFin_false m))

private theorem syndromeEquivBits_left_inv {n w : ℕ} (u : Fin n → ZMod (2 ^ w)) :
    decodeSyndromeWord n w (List.ofFn (ofList (n * w)
      (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u)))) = u := by
  have hof : List.ofFn (ofList (n * w)
      (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u))) =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u) :=
    ofFn_ofList (by simp)
  funext j
  change Cslib.Matrix.ofBinary 1 n w _ 0 j = u j
  rw [hof, Cslib.Matrix.ofBinary_toBinary]
  rfl

private theorem syndromeEquivBits_right_inv {n w : ℕ} (b : BitString (n * w)) :
    ofList (n * w) (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 =>
      decodeSyndromeWord n w (List.ofFn b))) = b := by
  have hof : (_root_.Matrix.of fun _ : Fin 1 => decodeSyndromeWord n w (List.ofFn b)) =
      Cslib.Matrix.ofBinary 1 n w (List.ofFn b) :=
    Matrix.ext fun r _ => by
      rw [Fin.eq_zero r]
      rfl
  rw [hof, Cslib.Matrix.toBinary_ofBinary (by simp), ofList_ofFn]

private def syndromeEquivBits (n w : ℕ) : (Fin n → ZMod (2 ^ w)) ≃ BitString (n * w) where
  toFun u := ofList (n * w) (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => u))
  invFun b := decodeSyndromeWord n w (List.ofFn b)
  left_inv := syndromeEquivBits_left_inv
  right_inv := syndromeEquivBits_right_inv

private theorem syndromeEquivBits_zero (n w : ℕ) :
    syndromeEquivBits n w 0 = fun _ => false := by
  rw [← Equiv.eq_symm_apply]
  funext j
  simp only [syndromeEquivBits, Equiv.coe_fn_symm_mk, decodeSyndromeWord,
    Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry_eq_sum_of_bits,
    List.getD_eq_getElem?_getD, List.ofFn_const, List.getElem?_replicate, Pi.zero_apply]
  rw [Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp, Nat.cast_zero]

private def nonzeroSyndromeEquiv (n w : ℕ) :
    Fin (2 ^ (n * w) - 1) ≃ {u : Fin n → ZMod (2 ^ w) // u ≠ 0} :=
  nonzeroEquivOfEquivFin ((syndromeEquivBits n w).trans (BitString.equivFin (n * w)))
    (by simp [syndromeEquivBits_zero, Fin.ext_iff])

private theorem adjustMatrixEquiv_left_inv {n m w : ℕ} (b : Fin m → Bool) (i₀ : Fin m)
    (hi₀ : b i₀ = true) (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (fun i j => if i = i₀ then
      (castVector w (fun r => ((b r).toNat : ℤ)) ᵥ* adjustMatrix b i₀ A (A i₀)) j
      else adjustMatrix b i₀ A (A i₀) i j) = A := by
  ext i j
  by_cases hi : i = i₀
  · subst hi
    simp [vecMul_adjustMatrix b hi₀ A (A i)]
  · simp [adjustMatrix, hi]

private theorem adjustMatrixEquiv_right_inv {n m w : ℕ} (b : Fin m → Bool) (i₀ : Fin m)
    (hi₀ : b i₀ = true) (A' : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    adjustMatrix b i₀
      (fun i j => if i = i₀ then (castVector w (fun r => ((b r).toNat : ℤ)) ᵥ* A') j else A' i j)
      (fun j => (castVector w (fun r => ((b r).toNat : ℤ)) ᵥ* A') j) = A' := by
  ext i j
  by_cases hi : i = i₀
  · subst hi
    simp only [adjustMatrix, ↓reduceIte]
    have hrest :
        (∑ r ∈ Finset.univ.erase i,
            if b r then
              if r = i then (castVector w (fun s => ((b s).toNat : ℤ)) ᵥ* A') j else A' r j
            else 0) =
          ∑ r ∈ Finset.univ.erase i, ((b r).toNat : ZMod (2 ^ w)) * A' r j :=
      Finset.sum_congr rfl fun r hr => by
        have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        cases b r <;> simp [hne]
    rw [hrest]
    simp only [_root_.Matrix.vecMul, dotProduct, castVector, Int.cast_natCast]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi₀, Bool.toNat_true, Nat.cast_one,
      one_mul, add_sub_cancel_right]
  · simp [adjustMatrix, hi]

private def adjustMatrixEquiv {n m w : ℕ} (b : Fin m → Bool) (i₀ : Fin m) (hi₀ : b i₀ = true) :
    _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) ≃
      _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) where
  toFun A := adjustMatrix b i₀ A (A i₀)
  invFun A' := fun i j =>
    if i = i₀ then (castVector w (fun r => ((b r).toNat : ℤ)) ᵥ* A') j else A' i j
  left_inv := adjustMatrixEquiv_left_inv b i₀ hi₀
  right_inv A' := by simpa only [↓reduceIte] using adjustMatrixEquiv_right_inv b i₀ hi₀ A'

private def rowSwapEquiv {n m w : ℕ} (i₀ : Fin m) :
    (Fin n → ZMod (2 ^ w)) × _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) ≃
      (Fin n → ZMod (2 ^ w)) × _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) where
  toFun p := (p.2 i₀, p.2.updateRow i₀ p.1)
  invFun p := (p.2 i₀, p.2.updateRow i₀ p.1)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)

private theorem adjustMatrix_updateRow {n m w : ℕ} (b : Fin m → Bool) (i₀ : Fin m)
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (u v : Fin n → ZMod (2 ^ w)) :
    adjustMatrix b i₀ (A.updateRow i₀ u) v = adjustMatrix b i₀ A v := by
  ext i j
  by_cases hi : i = i₀
  · subst hi
    simp only [adjustMatrix, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by
      simp [_root_.Matrix.updateRow_ne (Finset.mem_erase.mp hr).1]
  · simp [adjustMatrix, hi]

/-- Uniform-matrix, uniform-nonzero-binary-secret dual-Regev public-key distribution `(A, eᵀ A)`
with `e ∈ {0, 1}^m \ {0}`. -/
private noncomputable def nonzeroSecretPublicKeyLaw (n m w : ℕ) (hm : 0 < m) :
    PMF (PublicKey n m w) :=
  letI : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} :=
    ⟨⟨fun _ => true, fun h => by simpa using congrFun h ⟨0, hm⟩⟩⟩
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype {b : Fin m → Bool // b ≠ fun _ => false}).map fun b =>
      publicKeyOf A (fun i => ((b.val i).toNat : ℤ))

private noncomputable def nonzeroSecretMatrixKernel (n m w : ℕ) (hm : 0 < m)
    (u : Fin n → ZMod (2 ^ w)) : PMF (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :=
  letI : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} := ⟨nonzeroBitsEquiv m ⟨0,
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')⟩⟩
  (PMF.uniformOfFintype {b : Fin m → Bool // b ≠ fun _ => false}).bind fun b =>
    (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
      adjustMatrix b.val (pivotOf b) A u

private theorem nonzeroSecretPublicKeyLaw_eq_bind {n m w : ℕ} (hm : 0 < m) :
    nonzeroSecretPublicKeyLaw n m w hm =
      ((PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun u =>
        (nonzeroSecretMatrixKernel n m w hm u).map (u, ·)).map fun p => ⟨p.2, p.1⟩ := by
  let : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} := ⟨nonzeroBitsEquiv m ⟨0,
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')⟩⟩
  have hrow (b : {b : Fin m → Bool // b ≠ fun _ => false}) :
      (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind (fun u =>
        (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
          (⟨adjustMatrix b.val (pivotOf b) A u, u⟩ : PublicKey n m w)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
        publicKeyOf A (fun i => ((b.val i).toNat : ℤ)) := by
    rw [PMF.uniformOfFintype_bind_map]
    trans ((PMF.uniformOfFintype ((Fin n → ZMod (2 ^ w)) ×
        _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun p =>
      publicKeyOf (adjustMatrixEquiv b.val (pivotOf b) (pivotOf_true b) p.2)
        (fun i => ((b.val i).toNat : ℤ)))
    · relabel_uniform ← rowSwapEquiv (pivotOf b) with p
      rcases p with ⟨u, A⟩
      exact PublicKey.ext (adjustMatrix_updateRow b.val (pivotOf b) A u (A (pivotOf b)))
        (vecMul_adjustMatrix b.val (pivotOf_true b) A (A (pivotOf b))).symm
    · rw [show (fun p : (Fin n → ZMod (2 ^ w)) × _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) =>
          publicKeyOf (adjustMatrixEquiv b.val (pivotOf b) (pivotOf_true b) p.2)
            (fun i => ((b.val i).toNat : ℤ))) =
          (fun A => publicKeyOf (adjustMatrixEquiv b.val (pivotOf b) (pivotOf_true b) A)
            (fun i => ((b.val i).toNat : ℤ))) ∘ Prod.snd from rfl,
        ← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd]
      relabel_uniform adjustMatrixEquiv b.val (pivotOf b) (pivotOf_true b) with A
  calc nonzeroSecretPublicKeyLaw n m w hm
      = (PMF.uniformOfFintype {b : Fin m → Bool // b ≠ fun _ => false}).bind fun b =>
          (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
            publicKeyOf A (fun i => ((b.val i).toNat : ℤ)) := by
          unfold nonzeroSecretPublicKeyLaw
          pmf_swap
    _ = (PMF.uniformOfFintype {b : Fin m → Bool // b ≠ fun _ => false}).bind fun b =>
          (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun u =>
            (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
              (⟨adjustMatrix b.val (pivotOf b) A u, u⟩ : PublicKey n m w) :=
          congrArg (PMF.bind _) (funext fun b => (hrow b).symm)
    _ = ((PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun u =>
          (nonzeroSecretMatrixKernel n m w hm u).map (u, ·)).map fun p => ⟨p.2, p.1⟩ := by
          simp only [nonzeroSecretMatrixKernel, pmf_norm]
          pmf_swap

private theorem map_syndrome_nonzeroSecretPublicKeyLaw {n m w : ℕ} (hm : 0 < m) :
    (nonzeroSecretPublicKeyLaw n m w hm).map PublicKey.syndrome =
      PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)) := by
  rw [nonzeroSecretPublicKeyLaw_eq_bind hm]
  simp [pmf_norm, PMF.map, PMF.bind_const]

private theorem exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw {n m w : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hw : 0 < w) :
    ∃ pk ∈ ({pk : PublicKey n m w | pk.syndrome ≠ 0} : Set _),
      pk ∈ (nonzeroSecretPublicKeyLaw n m w hm).support := by
  let : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} := ⟨nonzeroBitsEquiv m ⟨0,
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')⟩⟩
  let u := nonzeroSyndromeEquiv n w ⟨0,
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.mul_pos hn hw).ne')⟩
  let b := nonzeroBitsEquiv m ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')⟩
  refine ⟨⟨adjustMatrix b.val (pivotOf b) 0 u.val, u.val⟩, u.property, ?_⟩
  rw [nonzeroSecretPublicKeyLaw_eq_bind hm]
  simp only [nonzeroSecretMatrixKernel, PMF.mem_support_map_iff, PMF.mem_support_bind_iff]
  exact ⟨(u.val, adjustMatrix b.val (pivotOf b) 0 u.val),
    ⟨u.val, PMF.mem_support_uniformOfFintype _, _,
      ⟨b, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩,
    rfl⟩

private theorem nonzeroSecretPublicKeyLaw_syndrome_zero_mass {n m w : ℕ} (hm : 0 < m) :
    (nonzeroSecretPublicKeyLaw n m w hm).toOuterMeasure {pk | pk.syndrome ≠ 0}ᶜ =
      ((2 ^ (n * w) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpre : ({pk : PublicKey n m w | pk.syndrome ≠ 0}ᶜ : Set _) =
      PublicKey.syndrome ⁻¹' {0} := by
    ext pk
    simp
  rw [hpre, ← PMF.toOuterMeasure_map_apply, map_syndrome_nonzeroSecretPublicKeyLaw hm,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp [ZMod.card, ← pow_mul, Nat.mul_comm]

private theorem eval_idealKeyGenSerialized_fst_eq_filter {n m w : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : 0 < w) :
    let : NeZero (2 ^ m - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')).ne'⟩
    let : NeZero (2 ^ (n * w) - 1) :=
      ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.mul_pos hn hw).ne')).ne'⟩
    ((PMF.uniformOfFintype (Fin (2 ^ m - 1))).bind fun eRaw =>
      (PMF.uniformOfFintype (Fin (2 ^ (n * w) - 1))).bind fun uRaw =>
        (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map fun A =>
          publicKeyFromSyndrome n m w
            ⟨List.ofFn fun i => List.ofFn fun j => (A i j).val, lowBits m (eRaw.val + 1)⟩
            (lowBits (n * w) (uRaw.val + 1))) =
      ((nonzeroSecretPublicKeyLaw n m w hm).filter {pk | pk.syndrome ≠ 0}
        (exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw hn hm hw)).map
        serializePublicKey := by
  intro _ _
  let : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} := ⟨nonzeroBitsEquiv m 0⟩
  let μ := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let u0 := nonzeroSyndromeEquiv n w 0
  let sU : Finset (Fin n → ZMod (2 ^ w)) := Finset.univ.erase 0
  have hsU : sU.Nonempty := ⟨u0.val, by simp [sU, u0.property]⟩
  let : Nonempty sU := ⟨⟨_, hsU.choose_spec⟩⟩
  have hU : ∃ u ∈ ({u | u ≠ 0} : Set _), u ∈ μ.support := ⟨u0.val, u0.property, by simp [μ]⟩
  have hfltU : μ.filter {u | u ≠ 0} hU = (PMF.uniformOfFintype (Fin (2 ^ (n * w) - 1))).map
      fun uRaw => (nonzeroSyndromeEquiv n w uRaw).val := by
    rw [Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const hsU (ν := μ.filter {u | u ≠ 0} hU)
        (c := ((2 ^ w : ℝ≥0∞) ^ n)⁻¹ * (μ.toOuterMeasure {u | u ≠ 0})⁻¹) fun u => by
          by_cases hu : u = 0
          · simp [PMF.filter_apply, sU, hu]
          · simp [PMF.filter_apply, sU, hu, μ],
      ← Probability.PMF.uniformOfFintype_finset_map_val]
    relabel_uniform ((nonzeroSyndromeEquiv n w).trans
      (Equiv.subtypeEquivRight fun _ => by simp [sU])).symm with u
    simp
  have hfilt : (nonzeroSecretPublicKeyLaw n m w hm).filter {pk | pk.syndrome ≠ 0}
      (exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw hn hm hw) =
      ((μ.filter {u | u ≠ 0} hU).bind fun u =>
        (nonzeroSecretMatrixKernel n m w hm u).map (u, ·)).map fun p => ⟨p.2, p.1⟩ := by
    generalize_proofs hp
    revert hp
    rw [nonzeroSecretPublicKeyLaw_eq_bind hm]
    intro hp
    have ⟨_, hS, hsupp⟩ := hp
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsupp
    have hpair : ∃ z ∈ Prod.fst ⁻¹' {u | u ≠ 0},
        z ∈ (μ.bind fun u => (nonzeroSecretMatrixKernel n m w hm u).map (u, ·)).support :=
      ⟨z, hS, hz⟩
    exact (Probability.PMF.filter_map _ _ _ hp hpair).trans
      (congrArg (PMF.map _) (Probability.PMF.filter_bind_pair μ _ {u | u ≠ 0} hpair hU))
  rw [hfilt, hfltU]
  simp only [nonzeroSecretMatrixKernel, pmf_norm]
  pmf_swap with uRaw
  relabel_uniform (nonzeroBitsEquiv m) with eRaw
  refine congrArg (fun f => PMF.map f _) (funext fun A => ?_)
  have hlow {k : ℕ} (r : Fin (2 ^ k - 1)) : List.ofFn ((BitString.equivFin k).symm
      (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow) r.succ)) = lowBits k (r.val + 1) := by
    simpa using (lowBits_eq_ofFn_equivFin_symm k
      (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow) r.succ)).symm
  let inputs : SerializedKeyInputs :=
    ⟨List.ofFn fun i => List.ofFn fun j => (A i j).val, lowBits m (eRaw.val + 1)⟩
  have hdec : decodeKeyInputs n m w inputs = (A, (nonzeroBitsEquiv m eRaw).val) :=
    Prod.ext (Matrix.ext fun i j => by simp [decodeKeyInputs, inputs]) (funext fun i => by
      simpa [decodeKeyInputs, inputs, nonzeroBitsEquiv, nonzeroEquivOfEquivFin] using
        getD_lowBits i.isLt)
  have hpiv : inputs.bits.findIdx id = (pivotOf (nonzeroBitsEquiv m eRaw)).val := by
    simpa [pivotOf, inputs, nonzeroBitsEquiv, nonzeroEquivOfEquivFin] using
      congrArg (List.findIdx id) (hlow eRaw).symm
  simpa only [hdec, Function.comp_apply, nonzeroSyndromeEquiv, nonzeroEquivOfEquivFin,
      syndromeEquivBits, Equiv.coe_fn_mk, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
      hlow uRaw] using
    publicKeyFromSyndrome_eq (n := n) (w := w) inputs (lowBits (n * w) (uRaw.val + 1))
      (pivotOf (nonzeroBitsEquiv m eRaw)) hpiv

private theorem advantage_keyGenSerialized_fst_filtered_le {n m w : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hw : 0 < w) (D : List Bool → ProbComp Bool) :
    let idealNZ := ((nonzeroSecretPublicKeyLaw n m w hm).filter {pk | pk.syndrome ≠ 0}
      (exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw hn hm hw)).map
      serializePublicKey
    Game.advantage
        (distinguishingGame ((ProbComp.eval (keyGenSerialized n m w)).map Prod.fst) D)
        (distinguishingGame idealNZ D) ≤
      (1 : ℝ≥0) / 2 ^ (m + 2) := by
  intro idealNZ
  let : NeZero (2 ^ m - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')).ne'⟩
  let : NeZero (2 ^ (n * w) - 1) :=
    ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.mul_pos hn hw).ne')).ne'⟩
  let K (eRaw uRaw : ℕ) : Game :=
    (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
      ProbComp.eval (D (publicKeyFromSyndrome n m w
        ⟨List.ofFn fun i => List.ofFn fun j => (A i j).val, lowBits m (eRaw + 1)⟩
        (lowBits (n * w) (uRaw + 1))))
  let mid (eRaw : ℕ) : Game :=
    (ProbComp.eval (sampleModNat (n * w + m + 3) (2 ^ (n * w) - 1))).bind (K eRaw)
  have hreal : distinguishingGame ((ProbComp.eval (keyGenSerialized n m w)).map Prod.fst) D =
      (ProbComp.eval (sampleModNat (2 * m + 3) (2 ^ m - 1))).bind mid := by
    rw [keyGenSerialized, ite_eq_left ⟨hn, hm, hw⟩, sampleKeyInputsSerialized, ite_eq_left hm]
    simp only [distinguishingGame_eq_bind, pmf_norm,
      ProbComp.eval_replicate_replicate_sampleBinaryNat, mid, K]
    pmf_swap
  have hideal : distinguishingGame idealNZ D =
      (PMF.uniformOfFintype (Fin (2 ^ m - 1))).bind fun eRaw =>
        (PMF.uniformOfFintype (Fin (2 ^ (n * w) - 1))).bind fun uRaw => K eRaw.val uRaw.val := by
    simp only [idealNZ, ← eval_idealKeyGenSerialized_fst_eq_filter hn hm hw,
      distinguishingGame_eq_bind, pmf_norm, K]
  have hsub (a k : ℕ) (hk : a + (m + 3) = k) :
      ((2 ^ a - 1 : ℕ) : ℝ≥0) / 2 ^ k ≤ (1 : ℝ≥0) / 2 ^ (m + 3) := by
    rw [← hk, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add (2 : ℝ≥0) a]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ a) 1) zero_le
  have h1 := (Game.advantage_bind_sampleModNat_fin_le (2 * m + 3) (2 ^ m - 1) mid).trans
    (hsub m _ (by omega))
  have h2 := (Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (Fin (2 ^ m - 1)))
    (fun eRaw => mid eRaw.val) _ fun eRaw =>
      Game.advantage_bind_sampleModNat_fin_le (n * w + m + 3) (2 ^ (n * w) - 1) (K eRaw.val)).trans
    (hsub (n * w) _ (by omega))
  rw [hreal, hideal]
  refine ((Game.advantage_triangle _ _ _).trans (add_le_add h1 h2)).trans_eq ?_
  rw [← add_div, ← two_mul, show m + 3 = (m + 2) + 1 by omega, pow_succ, mul_comm ((2 : ℝ≥0) ^ _),
    mul_div_mul_left _ _ two_ne_zero]

private theorem advantage_publicKeyGame_filtered_le {n m w η : ℕ → ℕ}
    (adversary : Encryption.Adversary) {security : ℕ} (hn : 0 < n security)
    (hm : 0 < m security) (hw : 0 < w security) :
    let enc := fun k => encryptSerialized (n k) (m k) (w k) (η k)
    let pNZ := nonzeroSecretPublicKeyLaw (n security) (m security) (w security) hm
    let idealNZ := (pNZ.filter {pk | pk.syndrome ≠ 0}
      (exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw hn hm hw)).map
      serializePublicKey
    Game.advantage
        (Encryption.publicKeyGame idealNZ enc adversary false security)
        (Encryption.publicKeyGame idealNZ enc adversary true security) ≤
      2 * Game.advantage
        (Encryption.publicKeyGame (pNZ.map serializePublicKey) enc adversary false security)
        (Encryption.publicKeyGame (pNZ.map serializePublicKey) enc adversary true security) := by
  intro enc pNZ idealNZ
  have hcompl : pNZ.toOuterMeasure {pk | pk.syndrome ≠ 0}ᶜ ≤ 1 / 2 := by
    rw [nonzeroSecretPublicKeyLaw_syndrome_zero_mass hm, one_div]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_self_pow (Nat.mul_pos hn hw).ne' 2)
  simp only [idealNZ, Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte, pmf_norm]
  refine Game.advantage_bind_filter_le_two_mul pNZ {pk | pk.syndrome ≠ 0}
    (exists_nonzero_syndrome_mem_support_nonzeroSecretPublicKeyLaw hn hm hw) _ _ hcompl
    fun pk _ hns => ?_
  have hinv : validPublicKeyWord (n security) (m security) (w security)
      (serializePublicKey pk) = false :=
    Bool.eq_false_iff.mpr fun h => hns ((validPublicKeyWord_serializePublicKey_iff pk).mp h).2
  exact congrArg (PMF.bind _) (funext fun _ => by
    simp [enc, encryptSerialized_eq_pure_nil_of_invalid hinv])

private theorem dist_nonzeroSecretPublicKeyLaw_keyGen_le {n m w : ℕ} (hm : 0 < m) :
    dist (nonzeroSecretPublicKeyLaw n m w hm) ((ProbComp.eval (keyGen n m w)).map Prod.fst) ≤
      (1 : ℝ) / (2 ^ m : ℕ) := by
  let : Nonempty {b : Fin m → Bool // b ≠ fun _ => false} := ⟨nonzeroBitsEquiv m ⟨0,
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne')⟩⟩
  have hkeyGen : (ProbComp.eval (keyGen n m w)).map Prod.fst =
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin m → Bool)).map fun b =>
          publicKeyOf A (fun i => ((b i).toNat : ℤ)) := by
    simp only [keyGen, pmf_norm, LWE.eval_sampleMatrix, ProbComp.eval_replicateFin,
      ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
    rfl
  have hclose_bits : CloseTo (PMF.uniformOfFintype (Fin m → Bool))
      ((PMF.uniformOfFintype {b : Fin m → Bool // b ≠ fun _ => false}).map Subtype.val)
      (((1 : ℝ≥0) / (2 ^ m : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    have hc := Probability.PMF.closeTo_uniformOfFintype_map_of_injective
      (α := {b : Fin m → Bool // b ≠ fun _ => false}) (β := Fin m → Bool) Subtype.val_injective
    have hcard_a : Fintype.card {b : Fin m → Bool // b ≠ fun _ => false} = 2 ^ m - 1 := by
      rw [← Fintype.card_congr (nonzeroBitsEquiv m), Fintype.card_fin]
    have hsub : 2 ^ m - (2 ^ m - 1) = 1 := by
      have := Nat.one_le_two_pow (n := m)
      omega
    rw [show Fintype.card (Fin m → Bool) = 2 ^ m by simp, hcard_a, hsub] at hc
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.two_pow_pos m).ne'), ENNReal.coe_one,
      ENNReal.coe_natCast, Nat.cast_one] using hc
  have hclose : CloseTo ((ProbComp.eval (keyGen n m w)).map Prod.fst)
      (nonzeroSecretPublicKeyLaw n m w hm) (((1 : ℝ≥0) / (2 ^ m : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    rw [hkeyGen]
    refine CloseTo.bind_right _ fun A _ => ?_
    simpa only [PMF.map_comp, Function.comp_def] using
      hclose_bits.map (fun b : Fin m → Bool => publicKeyOf A (fun i => ((b i).toNat : ℤ)))
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
    Probability.closeTo_coe_iff_dist_le.mp hclose.symm

/-- The statistical hiding error `sqrt(2 ^ (w * n) / 2 ^ m)` from replacing `(A, eᵀ A)` by uniform
`(A, u)`. -/
noncomputable def hidingError (n m w : ℕ) : ℝ≥0 :=
  NNReal.sqrt ((2 : ℝ≥0) ^ (w * n) / 2 ^ m)

private theorem advantage_distinguishing_nonzeroSecretPublicKeyLaw_uniform_le {n m w : ℕ}
    (hm : 0 < m) (D : List Bool → ProbComp Bool) :
    2 * Game.advantage
        (distinguishingGame ((nonzeroSecretPublicKeyLaw n m w hm).map serializePublicKey) D)
        (distinguishingGame ((PMF.uniformOfFintype (PublicKey n m w)).map serializePublicKey) D) ≤
      hidingError n m w + 2 / 2 ^ m := by
  refine NNReal.coe_le_coe.mp ?_
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow,
    Game.advantage_eq_nnDist, coe_nnDist, hidingError, Real.coe_sqrt]
  have hd : dist
      (distinguishingGame ((nonzeroSecretPublicKeyLaw n m w hm).map serializePublicKey) D)
      (distinguishingGame ((PMF.uniformOfFintype (PublicKey n m w)).map serializePublicKey) D) ≤
      (1 : ℝ) / (2 : ℝ) ^ m + Real.sqrt ((2 : ℝ) ^ (w * n) / (2 : ℝ) ^ m) / 2 := by
    simp only [distinguishingGame_eq_bind, pmf_norm]
    exact (Probability.PMF.dist_bind_le _ _ _).trans <|
      (dist_triangle _ ((ProbComp.eval (keyGen n m w)).map Prod.fst) _).trans <|
      add_le_add (by simpa [Nat.cast_pow, Nat.cast_ofNat] using
          dist_nonzeroSecretPublicKeyLaw_keyGen_le (n := n) (w := w) hm)
        (dist_keyGen_uniform_le n m w)
  linarith [show 2 * ((1 : ℝ) / (2 : ℝ) ^ m) = 2 / (2 : ℝ) ^ m by ring]

/-- When any dimension is zero (`¬(0 < n security ∧ 0 < m security ∧ 0 < w security)`),
`encryptSerialized` fails closed to `pure []` independent of the challenge bit, giving exact
`Encryption.advantage = 0`. -/
theorem advantage_game_eq_zero_of_degenerate (n m w η : ℕ → ℕ) (adversary : Encryption.Adversary)
    {security : ℕ} (hdeg : ¬(0 < n security ∧ 0 < m security ∧ 0 < w security)) :
    Encryption.advantage
      (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary) security = 0 := by
  have hinv (pk : List Bool) : validPublicKeyWord (n security) (m security) (w security) pk =
      false := by
    simp only [validPublicKeyWord, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inl fun h => hdeg ⟨h.1, h.2.1, h.2.2.1⟩
  have heq :
      ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false security) =
      ProbComp.eval (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true security) := by
    simp only [Encryption.eval_game_eq_publicKeyGame, Encryption.publicKeyGame,
      Encryption.publicKeyGameOn, ↓reduceIte]
    exact congrArg (PMF.bind _) (funext fun pk => congrArg (PMF.bind _) (funext fun choice => by
      simp [encryptSerialized_eq_pure_nil_of_invalid (hinv pk)]))
  rw [Encryption.advantage, heq, Game.advantage_self]

/-- Concrete chosen-message bound for hardened serialized dual-Regev in terms of one uniform
hidden-bit `(m + 1)`-sample decision-LWE distinguisher plus the statistical public-key hiding term.
-/
theorem advantage_game_le (n m w η : ℕ → ℕ) (adversary : Encryption.Adversary) (security : ℕ) :
    Encryption.advantage
      (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
        (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary) security ≤
      4 * Game.advantage
        (distinguishingGame
          (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweDistinguisher n m w adversary security))
        (distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w security)
          (lweDistinguisher n m w adversary security)) +
        3 * hidingError (n security) (m security) (w security) := by
  let enc := fun k => encryptSerialized (n k) (m k) (w k) (η k)
  let hE := hidingError (n security) (m security) (w security)
  by_cases hpos : 0 < n security ∧ 0 < m security ∧ 0 < w security
  · rcases hpos with ⟨hn, hm, hw⟩
    have h2wn : (2 : ℝ≥0) ≤ 2 ^ (w security * n security) := by
      exact_mod_cast Nat.le_self_pow (Nat.mul_pos hw hn).ne' 2
    by_cases hm4 : m security < 4
    · have hhalf : (1 / 2 : ℝ≥0) ≤ hE := by
        rw [show hE = hidingError _ _ _ from rfl, hidingError,
          ← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ≥0) ≤ _) zero_le two_ne_zero, NNReal.sq_sqrt,
          div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ≥0) ^ m security ≤ 2 ^ 3).trans
          ((show (2 : ℝ≥0) ^ 3 = 2 * 2 ^ 2 by norm_num).trans_le
            (mul_le_mul_of_nonneg_right h2wn zero_le))
      exact (Game.advantage_le_one _ _).trans <| (NNReal.coe_le_coe.mp (by norm_num) :
          (1 : ℝ≥0) ≤ 3 * (1 / 2 : ℝ≥0)).trans <|
        (mul_le_mul_of_nonneg_left hhalf zero_le).trans (le_add_of_nonneg_left zero_le)
    · let pNZ := nonzeroSecretPublicKeyLaw (n security) (m security) (w security) hm
      let keyD := Encryption.keyDistinguisher enc adversary security
      have hsmall : (9 : ℝ≥0) / (2 * 2 ^ m security) ≤ hE := by
        rw [show hE = hidingError _ _ _ from rfl, hidingError,
          ← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero, NNReal.sq_sqrt, div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h16 : (16 : ℝ≥0) ≤ 2 ^ m security := (show (16 : ℝ≥0) = 2 ^ 4 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
        calc (9 : ℝ≥0) ^ 2 * 2 ^ m security ≤ 4 * 16 * 2 * 2 ^ m security :=
              mul_le_mul_of_nonneg_right (by norm_num) zero_le
          _ ≤ 4 * 2 ^ m security * 2 ^ (w security * n security) * 2 ^ m security := by gcongr
          _ = 2 ^ (w security * n security) * (2 * 2 ^ m security) ^ 2 := by ring
      rw [Encryption.advantage, Encryption.eval_game_eq_publicKeyGame,
        Encryption.eval_game_eq_publicKeyGame]
      have hmid := (Encryption.advantage_publicKeyGame_le (pNZ.map serializePublicKey) _ enc
        adversary security).trans (add_le_add
          (advantage_distinguishing_nonzeroSecretPublicKeyLaw_uniform_le hm keyD)
          (advantage_publicKeyGame_uniform_le n m w η adversary security))
      have hstep := (Encryption.advantage_publicKeyGame_le _ _ enc adversary security).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          (advantage_keyGenSerialized_fst_filtered_le hn hm hw keyD) zero_le)
          ((advantage_publicKeyGame_filtered_le (η := η) adversary hn hm hw).trans
            (mul_le_mul_of_nonneg_left hmid zero_le)))
      calc Game.advantage _ _ ≤ _ := hstep
        _ = 4 * Game.advantage _ _ + 2 * hE + (9 : ℝ≥0) / (2 * 2 ^ m security) := by
              rw [show m security + 2 = m security + 1 + 1 by omega, pow_succ, pow_succ]
              field_simp [pow_ne_zero (m security) two_ne_zero]
              ring
        _ ≤ 4 * Game.advantage _ _ + 2 * hE + hE := add_le_add le_rfl hsmall
        _ = _ := by ring
  · exact (advantage_game_eq_zero_of_degenerate n m w η adversary hpos) ▸ zero_le

open Filter in
/-- Dual-Regev encryption is IND-CPA secure under decision LWE with `m + 1` samples for
centered-binomial errors `LWE.noiseLaw w η`, whenever `n`, `m`, `w` are uniform polynomial-time
computable and eventually satisfy `w * n + 2 * security ≤ m`. -/
theorem indCPA_of_decisionLWE {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, w security * n security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k))) :
    Encryption.INDCPA (fun k => keyGenSerialized (n k) (m k) (w k))
      (fun k => encryptSerialized (n k) (m k) (w k) (η k)) := by
  intro adversary hadversary
  have hsource := hLWE.encoded (lweDistinguisher n m w adversary)
    (isPPT_lweDistinguisher hn hm hw hadversary)
  have hhiding : Negligible (fun security => hidingError (n security) (m security) (w security)) :=
    negligible_sqrt_pow_two_div_pow_two hmargin
  negligible using advantage_game_le n m w η adversary

end Cslib.Crypto.DualRegev
