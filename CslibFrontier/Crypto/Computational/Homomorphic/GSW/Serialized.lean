/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Basic
public import CslibFrontier.Foundations.Data.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite sampling and executable serialized GSW ciphertexts

Binary encryption coin sampling, exact flat-tape randomness identities, serialized encryption
coins, executable serialized GSW ciphertexts, exact deterministic and distributional bridges to
the typed modular formulas, and uniform strict-PPT certificates for coin sampling and encryption.
Key-input sampling (`LWE.sampleKeyInputs`, `LWE.keyGen`, `LWE.keyGenSerialized`,
`LWE.serializePublicMatrix`, `LWE.serializeSecret`, `LWE.decodeSecret`) is shared in
`Crypto.Computational.LWE.KeyGen`.

Ciphertext coordinates `(i, k)` are ordered by `i * w + k`, with `w`-bit residues least
significant first. Dimensions use unary encodings and strict PPT certificates charge complete
public-key, message, coin, and ciphertext words.

Source-deviation note relative to [GentrySahaiWaters2013, Section 3.1]: `encryptSerialized`
validates `LWE.validPublicWord n m w publicWord` (exact bit length `m * (n + 1) * w` and at least
one `true` bit), rejecting empty, wrong-length (truncated or trailing-suffix), and all-zero
public-key words with `[]`. This prevents full collapse of `μ • G + R * A` to `μ • G` at `A = 0`
and trailing-suffix malleability on serialized public keys (without excluding nonzero matrices that
contain an all-zero column).

## Main definitions

* `sampleCoins`, `encrypt`: independent binary coin sampler and typed fresh GSW encryption.
* `SerializedCoins`, `encSerializedCoins`, `sampleCoinsSerialized`, `serializeCoins`,
  `decodeCoins`: nested list representation, framing encoding, sampler, and total decoder for
  encryption coins.
* `serializeCiphertext`, `decodeCiphertext`: canonical ciphertext bit words and total decoder.
* `encryptEntry`, `encryptWithCoinsSerialized`, `encryptSerialized`: executable ciphertext
  computations (with public-key bit-word validation via `LWE.validPublicWord`).

## Main results

* `eval_sampleCoins`, `mem_support_encrypt_iff`, `keyGen_encrypt_correct`, `keyGen_nand_correct`:
  uniform coin law, support characterization, and correctness over supported draws for `0 < n` and
  `0 < w`.
* `exists_uniform_seed_sampleCoins`, `exists_uniform_seed_keyGen_encrypt`: exact flat-tape
  randomness identities for coin sampling and joint key/ciphertext generation.
* `isPPTOn_sampleCoinsSerialized`, `eval_sampleCoinsSerialized`,
  `eval_decodeCoins_sampleCoinsSerialized`: native certificate and bridges for serialized coins.
* `decode_serializeCiphertext`, `length_serializeCiphertext`: exact typed ciphertext roundtrip
  and length.
* `encryptWithCoinsSerialized_eq`, `eval_encryptSerialized`,
  `eval_encryptSerialized_serializePublicMatrix`: deterministic and probabilistic bridges to typed
  encryption (rejecting invalid or all-zero public-key words with `PMF.pure []`).
* `computableInPolyTime_encryptEntry`, `computableInPolyTime_encryptWithCoinsSerialized`,
  `isPPTOn_encryptSerialized`: uniform native polynomial-time and strict-PPT certificates.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Section 3.1][GentrySahaiWaters2013]
-/

/-! ### Typed finite sampling -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open ProbComp Probability

/-- Sample every entry of the binary encryption matrix independently. -/
noncomputable def sampleCoins (n m w : ℕ) :
    ProbComp (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) := do
  let rows ← OracleComp.replicateFin (n + 1)
    (OracleComp.replicateFin w (OracleComp.replicateFin m (ProbComp.uniform Bool)))
  return Function.uncurry rows

@[simp] theorem eval_sampleCoins (n m w : ℕ) :
    ProbComp.eval (sampleCoins n m w) =
      PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) := by
  unfold Matrix
  simp only [sampleCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicateFin, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  exact PMF.uniformOfFintype_map_equiv
    (Equiv.curry (Fin (n + 1)) (Fin w) (Fin m → Bool)).symm

/-- Encrypt a Boolean message using only the public matrix and independently sampled coins. -/
noncomputable def encrypt {n m w : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : Bool) : ProbComp (Ciphertext n w) := do
  let coins ← sampleCoins n m w
  return encryptWithCoins A μ coins

/-- A supported ciphertext is precisely an encryption with some binary coin matrix. -/
theorem mem_support_encrypt_iff {n m w : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : Bool) (C : Ciphertext n w) :
    C ∈ (ProbComp.eval (encrypt A μ)).support ↔
      ∃ coins, encryptWithCoins A μ coins = C := by
  simp only [encrypt, ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleCoins,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff, eq_comm]

/-- Every generated key and every supported fresh ciphertext are correct under the strict margin
when `0 < n` and `0 < w`. -/
theorem keyGen_encrypt_correct {n m w η : ℕ} (hn : 0 < n) (hw : 0 < w)
    (hmargin : 4 * (m * η) < 2 ^ w)
    {keys : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGen n m w η)).support)
    (μ : Bool) {C : Ciphertext n w} (hC : C ∈ (ProbComp.eval (encrypt keys.1 μ)).support) :
    decrypt keys.2 C = μ := by
  obtain ⟨inputs, hinputs, rfl⟩ := LWE.exists_keyInputs_of_mem_support_keyGen hn hkeys
  obtain ⟨coins, rfl⟩ := (mem_support_encrypt_iff _ _ _).mp hC
  exact decrypt_encryptWithCoins inputs.publicPart inputs.secret inputs.error μ coins hw
    ((LWE.mem_support_sampleKeyInputs_iff _ _ _ _ _).mp hinputs) hmargin

/-- NAND of any two supported fresh ciphertexts is correct for every generated key when `0 < n`
and `0 < w`. -/
theorem keyGen_nand_correct {n m w η : ℕ} (hn : 0 < n) (hw : 0 < w)
    (hmargin : 4 * ((1 + (n + 1) * w) * (m * η)) < 2 ^ w)
    {keys : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGen n m w η)).support)
    (μ₁ μ₂ : Bool) {C₁ C₂ : Ciphertext n w}
    (hC₁ : C₁ ∈ (ProbComp.eval (encrypt keys.1 μ₁)).support)
    (hC₂ : C₂ ∈ (ProbComp.eval (encrypt keys.1 μ₂)).support) :
    decrypt keys.2 (nand C₁ C₂) = !(μ₁ && μ₂) := by
  obtain ⟨inputs, hinputs, rfl⟩ := LWE.exists_keyInputs_of_mem_support_keyGen hn hkeys
  obtain ⟨R₁, rfl⟩ := (mem_support_encrypt_iff _ _ _).mp hC₁
  obtain ⟨R₂, rfl⟩ := (mem_support_encrypt_iff _ _ _).mp hC₂
  have herror := (LWE.mem_support_sampleKeyInputs_iff _ _ _ _ _).mp hinputs
  apply decrypt_nand inputs.secret _ _ μ₁ μ₂ _ _
    (encryptWithCoins_hasError inputs.publicPart inputs.secret inputs.error μ₁ R₁)
    (encryptWithCoins_hasError inputs.publicPart inputs.secret inputs.error μ₂ R₂) hw
    (encryptionError_natAbs_le R₁ inputs.error herror)
    (encryptionError_natAbs_le R₂ inputs.error herror)
  simpa only [Nat.add_mul, Nat.one_mul, Fintype.card_fin] using hmargin

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Exact finite randomness -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open ProbComp Probability

/-- The complete binary coin matrix uses one bit for each entry. -/
theorem exists_uniform_seed_sampleCoins (n m w : ℕ) :
    ∃ evaluate : List Bool → Matrix (Fin (n + 1) × Fin w) (Fin m) Bool,
      ProbComp.eval (sampleCoins n m w) =
        (BitString.uniformList ((n + 1) * (w * m))).map evaluate := by
  unfold Matrix
  have hbit : ProbComp.eval (ProbComp.uniform Bool) =
      (BitString.uniformList 1).map (fun bits => bits.headD false) := by
    simp [BitString.uniformList_succ, BitString.uniformList_zero, PMF.map_bind]
  have hrow := ProbComp.eval_replicateFin_of_uniformList m 1
    (ProbComp.uniform Bool) (fun bits => bits.headD false) hbit
  simp only [Nat.mul_one] at hrow
  have hblock := ProbComp.eval_replicateFin_of_uniformList w m _ _ hrow
  have hrows := ProbComp.eval_replicateFin_of_uniformList (n + 1) (w * m) _ _ hblock
  exact ⟨_, by
    simpa only [pmf_norm, sampleCoins, PMF.map] using
      congrArg (PMF.map Function.uncurry) hrows⟩

/-- A single flat tape realizes the joint key and ciphertext distribution of the actual programs.
The equality keeps the secret key as well as the public key and ciphertext. -/
theorem exists_uniform_seed_keyGen_encrypt (n m w η : ℕ) (μ : Bool) :
    ∃ evaluate : List Bool →
        ((Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) ×
          Ciphertext n w),
      ProbComp.eval (do
        let keys ← LWE.keyGen n m w η
        let ciphertext ← encrypt keys.1 μ
        return (keys, ciphertext)) =
      (BitString.uniformList
        (n * w + m * n * w + 2 * m * η + (n + 1) * w * m)).map evaluate := by
  obtain ⟨inputs, hinputs⟩ := LWE.exists_uniform_seed_sampleKeyInputs n m w η
  obtain ⟨coins, hcoins⟩ := exists_uniform_seed_sampleCoins n m w
  let finish (x : LWE.KeyInputs n m w) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :=
    let A := LWE.publicMatrixInt x.publicPart x.secret x.error
    let keys := if A = 0 then (LWE.clampPublicMatrix n m w 0, LWE.fallbackSecret n w)
      else (A, x.secret)
    (keys, encryptWithCoins keys.1 μ R)
  have hfinish (x : LWE.KeyInputs n m w) :
      ProbComp.eval (finish x <$> sampleCoins n m w) =
        (BitString.uniformList ((n + 1) * (w * m))).map (finish x ∘ coins) := by
    rw [ProbComp.eval_map, hcoins, PMF.map_comp]
  have hfull := ProbComp.eval_bind_of_uniformList
    (n * w + m * (n * w) + m * (2 * η)) ((n + 1) * (w * m))
    (LWE.sampleKeyInputs n m w η) _ inputs _ hinputs hfinish
  exact ⟨_, by
    simpa only [LWE.keyGen, LWE.clampPublicMatrix, ↓reduceIte, encrypt, bind_assoc, pure_bind,
      bind_pure_comp, bind_map_left, map_bind, Functor.map_map, finish, Nat.mul_assoc,
      Nat.mul_left_comm m 2] using hfull⟩

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Serialized encryption coins -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open ProbComp Probability Turing.MultiTapeTM

/-- Encryption coins with the three indices `(n + 1) × w × m` kept in order. -/
abbrev SerializedCoins := List (List (List Bool))

/-- Two framed list levels around each raw Boolean row. -/
abbrev encSerializedCoins : SerializedCoins ↪ List Bool := encList (encList encBits)

/-- Independently sample the Boolean entries of the encryption matrix in index order. -/
noncomputable def sampleCoinsSerialized (n m w : ℕ) : ProbComp SerializedCoins :=
  OracleComp.replicate (n + 1)
    (OracleComp.replicate w (OracleComp.replicate m (ProbComp.uniform Bool)))

/-- List all three encryption-coin indices without flattening or reordering them. -/
def serializeCoins {n m w : ℕ}
    (coins : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) : SerializedCoins :=
  List.ofFn (fun i => List.ofFn (fun j => List.ofFn (fun k => coins (i, j) k)))

/-- Read the encryption-coin matrix from arbitrary nested lists, padding absent entries with
`false` and ignoring excess entries. -/
def decodeCoins (n m w : ℕ) (coins : SerializedCoins) :
    Matrix (Fin (n + 1) × Fin w) (Fin m) Bool :=
  fun i j => ((coins.getD i.1.val []).getD i.2.val []).getD j.val false

/-- Canonical coin lists decode to the original matrix, including empty dimensions. -/
@[simp] theorem decode_serializeCoins {n m w : ℕ}
    (coins : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    decodeCoins n m w (serializeCoins coins) = coins := by
  funext i j
  simp only [decodeCoins, serializeCoins, List.getD_ofFn]

/-- The efficient coin sampler has exactly the typed binary matrix's full joint law. -/
theorem eval_sampleCoinsSerialized (n m w : ℕ) :
    ProbComp.eval (sampleCoinsSerialized n m w) =
      (ProbComp.eval (sampleCoins n m w)).map serializeCoins := by
  have hrow := ProbComp.eval_replicateFin_map
    (PMF.map_id (ProbComp.eval (ProbComp.uniform Bool))).symm m
  have hinner := ProbComp.eval_replicateFin_map hrow w
  have houter := ProbComp.eval_replicateFin_map hinner (n + 1)
  unfold serializeCoins
  simp only [sampleCoins, bind_pure_comp, Matrix]
  rw [ProbComp.eval_map, PMF.map_comp]
  simpa only [sampleCoinsSerialized, Function.comp_def,
    Function.uncurry, id] using houter

/-- Decoding the efficient sampled lists recovers the mathematical encryption-coin sampler. -/
theorem eval_decodeCoins_sampleCoinsSerialized (n m w : ℕ) :
    ProbComp.eval (decodeCoins n m w <$> sampleCoinsSerialized n m w) =
      ProbComp.eval (sampleCoins n m w) := by
  rw [ProbComp.eval_map, eval_sampleCoinsSerialized, PMF.map_comp]
  simp only [Function.comp_def, decode_serializeCoins]
  exact PMF.map_id _

variable {α : Type} {input : α ↪ List Bool} {n m w : α → ℕ}

/-- Uniform strict PPT generation of the complete encryption coin matrix, including zero
dimensions. Every row and outer list delimiter is charged by the output encoding. -/
@[fun_prop]
theorem isPPTOn_sampleCoinsSerialized
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary) :
    IsPPTOn input encSerializedCoins
      (fun a => sampleCoinsSerialized (n a) (m a) (w a)) := by
  exact (((isPPTOn_uniform_bool input).replicate_bool hm).replicate
    hw).replicate (by fun_prop)

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Executable serialized ciphertexts -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability BitString
open scoped BigOperators

/-- Ciphertext coordinates `(i, k)` are ordered by `i * w + k`, in rows and columns. -/
def serializeCiphertext {n w : ℕ} (C : Ciphertext n w) : List Bool :=
  List.ofFn (blocksEquiv.symm fun i => blocksEquiv.symm fun k =>
    blocksEquiv.symm fun j => fun l => C.matrix (i, k) (j, l))

/-- Total ciphertext decoding uses the declared dimensions and pads absent bits with `false`. -/
def decodeCiphertext (n w : ℕ) (word : List Bool) : Ciphertext n w :=
  ⟨fun i j => block (block (block
    (ofList ((n + 1) * (w * ((n + 1) * w))) word) i.1) i.2) j.1 j.2⟩

/-- Canonical ciphertext words retain every bit. -/
@[simp] theorem decode_serializeCiphertext {n w : ℕ} (C : Ciphertext n w) :
    decodeCiphertext n w (serializeCiphertext C) = C := by
  ext i j
  simp [decodeCiphertext, serializeCiphertext]

/-- The complete ciphertext has the expected square number of bits. -/
@[simp] theorem length_serializeCiphertext {n w : ℕ} (C : Ciphertext n w) :
    (serializeCiphertext C).length = ((n + 1) * w) ^ 2 := by
  simp [serializeCiphertext, pow_two, Nat.mul_assoc]

/-- One entry of `message * G + R * A`, before its bit decomposition. -/
def encryptEntry (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) (i k j : ℕ) : ℕ :=
  ((if i = j then message.toNat * 2 ^ k else 0) +
    ((List.range m).map fun r =>
      if ((coins.getD i []).getD k []).getD r false then
        Cslib.Matrix.binaryEntry (n + 1) w publicWord r j else 0).sum) % 2 ^ w

/-- Compute all ciphertext bits from the actual public word, message and Boolean coins. -/
def encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) : List Bool :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range w).flatMap fun k =>
      (List.range (n + 1)).flatMap fun j =>
        lowBits w (encryptEntry n m w publicWord message coins i k j)

/-- Validate `LWE.validPublicWord n m w publicWord` (exact bit length `m * (n + 1) * w` and
nonzeroness); if valid, sample Boolean coins and run the ciphertext computation, and otherwise
reject with `[]`. -/
noncomputable def encryptSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp (List Bool) :=
  if LWE.validPublicWord n m w publicWord then do
    let coins ← sampleCoinsSerialized n m w
    return encryptWithCoinsSerialized n m w publicWord message coins
  else
    return []

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Exact bridges for serialized encryption -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability BitString
open scoped BigOperators _root_.Matrix

/-- A computed ciphertext entry is the canonical residue of the actual modular formula. -/
theorem encryptEntry_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) (i : Fin (n + 1)) (k : Fin w) (j : Fin (n + 1)) :
    encryptEntry n m w publicWord message coins i.val k.val j.val =
      (((message.toNat : ZMod (2 ^ w)) • gadgetMatrix n w +
        bitMatrix (ZMod (2 ^ w)) (decodeCoins n m w coins) *
          Cslib.Matrix.ofBinary m (n + 1) w publicWord) (i, k) j).val := by
  unfold encryptEntry
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_add, Nat.cast_sum, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
    _root_.Matrix.mul_apply, gadgetMatrix_apply]
  congr 1
  · by_cases h : i = j <;> simp [h, Fin.val_inj]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [bitMatrix_apply, Cslib.Matrix.ofBinary_apply]
    cases h : ((coins.getD i.val []).getD k.val []).getD r.val false <;>
      simp only [decodeCoins, h, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]

/-- All bits of the total ciphertext computation agree with encryption of the decoded inputs. -/
theorem encryptWithCoinsSerialized_eq (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) :
    encryptWithCoinsSerialized n m w publicWord message coins = serializeCiphertext
      (encryptWithCoins (Cslib.Matrix.ofBinary m (n + 1) w publicWord) message
        (decodeCoins n m w coins)) := by
  rw [encryptWithCoins_eq_decomposeMatrix]
  simp only [encryptWithCoinsSerialized, serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    encryptEntry_eq, decomposeMatrix, bitDecomp]

/-- Serialization commutes with the actual typed encryption on canonical inputs. -/
theorem encryptWithCoinsSerialized_serialize {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (message : Bool)
    (coins : _root_.Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    encryptWithCoinsSerialized n m w (LWE.serializePublicMatrix A) message (serializeCoins coins) =
      serializeCiphertext (encryptWithCoins A message coins) := by
  rw [encryptWithCoinsSerialized_eq, decode_serializeCoins]
  simp only [LWE.serializePublicMatrix, Cslib.Matrix.ofBinary_toBinary]

/-- Encryption writes every bit of its square ciphertext, on arbitrary input words and coins. -/
theorem length_encryptWithCoinsSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) :
    (encryptWithCoinsSerialized n m w publicWord message coins).length = ((n + 1) * w) ^ 2 := by
  simp [encryptWithCoinsSerialized, List.length_flatMap, pow_two, Nat.mul_assoc]

/-- On valid public-key words, `encryptSerialized` agrees with typed encryption of the decoded
matrix; on invalid, empty, oversized, or all-zero words, it rejects with `PMF.pure []`. -/
theorem eval_encryptSerialized (n m w : ℕ) (publicWord : List Bool) (message : Bool) :
    ProbComp.eval (encryptSerialized n m w publicWord message) =
      if LWE.validPublicWord n m w publicWord then
        (ProbComp.eval (encrypt (Cslib.Matrix.ofBinary m (n + 1) w publicWord) message)).map
          serializeCiphertext
      else
        PMF.pure [] := by
  unfold encryptSerialized
  by_cases h : LWE.validPublicWord n m w publicWord
  · simp only [h, ↓reduceIte, pmf_norm, encrypt, eval_sampleCoinsSerialized,
      encryptWithCoinsSerialized_eq, decode_serializeCoins]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Canonical nonzero public words have the exact typed encryption distribution, while the all-zero
public matrix is rejected with `PMF.pure []`. -/
theorem eval_encryptSerialized_serializePublicMatrix {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (message : Bool) :
    ProbComp.eval (encryptSerialized n m w (LWE.serializePublicMatrix A) message) =
      if A = 0 then PMF.pure []
      else (ProbComp.eval (encrypt A message)).map serializeCiphertext := by
  rw [eval_encryptSerialized, LWE.serializePublicMatrix, LWE.validPublicWord_toBinary]
  by_cases hA : A = 0
  · simp only [hA, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [hA, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
      Cslib.Matrix.ofBinary_toBinary]

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Uniform native computation of serialized encryption -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability Turing.MultiTapeTM

variable {α : Type} {input : α ↪ List Bool} {n m w i k j : α → ℕ}

/-- Compute a binary entry of the masked public matrix plus the message gadget. -/
@[fun_prop]
theorem computableInPolyTime_encryptEntry
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedCoins)
    (hi : ComputableInPolyTime i input encUnary)
    (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => encryptEntry (n a) (m a) (w a) (publicWord a) (message a) (coins a)
        (i a) (k a) (j a)) input encNat := by
  realize_ppt [encryptEntry]

/-- Encrypt from arbitrary public words and coins, charging the complete ciphertext output. -/
@[fun_prop]
theorem computableInPolyTime_encryptWithCoinsSerialized
    {publicWord : α → List Bool} {message : α → Bool} {coins : α → SerializedCoins}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hpublicWord : ComputableInPolyTime publicWord input encBits)
    (hmessage : ComputableInPolyTime message input encBool)
    (hcoins : ComputableInPolyTime coins input encSerializedCoins) :
    ComputableInPolyTime
      (fun a => encryptWithCoinsSerialized (n a) (m a) (w a) (publicWord a) (message a) (coins a))
      input encBits := by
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

end Cslib.Crypto.Homomorphic.GSW

end
