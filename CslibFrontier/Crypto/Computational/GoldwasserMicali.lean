/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Goldwasser-Micali public-key encryption

Goldwasser-Micali public-key encryption parameterized by an external key or modulus generator
(after [KatzLindell2020], Section 15.4.4, Construction 15.28, Theorem 15.29, and Exercises
15.11-15.12; item locators not verified against the source, and native prime-pair modulus
generation remains tracked in #5293 §3) over distinct odd primes `p ≠ q` with modulus `N = p * q`
and public nonresidue `z ∈ QNR_N^{+1}`:

* **Keys** (`KeyDesc`, `keyGen`, `KeyDesc.ofBlum`, `blumKeyGen`): `pk = ⟨N, z⟩` and
  `sk = ⟨p, q⟩`, with `z = N - 1` (`-1 mod N ∈ QNR_N^{+1}`) for Blum moduli ([KatzLindell2020],
  Exercise 15.12). `keyGen` wraps an abstract generator of valid `KeyDesc`s; `blumKeyGen` draws
  only a modulus and computes `z = N - 1` (`isPPTOn_blumKeyGen`, `decrypt_encrypt_blumKeyGen`).
* **Validated 1-bit scheme** (`validPublicKey`, `validSecretKey`, `validCiphertext`,
  `sampleUnitMod`, `encrypt`, `decrypt`): `encrypt` validates `validPublicKey pk` (failing closed
  to `pure []` on malformed public keys), draws `r ← sampleUnitMod n N` by `3 * (n + 1)`-block
  fair-bit rejection sampling on `(ZMod N)ˣ` (exact uniform on every accepted block, statistical
  distance at most `1 / 2 ^ (n + 1)` from uniform units for every `ModulusDesc` with no prime
  bit-length lower bound), and outputs `encNat (ciphertext N z m r)`. `decrypt` validates canonical
  secret-key framing (`validSecretKey sk`) and canonical unit-ciphertext encoding modulo `p * q`
  (`validCiphertext (p * q) ct`), returning `some (decryptNat p q c)` on valid inputs and failing
  closed to `none` on non-units, out-of-range residues, non-canonical bitstrings, or malformed
  secret keys (`decrypt_encrypt`).
* **Validated XOR homomorphism and real-vs-ideal distinction** (`mulCiphertexts`,
  `xorCiphertexts`; after [KatzLindell2020], Definition 15.14 and Exercise 15.11, locators not
  verified): `mulCiphertexts` validates `pk`, `ct₁`, and `ct₂` before multiplying modulo `N`
  (failing closed to `[]` on malformed inputs), preserves plaintext XOR on valid ciphertexts
  (`decrypt_mulCiphertexts`), and lifts componentwise via `xorCiphertexts`
  (`decryptBits_xorCiphertexts`). For the abstract uniform-unit law `idealEncrypt` (not the
  implemented fair-bit sampler `encrypt`), both independent multiplication
  (`idealEncrypt_mulCiphertexts_eq`) and re-randomization (`rerandomize_idealEncrypt_eq`) match
  the fresh ideal ciphertext distribution. For the implemented capped fair-bit sampler `encrypt`
  (`sampleUnitMod`), exact distributional XOR equality provably fails at every security parameter
  `n` on every valid `ModulusDesc` and unit `y` (`eval_mulCiphertexts_encrypt_apply_fallback_lt`,
  `eval_mulCiphertexts_encrypt_ne_encrypt`), while `encrypt` lies within `1 / 2 ^ (n + 1)`
  statistical distance of `idealEncrypt` (`closeTo_encrypt_idealEncrypt`) and `mulCiphertexts`
  satisfies `1 / 2 ^ n` statistical XOR homomorphism (`closeTo_mulCiphertexts_encrypt`,
  `closeTo_mulCiphertexts`).
* **IND-CPA security from quadratic residuosity** (parameterized Blum-modulus `-1` step toward
  #5293, after [KatzLindell2020], Section 15.4.4, Theorem 15.29; locator not verified, native
  prime-pair modulus generation tracked in #5293 §3): `indcpa_blumGoldwasserMicali` proves
  single-bit `Encryption.INDCPA` for `(blumKeyGen gen, encrypt)` relative to a caller-supplied
  Blum-modulus generator `gen` assuming only `QuadraticResiduosityHard` relative to `gen` (with
  no prime bit-length lower bound). Its reduction `blumQRDistinguisher` encrypts `m₀` and
  multiplies the ciphertext by the challenge when `m₀ ≠ m₁`; it is certified strict PPT
  (`isPPTOn_blumQRDistinguisher`) and loses only `2 / 2 ^ n` (`advantage_blumGame_le_qr`). Without
  any prime-size upper or lower bound, `indcpaOn_validBoundedWords_blumGoldwasserMicali` lifts this
  to length-bounded bitwise `Encryption.INDCPAOn (Encryption.validBoundedWords maxLen)` for any
  unary polynomial-time cap `maxLen`. When prime bit-lengths are polynomially bounded above in `n`,
  `wordINDCPA_blumGoldwasserMicali` provides the Blum-modulus multi-bit step toward #5293 (after
  [KatzLindell2020], Section 15.4.4 and Exercise 15.12, locator not verified; not the textbook
  `QNR_N^{+1}` key-generator endpoint) for `(blumKeyGen gen, encryptWord)` with validated word
  decryption `decryptWord` (`decryptWord_encryptWord_blumKeyGen`).
* **Ideal-key-law reduction steps** (after [KatzLindell2020], Section 15.4.4, Theorem 15.29,
  locator not verified; toward #5293): for public keys drawn from the exact uniform `QNR_N^{+1}`
  distribution `qrIdealEnsemble` rather than a key-generation algorithm, `qrDistinguisher` bounds
  single-bit chosen-plaintext advantage by twice its QR advantage plus `1 / 2 ^ n`
  (`advantage_idealPublicKeyGame_le_qr`), and `qrWordDistinguisher` extends the lossy-public-key
  step to bounded equal-length bit words (`encryptWord`) with factor-`2` QR loss independent of
  message length (`advantage_idealPublicKeyWordGame_le_qr`).
  `CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen` constructs the strict-PPT
  textbook key generator `textbookKeyGen` within `1 / 2 ^ n` statistical distance of
  `qrIdealEnsemble` and proves single-bit and multi-bit IND-CPA steps
  (`indcpa_textbookGoldwasserMicali`, `wordINDCPA_textbookGoldwasserMicali`) toward #5293 for a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc`.
* **Necessity of `J_N(z) = +1`**: `jacobiAttackAdversary` is a certified uniform strict-PPT
  adversary achieving exact IND-CPA advantage `1` whenever `z ∈ jacobiNegSet p q`
  (`advantage_jacobiAttackAdversary_eq_one`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4
  (Construction 15.28 and Theorem 15.29, pp. 553-556), Definition 15.14 (p. 537), and
  Exercises 15.11-15.12 (p. 568); item and page locators not verified against the source.
-/

@[expose] public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

local instance (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] : NeZero (p * q) :=
  ⟨Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩

/-! ### Key parameters and Blum specialization -/

/-- Goldwasser-Micali key parameters: distinct odd primes `p` and `q` (`ModulusDesc`) together with
the canonical residue `z < p * q` of an element of `positiveNonresidues p q`. -/
structure KeyDesc extends ModulusDesc where
  /-- Public quadratic nonresidue `z` with `J_N(z) = +1`. -/
  z : ℕ
  /-- `z` represents an element of `positiveNonresidues p q` (`QNR_N^{+1}`). -/
  exists_posNonresidue :
    ∃ u ∈ @positiveNonresidues p q ⟨prime_p⟩ ⟨prime_q⟩, u.val.val = z

namespace KeyDesc

/-- Composite modulus `N = p * q`. -/
abbrev modulus (k : KeyDesc) : ℕ := k.p * k.q

/-- Every valid Goldwasser-Micali modulus exceeds `1`. -/
theorem one_lt_modulus (k : KeyDesc) : 1 < k.modulus :=
  k.toModulusDesc.one_lt_mul

/-- `z` is strictly smaller than `N = p * q`. -/
theorem z_lt_modulus (k : KeyDesc) : k.z < k.modulus := by
  obtain ⟨u, _, huz⟩ := k.exists_posNonresidue
  rw [← huz]; exact u.val.val_lt

/-- `z` is coprime to `N = p * q`. -/
theorem coprime_z (k : KeyDesc) : k.z.Coprime k.modulus := by
  obtain ⟨u, _, huz⟩ := k.exists_posNonresidue
  rw [← huz]; exact ZMod.val_coe_unit_coprime u

/-- `z` is strictly positive. -/
theorem zero_lt_z (k : KeyDesc) : 0 < k.z :=
  Nat.pos_of_ne_zero fun h0 =>
    k.one_lt_modulus.ne' ((Nat.coprime_zero_left _).mp (h0 ▸ k.coprime_z))

/-- `z` viewed as a unit in `(ZMod k.modulus)ˣ`. -/
def zUnit (k : KeyDesc) : (ZMod k.modulus)ˣ := ZMod.unitOfCoprime k.z k.coprime_z

/-- The canonical natural representative of `k.zUnit` is `k.z`. -/
theorem val_zUnit (k : KeyDesc) : k.zUnit.val.val = k.z := by
  rw [zUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt k.z_lt_modulus]

/-- `k.zUnit` lies in `positiveNonresidues k.p k.q` (`QNR_N^{+1}`). -/
theorem zUnit_mem_positiveNonresidues (k : KeyDesc) :
    k.zUnit ∈ positiveNonresidues k.p k.q :=
  let ⟨u, hu, huz⟩ := k.exists_posNonresidue
  (show k.zUnit = u from
    Units.ext (by rw [zUnit, ZMod.coe_unitOfCoprime, ← huz, ZMod.natCast_zmod_val])) ▸ hu

/-- `k.zUnit` is not a square in `(ZMod k.modulus)ˣ`. -/
theorem not_isSquare_zUnit (k : KeyDesc) : ¬ IsSquare k.zUnit :=
  (Finset.mem_filter.mp k.zUnit_mem_positiveNonresidues).2.1

/-- Deterministic Blum-integer Goldwasser-Micali key description ([KatzLindell2020],
Exercise 15.12): for a Blum modulus `N = p * q` (`p ≡ q ≡ 3 (mod 4)`), `N - 1` represents `-1` in
`positiveNonresidues p q`. -/
def ofBlum (d : ModulusDesc) (h : IsBlumModulus d.p d.q) : KeyDesc where
  toModulusDesc := d
  z := d.p * d.q - 1
  exists_posNonresidue := ⟨-1, neg_one_mem_positiveNonresidues d.p d.q h, d.val_neg_one⟩

end KeyDesc

/-- The parameters `((p, q), z)` of a key; the proof fields are determined by them. -/
def KeyDesc.toTriple : KeyDesc ↪ (ℕ × ℕ) × ℕ :=
  ⟨fun k => ((k.p, k.q), k.z), by rintro ⟨⟨p, q⟩, z⟩ ⟨⟨p', q'⟩, z'⟩ h; cases h; rfl⟩

/-- Encoding of `KeyDesc` as the binary triple `((p, q), z)`. -/
def encKeyDesc : KeyDesc ↪ List Bool :=
  KeyDesc.toTriple.trans (encProd (encProd encNat encNat) encNat)

/-! ### Arithmetic encryption, Euler-criterion decryption, and homomorphic multiplication -/

/-- Goldwasser-Micali ciphertext `(if m then z else 1) * (r ^ 2 mod N) mod N`
([KatzLindell2020], Construction 15.28). -/
def ciphertext (N z : ℕ) (m : Bool) (r : ℕ) : ℕ :=
  (if m then z else 1) * powMod N r 2 % N

/-- Goldwasser-Micali decryption ([KatzLindell2020], Construction 15.28): return `false` on
quadratic residues and `true` otherwise. -/
def decryptNat (p q c : ℕ) : Bool := !isQuadResidueNat p q c

/-- Homomorphic multiplication of two ciphertexts modulo `N` ([KatzLindell2020], Exercise 15.11). -/
def mulCiphertextsNat (N c₁ c₂ : ℕ) : ℕ := c₁ * c₂ % N

/-- Cast of `ciphertext N z m r` to `ZMod N`. -/
theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (z : ℕ) (m : Bool) (r : ℕ) :
    (ciphertext N z m r : ZMod N) = (if m then (z : ZMod N) else 1) * (r : ZMod N) ^ 2 := by
  simp only [ciphertext, powMod_of_ne_zero hN, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  cases m <;> simp

/-- Canonical residue representation of `ciphertext N z m r` for coprime `z` and `r`. -/
theorem ciphertext_eq_unit_val {N z r : ℕ} [NeZero N] (hz : z.Coprime N) (hr : r.Coprime N)
    (m : Bool) :
    ciphertext N z m r =
      ((if m then ZMod.unitOfCoprime z hz else 1) * (ZMod.unitOfCoprime r hr) ^ 2).val.val := by
  rw [← ZMod.val_natCast_of_lt (a := ciphertext N z m r) (Nat.mod_lt _ (NeZero.pos N)),
    natCast_ciphertext (NeZero.ne N), Units.val_mul, Units.val_pow_eq_pow_val]
  cases m <;> simp [ZMod.coe_unitOfCoprime]

/-- `decryptNat d.p d.q` decides non-squareness on `(ZMod (d.p * d.q))ˣ`. -/
theorem decryptNat_unit_eq (d : ModulusDesc) (u : (ZMod (d.p * d.q))ˣ) :
    decryptNat d.p d.q u.val.val = decide (¬ IsSquare u) := by
  rw [decryptNat, isQuadResidueNat_unit_eq, ← decide_not]

/-- **Arithmetic correctness of Goldwasser-Micali decryption** ([KatzLindell2020],
Construction 15.28): for any non-square unit `z` and coprime `r`, `decryptNat` recovers `m`. -/
theorem decryptNat_ciphertext (d : ModulusDesc) {z r : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hnotsq : ¬ IsSquare (ZMod.unitOfCoprime z hz))
    (hr : r.Coprime (d.p * d.q)) (m : Bool) :
    decryptNat d.p d.q (ciphertext (d.p * d.q) z m r) = m := by
  rw [ciphertext_eq_unit_val hz hr m, decryptNat_unit_eq]
  cases m
  · simp [IsSquare.sq]
  · refine decide_eq_true fun h => hnotsq ?_
    simpa only [↓reduceIte, mul_div_cancel_right] using
      h.div (IsSquare.sq (ZMod.unitOfCoprime r hr))

/-- Specialization of `decryptNat_ciphertext` to a valid `KeyDesc`. -/
theorem KeyDesc.decryptNat_ciphertext (k : KeyDesc) {r : ℕ} (hr : r.Coprime k.modulus)
    (m : Bool) :
    decryptNat k.p k.q (ciphertext k.modulus k.z m r) = m :=
  GoldwasserMicali.decryptNat_ciphertext k.toModulusDesc k.coprime_z k.not_isSquare_zUnit hr m

/-- Multiplying two ciphertexts modulo `N` encrypts `b₁ ^^ b₂` with explicit combined randomness. -/
theorem mulCiphertextsNat_ciphertext {N : ℕ} (hN : N ≠ 0) (z : ℕ) (b₁ b₂ : Bool) (r₁ r₂ : ℕ) :
    mulCiphertextsNat N (ciphertext N z b₁ r₁) (ciphertext N z b₂ r₂) =
      ciphertext N z (b₁ ^^ b₂) ((if b₁ && b₂ then z else 1) * r₁ * r₂) := by
  refine (ZMod.natCast_eq_natCast_iff' _ _ N).mp ?_
  simp only [Nat.cast_mul, natCast_ciphertext hN, powMod_of_ne_zero hN, ZMod.natCast_mod,
    Nat.cast_pow]
  cases b₁ <;> cases b₂ <;> simp <;> ring

/-! ### Canonical key/ciphertext validators and fair-bit unit rejection sampler -/

/-- Canonical public-key validation: `pk` is `encProd encNat encNat (N, z)` with `1 < N`,
`z < N`, and `z.Coprime N` (which implies `0 < z`). -/
def validPublicKey (pk : List Bool) : Bool :=
  let N := ofBits (undelimit pk)
  let z := ofBits (dropDelimited pk)
  (encProd encNat encNat (N, z) == pk) && decide (1 < N ∧ z < N ∧ z.Coprime N)

/-- Canonical secret-key validation: `sk` is `encProd encNat encNat (p, q)` with distinct odd
integers `p, q > 2` satisfying `p.Coprime q`. -/
def validSecretKey (sk : List Bool) : Bool :=
  let p := ofBits (undelimit sk)
  let q := ofBits (dropDelimited sk)
  (encProd encNat encNat (p, q) == sk) &&
    decide (2 < p ∧ 2 < q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p.Coprime q)

/-- Canonical ciphertext validation modulo `N`: `ct` is `encNat c` for a unit residue `0 < c < N`
with `c.Coprime N`. -/
def validCiphertext (N : ℕ) (ct : List Bool) : Bool :=
  let c := ofBits ct
  (encNat c == ct) && decide (0 < c ∧ c < N ∧ c.Coprime N)

/-- Capped fair-bit rejection sampler for `(ZMod N)ˣ` at security parameter `n`: runs `3 * (n + 1)`
independent `(encNat N).length`-bit blocks testing `0 < r < N ∧ r.Coprime N`, returning `1` only
if all blocks reject. Every accepted block is exact uniform on `(ZMod N)ˣ`, and for every
`d : ModulusDesc` the rejection tail is at most `(27 / 64) ^ (n + 1) ≤ 1 / 2 ^ (n + 1)`. -/
noncomputable def sampleUnitMod (n N : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped
    (natPredRejectionSpec (encNat N).length (fun r => decide (0 < r ∧ r < N ∧ r.Coprime N)))
    1 (3 * (n + 1))

/-- The empty bitstring is not a valid public key. -/
@[simp, scoped grind =]
theorem validPublicKey_nil : validPublicKey [] = false := by decide

/-- The empty bitstring is not a valid secret key. -/
@[simp, scoped grind =]
theorem validSecretKey_nil : validSecretKey [] = false := by decide

/-- The empty bitstring (`encNat 0`) is never a valid ciphertext. -/
@[simp, scoped grind =]
theorem validCiphertext_nil (N : ℕ) : validCiphertext N [] = false := by
  simp [validCiphertext, ofBits]

/-- `validPublicKey` on an `encProd encNat encNat (N, z)` pair. -/
theorem validPublicKey_encProd (N z : ℕ) :
    validPublicKey (encProd encNat encNat (N, z)) =
      decide (1 < N ∧ z < N ∧ z.Coprime N) := by
  simp [validPublicKey]

/-- `validSecretKey` on an `encProd encNat encNat (p, q)` pair. -/
theorem validSecretKey_encProd (p q : ℕ) :
    validSecretKey (encProd encNat encNat (p, q)) =
      decide (2 < p ∧ 2 < q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p.Coprime q) := by
  simp [validSecretKey]

/-- `validCiphertext` on a canonically encoded natural `encNat c`. -/
theorem validCiphertext_encNat (N c : ℕ) :
    validCiphertext N (encNat c) = decide (0 < c ∧ c < N ∧ c.Coprime N) := by
  simp [validCiphertext]

/-- Every `ModulusDesc` yields a valid secret key `⟨d.p, d.q⟩`. -/
theorem validSecretKey_modulusDesc (d : ModulusDesc) :
    validSecretKey (encProd encNat encNat (d.p, d.q)) = true := by
  rw [validSecretKey_encProd, decide_eq_true_eq]
  exact ⟨d.two_lt_p, d.two_lt_q,
    Nat.odd_iff.mp (d.prime_p.odd_of_ne_two d.two_lt_p.ne'),
    Nat.odd_iff.mp (d.prime_q.odd_of_ne_two d.two_lt_q.ne'),
    (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq⟩

/-- Every unit `u : (ZMod N)ˣ` for `1 < N` encodes to a valid ciphertext modulo `N`. -/
private theorem validCiphertext_unit_val {N : ℕ} (hN : 1 < N) (u : (ZMod N)ˣ) :
    validCiphertext N (encNat u.val.val) = true := by
  have : NeZero N := ⟨by omega⟩
  have hcop : u.val.val.Coprime N := ZMod.val_coe_unit_coprime u
  have hpos : 0 < u.val.val :=
    Nat.pos_of_ne_zero fun h0 => hN.ne' ((Nat.coprime_zero_left _).mp (h0 ▸ hcop))
  rw [validCiphertext_encNat, decide_eq_true_eq]
  exact ⟨hpos, u.val.val_lt, hcop⟩

/-- Every unit `y : (ZMod N)ˣ` for `1 < N` encodes to a valid public key `⟨N, y⟩`. -/
private theorem validPublicKey_unit_val {N : ℕ} (hN : 1 < N) (y : (ZMod N)ˣ) :
    validPublicKey (encProd encNat encNat (N, y.val.val)) = true := by
  have : NeZero N := ⟨by omega⟩
  rw [validPublicKey_encProd, decide_eq_true_eq]
  exact ⟨hN, y.val.val_lt, ZMod.val_coe_unit_coprime y⟩

/-- Every `KeyDesc` encodes to a valid public key `⟨k.modulus, k.z⟩`. -/
theorem KeyDesc.validPublicKey (k : KeyDesc) :
    GoldwasserMicali.validPublicKey (encProd encNat encNat (k.modulus, k.z)) = true := by
  rw [validPublicKey_encProd, decide_eq_true_eq]
  exact ⟨k.one_lt_modulus, k.z_lt_modulus, k.coprime_z⟩

/-- Every ciphertext `encNat (ciphertext N z m r)` with `1 < N` and coprime `z, r` is valid. -/
theorem validCiphertext_ciphertext {N z r : ℕ} (hN : 1 < N) (hz : z.Coprime N)
    (hr : r.Coprime N) (m : Bool) :
    validCiphertext N (encNat (ciphertext N z m r)) = true := by
  have : NeZero N := ⟨by omega⟩
  rw [ciphertext_eq_unit_val hz hr m]
  exact validCiphertext_unit_val hN _

/-- Every output in the support of `sampleUnitMod n N` is coprime to `N`. -/
private theorem coprime_of_mem_support_sampleUnitMod {n N r : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleUnitMod n N)).support) :
    r.Coprime N := by
  rw [sampleUnitMod, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  cases o with
  | none => exact Nat.coprime_one_left N
  | some a =>
    rw [BlockRejectionSpec.runTrials, PMF.mem_support_map_iff] at ho
    obtain ⟨w, _, hw⟩ := ho
    have hunit := pred_of_decodeTrials_natPredRejectionSpec_eq_some hw
    exact (decide_eq_true_eq.mp hunit).2.2

/-! ### Word-level 1-bit scheme and efficiency certificates -/

/-- **Goldwasser-Micali key generation** (parameterized by an external valid-key sampler `gen`;
after [KatzLindell2020], Construction 15.28, locator not verified): draw `k ← gen n` and output
`pk = ⟨N, z⟩` and `sk = ⟨p, q⟩`. -/
noncomputable def keyGen (gen : ℕ → ProbComp KeyDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k ← gen n
  return (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))

/-- **Goldwasser-Micali 1-bit encryption** (library-adapted capped fair-bit sampler for
[KatzLindell2020], Construction 15.28, locator not verified) under `pk = ⟨N, z⟩`: validates
`validPublicKey pk`, samples a unit `r ← sampleUnitMod n N`, and outputs
`encNat (ciphertext N z m r)`, failing closed to `pure []` on malformed public keys. -/
noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : Bool) : ProbComp (List Bool) :=
  if validPublicKey pk then do
    let N := ofBits (undelimit pk)
    let z := ofBits (dropDelimited pk)
    let r ← sampleUnitMod n N
    return encNat (ciphertext N z m r)
  else
    pure []

/-- **Goldwasser-Micali decryption** (validated variant of [KatzLindell2020], Construction 15.28,
locator not verified) under `sk = ⟨p, q⟩`: validates `validSecretKey sk` and
`validCiphertext (p * q) ct`, returning `some (decryptNat p q c)` on valid inputs and `none`
otherwise. -/
def decrypt (sk ct : List Bool) : Option Bool :=
  let p := ofBits (undelimit sk)
  let q := ofBits (dropDelimited sk)
  if validSecretKey sk && validCiphertext (p * q) ct then
    some (decryptNat p q (ofBits ct))
  else
    none

/-- **Homomorphic XOR combiner** (validated variant of [KatzLindell2020], Exercise 15.11, locator
not verified): validates `pk`, `ct₁`, and `ct₂`, multiplies canonical unit ciphertexts modulo `N`,
and fails closed to `[]` otherwise. -/
def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  let N := ofBits (undelimit pk)
  if validPublicKey pk && validCiphertext N ct₁ && validCiphertext N ct₂ then
    encNat (mulCiphertextsNat N (ofBits ct₁) (ofBits ct₂))
  else
    []

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_gcd'
  computableInPolyTime_modulusDesc_p computableInPolyTime_modulusDesc_q

@[local fun_prop]
private theorem computableInPolyTime_reencodeNatPair :
    ComputableInPolyTime
      (fun x : List Bool =>
        (encProd encNat encNat (ofBits (undelimit x), ofBits (dropDelimited x)) : List Bool))
      encBits encBits :=
  ((by realize_ppt : ComputableInPolyTime (fun x => ofBits (undelimit x)) encBits encNat).prod
    (by realize_ppt :
      ComputableInPolyTime (fun x => ofBits (dropDelimited x)) encBits encNat)).encoding_comp

@[local fun_prop]
private theorem computableInPolyTime_validPublicKey :
    ComputableInPolyTime validPublicKey encBits encBool := by
  realize_ppt [validPublicKey, Nat.Coprime]

/-- `validSecretKey` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_validSecretKey :
    ComputableInPolyTime validSecretKey encBits encBool := by
  realize_ppt [validSecretKey, Nat.Coprime]

@[local fun_prop]
private theorem computableInPolyTime_validCiphertext :
    ComputableInPolyTime (fun x : ℕ × List Bool => validCiphertext x.1 x.2)
      (encProd encNat encBits) encBool := by
  have _ : ComputableInPolyTime (fun x : ℕ × List Bool => (encNat (ofBits x.2) : List Bool))
      (encProd encNat encBits) encBits :=
    (ComputableInPolyTime.bitsToNat.comp (by realize_ppt)).encoding_comp
  realize_ppt [validCiphertext, Nat.Coprime]

@[local fun_prop]
private theorem isPPTOn_sampleUnitMod {α : Type} {input : α ↪ List Bool}
    {n N : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hN : ComputableInPolyTime N input encNat) :
    IsPPTOn input encNat (fun x => sampleUnitMod (n x) (N x)) := by
  refine isPPTOn_sampleBlockCapped (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
    (.const 1)
  refine ComputableInPolyTime.ite (by realize_ppt) ?_ (.const none)
  exact ComputableInPolyTime.ite (by realize_ppt [Nat.Coprime])
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

/-- `ciphertext` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool}
    {N z : α → ℕ} {m : α → Bool} {r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hz : ComputableInPolyTime z input encNat)
    (hm : ComputableInPolyTime m input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => ciphertext (N a) (z a) (m a) (r a)) input encNat := by
  realize_ppt [ciphertext]

/-- `decryptNat` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool}
    {p q c : α → ℕ} (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat (p a) (q a) (c a)) input encBool :=
  ComputableInPolyTime.bool_not.comp (computableInPolyTime_isQuadResidueNat hp hq hc)

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp KeyDesc} (hgen : IsPPTOn encUnary encKeyDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hk : ComputableInPolyTime KeyDesc.toTriple encKeyDesc
      (encProd (encProd encNat encNat) encNat) := .of_eq fun _ => rfl
  have hp : ComputableInPolyTime (fun k : KeyDesc => k.p) encKeyDesc encNat := hk.fst'.fst'
  have hq : ComputableInPolyTime (fun k : KeyDesc => k.q) encKeyDesc encNat := hk.fst'.snd'
  have hz : ComputableInPolyTime (fun k : KeyDesc => k.z) encKeyDesc encNat := hk.snd'
  realize_ppt [keyGen, KeyDesc.modulus]

/-- `encrypt` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  have hcond : ComputableInPolyTime (fun x : ℕ × List Bool × Bool => validPublicKey x.2.1)
      (encKeyedInput encBool) encBool :=
    computableInPolyTime_validPublicKey.comp <| by
      dsimp only [encKeyedInput]
      fun_prop
  exact IsPPTOn.ite hcond (by realize_ppt) (by realize_ppt)

/-- `decrypt` is computable in polynomial time under `encSilentOption encBool`. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) (encSilentOption encBool) := by
  refine ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBool).comp (by realize_ppt)) (.const none)

/-- `mulCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [mulCiphertexts, mulCiphertextsNat]

attribute [local fun_prop] computableInPolyTime_mulCiphertexts

/-! ### Support-level correctness, validation rejections, and XOR homomorphism -/

/-- `encrypt` on an invalid public key deterministically fails closed to `[]`. -/
@[simp, scoped grind =]
theorem encrypt_of_validPublicKey_false (n : ℕ) {pk : List Bool}
    (hpk : validPublicKey pk = false) (m : Bool) :
    encrypt n pk m = pure [] := by
  simp [encrypt, hpk]

/-- `decrypt` returns `none` whenever `validSecretKey sk` or `validCiphertext` fails. -/
theorem decrypt_eq_none_iff (sk ct : List Bool) :
    decrypt sk ct = none ↔
      validSecretKey sk = false ∨
        validCiphertext (ofBits (undelimit sk) * ofBits (dropDelimited sk)) ct = false := by
  cases hsk : validSecretKey sk <;>
    cases hct : validCiphertext (ofBits (undelimit sk) * ofBits (dropDelimited sk)) ct <;>
    simp [decrypt, hsk, hct]

/-- `mulCiphertexts` returns `[]` whenever `pk`, `ct₁`, or `ct₂` fails validation. -/
theorem mulCiphertexts_eq_nil_of_invalid {pk ct₁ ct₂ : List Bool}
    (h : (validPublicKey pk && validCiphertext (ofBits (undelimit pk)) ct₁ &&
      validCiphertext (ofBits (undelimit pk)) ct₂) = false) :
    mulCiphertexts pk ct₁ ct₂ = [] := by
  simp [mulCiphertexts, h]

/-- Decrypting a canonical unit ciphertext `encNat c` under a valid secret key `sk = ⟨p, q⟩`
evaluates `some (decryptNat p q c)`. -/
theorem decrypt_encProd {p q c : ℕ}
    (hsk : validSecretKey (encProd encNat encNat (p, q)) = true)
    (hcN : c < p * q) (hcop : c.Coprime (p * q)) :
    decrypt (encProd encNat encNat (p, q)) (encNat c) = some (decryptNat p q c) := by
  have hN : 1 < p * q := by
    obtain ⟨hp, hq, _⟩ := decide_eq_true_eq.mp (validSecretKey_encProd p q ▸ hsk)
    exact lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  have hc0 : 0 < c :=
    Nat.pos_of_ne_zero fun h0 => hN.ne' ((Nat.coprime_zero_left _).mp (h0 ▸ hcop))
  have hvc : validCiphertext (p * q) (encNat c) = true := by
    rw [validCiphertext_encNat, decide_eq_true_eq]
    exact ⟨hc0, hcN, hcop⟩
  simp only [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, hsk, hvc,
    Bool.and_self, ↓reduceIte]

/-- Key pairs in the support of `keyGen gen n` arise from a valid `KeyDesc`. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q)) := by
  supp_cases hkeys [keyGen] with ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

/-- Supported ciphertexts under a valid public key `pk = ⟨N, z⟩` have the form
`encNat (ciphertext N z m r)` with `r.Coprime N`. -/
theorem exists_of_mem_support_encrypt {n N z : ℕ} {pk : List Bool}
    (hpk : pk = encProd encNat encNat (N, z))
    (hvalid : validPublicKey pk = true) {m : Bool} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n pk m)).support) :
    ∃ r : ℕ, r.Coprime N ∧ ct = encNat (ciphertext N z m r) := by
  rw [encrypt, ite_eq_left hvalid] at hct
  supp_cases hct with ⟨r, hr, hct_eq⟩
  rw [hpk, undelimit_encProd, ofBits_encNat] at hr
  rw [hpk, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat] at hct_eq
  exact ⟨r, coprime_of_mem_support_sampleUnitMod hr, hct_eq⟩

/-- Perfect correctness for the key pair `(⟨N, z⟩, ⟨p, q⟩)` of a valid `KeyDesc`. -/
theorem KeyDesc.decrypt_encrypt (k : KeyDesc) {n : ℕ} (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (k.modulus, k.z)) m)).support) :
    decrypt (encProd encNat encNat (k.p, k.q)) ct = some m := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl k.validPublicKey hct
  have hvc := validCiphertext_ciphertext k.one_lt_modulus k.coprime_z hr m
  rw [validCiphertext_encNat, decide_eq_true_eq] at hvc
  rw [decrypt_encProd (validSecretKey_modulusDesc k.toModulusDesc) hvc.2.1 hvc.2.2,
    k.decryptNat_ciphertext hr m]

/-- **Perfect correctness of Goldwasser-Micali encryption** (for any external valid-key sampler
`gen`; after [KatzLindell2020], Construction 15.28, locator not verified). -/
theorem decrypt_encrypt {gen : ℕ → ProbComp KeyDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some m := by
  obtain ⟨k, rfl⟩ := exists_of_mem_support_keyGen hkeys
  dsimp only at hct ⊢
  exact k.decrypt_encrypt m hct

/-- **Preservation of plaintext XOR under ciphertext multiplication** (after [KatzLindell2020],
Definition 15.14 and Exercise 15.11, first clause; locators not verified). -/
theorem decrypt_mulCiphertexts {gen : ℕ → ProbComp KeyDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {b₁ b₂ : Bool} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 b₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 b₂)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) = some (b₁ ^^ b₂) := by
  obtain ⟨k, hkeq⟩ := exists_of_mem_support_keyGen hkeys
  obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
  have hvpk : validPublicKey keys.1 = true := hpk ▸ k.validPublicKey
  obtain ⟨r₁, hr₁, rfl⟩ := exists_of_mem_support_encrypt hpk hvpk hct₁
  obtain ⟨r₂, hr₂, rfl⟩ := exists_of_mem_support_encrypt hpk hvpk hct₂
  have hvc₁ := validCiphertext_ciphertext k.one_lt_modulus k.coprime_z hr₁ b₁
  have hvc₂ := validCiphertext_ciphertext k.one_lt_modulus k.coprime_z hr₂ b₂
  have hr : ((if b₁ && b₂ then k.z else 1) * r₁ * r₂).Coprime k.modulus :=
    ((by cases b₁ && b₂ <;> first | exact Nat.coprime_one_left _ | exact k.coprime_z :
      Nat.Coprime _ _).mul_left hr₁).mul_left hr₂
  have hvc := validCiphertext_ciphertext k.one_lt_modulus k.coprime_z hr (b₁ ^^ b₂)
  rw [validCiphertext_encNat, decide_eq_true_eq] at hvc
  simp only [hpk, hsk, mulCiphertexts, undelimit_encProd, ofBits_encNat, k.validPublicKey, hvc₁,
    hvc₂, Bool.and_self, ↓reduceIte, mulCiphertextsNat_ciphertext (NeZero.ne k.modulus),
    decrypt_encProd (validSecretKey_modulusDesc k.toModulusDesc) hvc.2.1 hvc.2.2,
    k.decryptNat_ciphertext hr (b₁ ^^ b₂)]

/-! ### Ideal unit-sampling encryption, re-randomization, and distributional XOR homomorphism -/

/-- Ideal Goldwasser-Micali unit-level encryption law: sample `r` uniformly from `(ZMod N)ˣ` and
output `(if m then z else 1) * r ^ 2`. -/
noncomputable def idealEncryptUnit (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (m : Bool) :
    PMF (ZMod N)ˣ :=
  (PMF.uniformOfFintype (ZMod N)ˣ).map fun r => (if m then z else 1) * r ^ 2

/-- Ideal Goldwasser-Micali word-level encryption law: encode the canonical residue of
`idealEncryptUnit N z m` via `encNat`. -/
noncomputable def idealEncrypt (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (m : Bool) :
    PMF (List Bool) :=
  (idealEncryptUnit N z m).map fun u => encNat u.val.val

/-- **Ideal unit-level ciphertext re-randomization** (abstract uniform-unit stand-in for
[KatzLindell2020], Exercise 15.11, locator not verified; does not assert exact equality for the
capped fair-bit sampler `encrypt`): multiplying any fixed ciphertext `(if m then z else 1) * r₀ ^ 2`
by `r ^ 2` for a uniform unit `r` yields `idealEncryptUnit N z m`. -/
theorem rerandomize_idealEncryptUnit_eq (N : ℕ) [NeZero N] (z r₀ : (ZMod N)ˣ) (m : Bool) :
    ((PMF.uniformOfFintype (ZMod N)ˣ).map fun r => ((if m then z else 1) * r₀ ^ 2) * r ^ 2) =
      idealEncryptUnit N z m := by
  unfold idealEncryptUnit
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft r₀), PMF.map_comp]
  congr 1; funext r; simp [mul_pow, mul_assoc]

private theorem mulCiphertextsNat_unit_val {N : ℕ} (u v : (ZMod N)ˣ) :
    mulCiphertextsNat N u.val.val v.val.val = (u * v).val.val := by
  simp only [mulCiphertextsNat, Units.val_mul, ZMod.val_mul]

private theorem mulCiphertexts_unit_val {N : ℕ} [NeZero N] (a u v : (ZMod N)ˣ) :
    mulCiphertexts (encProd encNat encNat (N, a.val.val))
      (encNat u.val.val) (encNat v.val.val) = encNat (u * v).val.val := by
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne N)) with rfl | hN
  · have h0 (x : (ZMod 1)ˣ) : x.val.val = 0 := Nat.lt_one_iff.mp x.val.val_lt
    rw [h0 a, h0 u, h0 v, h0 (u * v)]
    have henc0 : encNat 0 = [] := rfl
    rw [henc0]
    exact mulCiphertexts_eq_nil_of_invalid (by simp [validCiphertext_nil])
  · simp only [mulCiphertexts, undelimit_encProd, ofBits_encNat, validPublicKey_unit_val hN a,
      validCiphertext_unit_val hN u, validCiphertext_unit_val hN v, Bool.and_self, ↓reduceIte,
      mulCiphertextsNat_unit_val]

/-- Word-level ciphertext re-randomization for the abstract uniform-unit law `idealEncrypt` via
`mulCiphertexts` with a fresh draw from `idealEncrypt N z false` (stand-in for ideal unit sampling,
not the capped fair-bit sampler `encrypt`; see `closeTo_mulCiphertexts_encrypt` for the `1 / 2 ^ n`
statistical analogue). -/
theorem rerandomize_idealEncrypt_eq (N : ℕ) [NeZero N] (z r₀ : (ZMod N)ˣ) (m : Bool) :
    (do
      let ct ← idealEncrypt N z false
      pure (mulCiphertexts (encProd encNat encNat (N, z.val.val))
        (encNat ((if m then z else 1) * r₀ ^ 2).val.val) ct)) =
      idealEncrypt N z m := by
  conv_rhs => rw [idealEncrypt, ← rerandomize_idealEncryptUnit_eq N z r₀ m]
  simp only [idealEncrypt, idealEncryptUnit, PMF.map, Bool.false_eq_true, ↓reduceIte, one_mul,
    mulCiphertexts_unit_val, rhl_inline]

/-- Multiplying an ideal ciphertext by `z ^ b * s ^ 2` adds `b` to its plaintext: re-randomization
absorbs the square `s ^ 2`, and `z ^ 2` when both `m` and `b` are set. -/
theorem idealEncryptUnit_map_mul (N : ℕ) [NeZero N] (z s : (ZMod N)ˣ) (m b : Bool) :
    (idealEncryptUnit N z m).map (· * ((if b then z else 1) * s ^ 2)) =
      idealEncryptUnit N z (m ^^ b) := by
  rw [← rerandomize_idealEncryptUnit_eq N z ((if m && b then z else 1) * s) (m ^^ b),
    idealEncryptUnit, PMF.map_comp]
  congr 1
  funext r
  cases m <;> cases b <;> simp [pow_two, mul_comm, mul_left_comm]

/-- **Ideal distributional XOR homomorphism on `(ZMod N)ˣ`** (abstract uniform-unit stand-in for
[KatzLindell2020], Exercise 15.11, locator not verified; exact equality fails for the capped
fair-bit sampler `encrypt`). -/
theorem idealEncryptUnit_mul_eq (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (b₁ b₂ : Bool) :
    (do
      let c₁ ← idealEncryptUnit N z b₁
      let c₂ ← idealEncryptUnit N z b₂
      pure (c₁ * c₂)) =
      idealEncryptUnit N z (b₁ ^^ b₂) := by
  rhl_swap left c₂ to_front
  have h (r₂ : (ZMod N)ˣ) := idealEncryptUnit_map_mul N z r₂ b₁ b₂
  simp only [idealEncryptUnit, PMF.map, rhl_inline] at h ⊢
  simp only [h, PMF.bind_const]

/-- **Ideal-sampler distributional XOR homomorphism** (abstract uniform-unit stand-in for
[KatzLindell2020], Exercise 15.11, p. 568, and Definition 15.14, second clause; locators not
verified): multiplying two independent ideal ciphertexts of `b₁` and `b₂` with `mulCiphertexts`
produces the exact fresh ideal ciphertext distribution `idealEncrypt N z (b₁ ^^ b₂)`.

This exact distributional equality holds only for the abstract uniform-unit law `idealEncrypt`,
**not** for the implemented capped fair-bit encryption algorithm `encrypt`, which provably violates
exact distributional XOR homomorphism at every security parameter `n`
(`eval_mulCiphertexts_encrypt_ne_encrypt`); see `closeTo_mulCiphertexts_encrypt` and
`closeTo_mulCiphertexts` for the `1 / 2 ^ n` statistical closeness bounds on `encrypt`. -/
theorem idealEncrypt_mulCiphertexts_eq (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (b₁ b₂ : Bool) :
    (do
      let ct₁ ← idealEncrypt N z b₁
      let ct₂ ← idealEncrypt N z b₂
      pure (mulCiphertexts (encProd encNat encNat (N, z.val.val)) ct₁ ct₂)) =
      idealEncrypt N z (b₁ ^^ b₂) := by
  conv_rhs => rw [idealEncrypt, ← idealEncryptUnit_mul_eq N z b₁ b₂]
  simp only [idealEncrypt, mulCiphertexts_unit_val, rhl_inline]

/-- When `IsSquare y`, `idealEncryptUnit N y m` is independent of `m`. -/
theorem idealEncryptUnit_of_isSquare (N : ℕ) [NeZero N] {y : (ZMod N)ˣ} (hy : IsSquare y)
    (m : Bool) :
    idealEncryptUnit N y m = idealEncryptUnit N y false := by
  cases m
  · rfl
  · obtain ⟨s, rfl⟩ := hy
    simpa only [idealEncryptUnit, ↓reduceIte, Bool.false_eq_true, one_mul, pow_two] using
      rerandomize_idealEncryptUnit_eq N (s * s) s false

/-- Word-level lossiness on quadratic-residue keys: when `IsSquare y`, `idealEncrypt N y m` is
independent of `m`. -/
theorem idealEncrypt_of_isSquare (N : ℕ) [NeZero N] {y : (ZMod N)ˣ} (hy : IsSquare y) (m : Bool) :
    idealEncrypt N y m = idealEncrypt N y false := by
  simp only [idealEncrypt, idealEncryptUnit_of_isSquare N hy m]

/-- Word-level `idealEncryptUnit_map_mul`: multiplying an ideal ciphertext by the residue of
`z ^ b * s ^ 2` with `mulCiphertexts` under any valid public key `⟨N, a⟩` adds `b` to its
plaintext. -/
theorem idealEncrypt_map_mulCiphertexts (N : ℕ) [NeZero N] (z s a : (ZMod N)ˣ) (m b : Bool) :
    (idealEncrypt N z m).map (fun ct => mulCiphertexts (encProd encNat encNat (N, a.val.val)) ct
      (encNat ((if b then z else 1) * s ^ 2).val.val)) =
      idealEncrypt N z (m ^^ b) := by
  simp only [idealEncrypt, ← idealEncryptUnit_map_mul N z s m b, mulCiphertexts_unit_val,
    rhl_inline]

/-! ### Sampling statistical distance between `encrypt` and `idealEncrypt` -/

private theorem units_injOn (N : ℕ) [NeZero N] :
    Set.InjOn (fun u : (ZMod N)ˣ => u.val.val) (Finset.univ : Finset (ZMod N)ˣ) :=
  fun _ _ _ _ huv => Units.ext (ZMod.val_injective N huv)

private theorem units_lt_two_pow (N : ℕ) [NeZero N] :
    ∀ u ∈ (Finset.univ : Finset (ZMod N)ˣ), u.val.val < 2 ^ (encNat N).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self N)

private theorem unitPred_iff_mem {N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) :
    decide (0 < r ∧ r < N ∧ r.Coprime N) = true ↔
      ∃ u ∈ (Finset.univ : Finset (ZMod N)ˣ), u.val.val = r := by
  simp only [decide_eq_true_eq, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hrN, hcop⟩
    refine ⟨ZMod.unitOfCoprime r hcop, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hrN]
  · rintro ⟨u, rfl⟩
    have hcop := ZMod.val_coe_unit_coprime u
    have hpos : 0 < u.val.val :=
      Nat.pos_of_ne_zero fun h0 => hN.ne' ((Nat.coprime_zero_left _).mp (h0 ▸ hcop))
    exact ⟨hpos, u.val.val_lt, hcop⟩

private def unitRejectionSpec (d : ModulusDesc) : BlockRejectionSpec ℕ :=
  natPredRejectionSpec (encNat (d.p * d.q)).length
    (fun r => decide (0 < r ∧ r < d.p * d.q ∧ r.Coprime (d.p * d.q)))

private theorem rejectProb_unitRejectionSpec_le (d : ModulusDesc) :
    (unitRejectionSpec d).rejectProb ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hNpos : 0 < d.p * d.q := lt_trans Nat.zero_lt_one d.one_lt_mul
  have hsize_pos : 0 < (d.p * d.q).size := Nat.size_pos.mpr hNpos
  have hpow_le : 2 ^ ((d.p * d.q).size - 1) ≤ d.p * d.q :=
    Nat.lt_size.mp (Nat.sub_lt hsize_pos one_pos)
  have htot : (Finset.univ : Finset (ZMod (d.p * d.q))ˣ).card = (d.p - 1) * (d.q - 1) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_mul ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq),
      Nat.totient_prime d.prime_p, Nat.totient_prime d.prime_q]
  have h2tot : d.p * d.q ≤ 2 * ((d.p - 1) * (d.q - 1)) := by
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    have hne := d.ne_pq
    have hcase : 4 ≤ d.p ∨ 4 ≤ d.q := by omega
    zify [show 1 ≤ d.p by omega, show 1 ≤ d.q by omega]
    rcases hcase with hp4 | hq4 <;> nlinarith
  have hfour : 2 ^ (encNat (d.p * d.q)).length ≤
      4 * (Finset.univ : Finset (ZMod (d.p * d.q))ˣ).card := by
    rw [encNat_apply, Nat.size_eq_bits_len, htot]
    have hsplit : 2 ^ (d.p * d.q).size = 2 * 2 ^ ((d.p * d.q).size - 1) := by
      conv_lhs => rw [show (d.p * d.q).size = ((d.p * d.q).size - 1) + 1 by omega, pow_succ']
    omega
  simpa [unitRejectionSpec] using rejectProb_natPredRejectionSpec_le (units_injOn (d.p * d.q))
    (units_lt_two_pow (d.p * d.q)) (unitPred_iff_mem d.one_lt_mul) (k := 4) (by norm_num) hfour

private theorem mulCiphertexts_comm (pk ct₁ ct₂ : List Bool) :
    mulCiphertexts pk ct₁ ct₂ = mulCiphertexts pk ct₂ ct₁ := by
  simp only [mulCiphertexts, mulCiphertextsNat]
  rw [Nat.mul_comm (ofBits ct₁), Bool.and_assoc, Bool.and_comm (validCiphertext _ ct₁),
    ← Bool.and_assoc]

private theorem singleLaw_unitRejectionSpec (d : ModulusDesc) (a : ℕ) :
    (unitRejectionSpec d).singleLaw (some a) =
      (unitRejectionSpec d).acceptProb *
        ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val) a := by
  have : Nonempty (Finset.univ : Finset (ZMod (d.p * d.q))ˣ) := ⟨⟨1, Finset.mem_univ _⟩⟩
  have hlaw :
      ((PMF.uniformOfFintype (Finset.univ : Finset (ZMod (d.p * d.q))ˣ)).map
        fun u => u.val.val.val) =
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val) := by
    relabel_uniform (Equiv.subtypeUnivEquiv Finset.mem_univ)
  rw [← hlaw]
  exact singleLaw_natPredRejectionSpec_eq_mul (units_injOn (d.p * d.q))
    (units_lt_two_pow (d.p * d.q)) (unitPred_iff_mem d.one_lt_mul) a

private theorem eval_encrypt_eq_map (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) :
    ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m) =
      (ProbComp.eval (sampleUnitMod n (d.p * d.q))).map
        fun r => encNat (ciphertext (d.p * d.q) y.val.val m r) := by
  simp only [encrypt, validPublicKey_unit_val d.one_lt_mul y, ↓reduceIte, undelimit_encProd,
    dropDelimited_encProd, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  rfl

private theorem map_uniform_ciphertext_eq_idealEncrypt (d : ModulusDesc)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) :
    ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val).map
        (fun r => encNat (ciphertext (d.p * d.q) y.val.val m r)) =
      idealEncrypt (d.p * d.q) y m := by
  simp only [idealEncrypt, idealEncryptUnit, PMF.map_comp, Function.comp_def,
    ciphertext_eq_unit_val (ZMod.val_coe_unit_coprime y) (ZMod.val_coe_unit_coprime _),
    ZMod.unitOfCoprime_val]

/-- For every `d : ModulusDesc` (with no prime bit-length lower bound),
`sampleUnitMod n (d.p * d.q)` is within `1 / 2 ^ (n + 1)` statistical distance (`CloseTo`) of a
uniform unit in `(ZMod (d.p * d.q))ˣ`. -/
theorem closeTo_sampleUnitMod (d : ModulusDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleUnitMod n (d.p * d.q)))
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val)
      ↑(1 / 2 ^ (n + 1) : ℝ≥0) := by
  have hpow : (unitRejectionSpec d).rejectProb ^ (3 * (n + 1)) ≤
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [pow_mul, ← one_div_pow, ENNReal.coe_pow]
    refine pow_le_pow_left ((pow_le_pow_left (rejectProb_unitRejectionSpec_le d) 3).trans ?_) _
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  rw [sampleUnitMod, ProbComp.eval_sampleBlockCapped]
  exact ((unitRejectionSpec d).closeTo_runCapped
    (singleLaw_unitRejectionSpec d) 1 (3 * (n + 1))).mono hpow

/-- For every `d : ModulusDesc` (with no prime bit-length lower bound), unit `y`, and bit `m`,
the implemented fair-bit encryption `encrypt n ⟨d.p * d.q, y⟩ m` is within `1 / 2 ^ (n + 1)`
statistical distance (`CloseTo`) of the ideal uniform-unit law `idealEncrypt (d.p * d.q) y m`. -/
theorem closeTo_encrypt_idealEncrypt (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) :
    CloseTo (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m))
      (idealEncrypt (d.p * d.q) y m) ↑(1 / 2 ^ (n + 1) : ℝ≥0) := by
  rw [eval_encrypt_eq_map, ← map_uniform_ciphertext_eq_idealEncrypt d y m]
  exact (closeTo_sampleUnitMod d n).map fun r => encNat (ciphertext (d.p * d.q) y.val.val m r)

/-- **Statistical XOR homomorphism (one fixed ciphertext)** (library-adapted statistical analogue
of [KatzLindell2020], Definition 15.14 and Exercise 15.11, p. 568, locators not verified):
multiplying any supported ciphertext `ct₁` of `b₁` under `⟨d.p * d.q, y⟩` by a fresh fair-bit
encryption `encrypt n pk b₂` lies within `1 / 2 ^ n` statistical distance (`CloseTo`) of a fresh
encryption `encrypt n pk (b₁ ^^ b₂)`, with no prime bit-length lower bound. Setting `b₂ = false`
gives `1 / 2 ^ n` statistical ciphertext re-randomization. Unlike `idealEncrypt_mulCiphertexts_eq`,
exact distributional equality fails for `encrypt` at every `n`
(`eval_mulCiphertexts_encrypt_ne_encrypt`). -/
theorem closeTo_mulCiphertexts_encrypt (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (b₁ b₂ : Bool) {ct₁ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval
      (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₁)).support) :
    CloseTo
      ((ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₂)).map
        (mulCiphertexts (encProd encNat encNat (d.p * d.q, y.val.val)) ct₁))
      (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) (b₁ ^^ b₂)))
      ↑(1 / 2 ^ n : ℝ≥0) := by
  let pk := encProd encNat encNat (d.p * d.q, y.val.val)
  obtain ⟨r₁, hr₁, rfl⟩ :=
    exists_of_mem_support_encrypt rfl (validPublicKey_unit_val d.one_lt_mul y) hct₁
  have hct_eq : ciphertext (d.p * d.q) y.val.val b₁ r₁ =
      ((if b₁ then y else 1) * (ZMod.unitOfCoprime r₁ hr₁) ^ 2).val.val := by
    rw [ciphertext_eq_unit_val (ZMod.val_coe_unit_coprime y) hr₁ b₁, ZMod.unitOfCoprime_val]
  have hcomm : mulCiphertexts pk (encNat (ciphertext (d.p * d.q) y.val.val b₁ r₁)) =
      fun ct₂ => mulCiphertexts pk ct₂ (encNat (ciphertext (d.p * d.q) y.val.val b₁ r₁)) :=
    funext fun ct₂ => mulCiphertexts_comm pk _ ct₂
  have hideal :
      (idealEncrypt (d.p * d.q) y b₂).map
          (mulCiphertexts pk (encNat (ciphertext (d.p * d.q) y.val.val b₁ r₁))) =
        idealEncrypt (d.p * d.q) y (b₁ ^^ b₂) := by
    rw [hcomm, hct_eq,
      idealEncrypt_map_mulCiphertexts (d.p * d.q) y (ZMod.unitOfCoprime r₁ hr₁) y b₂ b₁,
      Bool.xor_comm]
  have h1 := (closeTo_encrypt_idealEncrypt d n y b₂).map
    (mulCiphertexts pk (encNat (ciphertext (d.p * d.q) y.val.val b₁ r₁)))
  rw [hideal] at h1
  have hadd : (↑(1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + ↑(1 / 2 ^ (n + 1) : ℝ≥0) =
      ↑(1 / 2 ^ n : ℝ≥0) := by
    rw [← ENNReal.coe_add]
    congr 1
    rw [pow_succ]
    ring
  exact hadd ▸ h1.trans (closeTo_encrypt_idealEncrypt d n y (b₁ ^^ b₂)).symm

/-- **Statistical XOR homomorphism (two independent ciphertexts)** (library-adapted statistical
analogue of [KatzLindell2020], Definition 15.14 and Exercise 15.11, p. 568, locators not
verified): multiplying two independent fair-bit encryptions of `b₁` and `b₂` under `⟨d.p * d.q, y⟩`
via `mulCiphertexts` lies within `1 / 2 ^ n` statistical distance (`CloseTo`) of a fresh encryption
`encrypt n pk (b₁ ^^ b₂)`, with no prime bit-length lower bound. -/
theorem closeTo_mulCiphertexts (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (b₁ b₂ : Bool) :
    CloseTo
      (ProbComp.eval (do
        let ct₁ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₁
        let ct₂ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₂
        return mulCiphertexts (encProd encNat encNat (d.p * d.q, y.val.val)) ct₁ ct₂))
      (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) (b₁ ^^ b₂)))
      ↑(1 / 2 ^ n : ℝ≥0) := by
  have h := CloseTo.bind_right
    (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₁))
    fun _ hct₁ => closeTo_mulCiphertexts_encrypt d n y b₁ b₂ hct₁
  rw [PMF.bind_const] at h
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def] using h

private theorem eval_encrypt_apply (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) (ct : List Bool) :
    ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m) ct =
      (1 - (unitRejectionSpec d).rejectProb ^ (3 * (n + 1))) * idealEncrypt (d.p * d.q) y m ct +
        if ct = encNat (ciphertext (d.p * d.q) y.val.val m 1) then
          (unitRejectionSpec d).rejectProb ^ (3 * (n + 1))
        else 0 := by
  let f : ℕ → List Bool := fun r => encNat (ciphertext (d.p * d.q) y.val.val m r)
  let target : PMF ℕ := (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map fun u => u.val.val
  rw [eval_encrypt_eq_map, sampleUnitMod, ProbComp.eval_sampleBlockCapped, PMF.map_apply]
  have htsum :
      (∑' r, @ite ℝ≥0∞ (ct = f r) (Classical.propDecidable _)
          ((unitRejectionSpec d).runCapped 1 (3 * (n + 1)) r) 0) =
        ∑' r, ((1 - (unitRejectionSpec d).rejectProb ^ (3 * (n + 1))) *
            (@ite ℝ≥0∞ (ct = f r) (Classical.propDecidable _) (target r) 0) +
          if r = 1 then
            (if ct = f 1 then (unitRejectionSpec d).rejectProb ^ (3 * (n + 1)) else 0)
          else 0) := by
    refine tsum_congr fun r => ?_
    rw [BlockRejectionSpec.runCapped_apply (singleLaw_unitRejectionSpec d) 1 (3 * (n + 1)) r]
    by_cases hr : r = 1
    · subst hr
      by_cases hc : ct = f 1
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, ↓reduceIte, mul_zero, add_zero]
    · by_cases hc : ct = f r
      · simp only [hr, hc, ↓reduceIte, add_zero]
        rfl
      · simp only [hr, hc, ↓reduceIte, mul_zero, add_zero]
  refine htsum.trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq]
  congr 1
  rw [← map_uniform_ciphertext_eq_idealEncrypt d y m, PMF.map_apply]

private theorem tsum_eval_encrypt_mul (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) (g : List Bool → ℝ≥0∞) :
    ∑' ct, ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m) ct * g ct =
      (1 - (unitRejectionSpec d).rejectProb ^ (3 * (n + 1))) *
        (∑' ct, idealEncrypt (d.p * d.q) y m ct * g ct) +
      (unitRejectionSpec d).rejectProb ^ (3 * (n + 1)) *
        g (encNat (ciphertext (d.p * d.q) y.val.val m 1)) := by
  simp_rw [eval_encrypt_apply d n y m, add_mul, mul_assoc]
  rw [tsum_add, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_single (encNat (ciphertext (d.p * d.q) y.val.val m 1))]
  · simp only [↓reduceIte]
  · intro ct hct
    rw [ite_eq_right hct, zero_mul]

private theorem rejectProb_unitRejectionSpec_pos (d : ModulusDesc) :
    0 < (unitRejectionSpec d).rejectProb := by
  rw [unitRejectionSpec, pos_iff_ne_zero, BlockRejectionSpec.rejectProb, ← PMF.mem_support_iff,
    BlockRejectionSpec.singleLaw, PMF.mem_support_map_iff]
  refine ⟨List.ofFn fun _ : Fin (encNat (d.p * d.q)).length => false, ?_, ?_⟩
  · rw [BitString.uniformList, PMF.mem_support_map_iff]
    refine ⟨fun _ => false, ?_, rfl⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  · have hzero : ∀ k, BitString.binaryValue (List.replicate k false) = 0 :=
      Nat.rec rfl fun _ ih => by
        simpa only [BitString.binaryValue, List.replicate_succ, List.foldl_cons,
          Bool.toNat_false, mul_zero, add_zero] using ih
    simp [natPredRejectionSpec, List.ofFn_const, hzero]

private theorem idealEncrypt_fallback_lt_one (d : ModulusDesc) (y : (ZMod (d.p * d.q))ˣ)
    (m : Bool) :
    idealEncrypt (d.p * d.q) y m (encNat (ciphertext (d.p * d.q) y.val.val m 1)) < 1 := by
  have h2cop : Nat.Coprime 2 (d.p * d.q) :=
    ((Nat.coprime_primes Nat.prime_two d.prime_p).mpr d.two_lt_p.ne).mul_right
      ((Nat.coprime_primes Nat.prime_two d.prime_q).mpr d.two_lt_q.ne)
  let u2 : (ZMod (d.p * d.q))ˣ := ZMod.unitOfCoprime 2 h2cop
  let c₂ := encNat ((if m then y else 1) * u2 ^ 2).val.val
  have hne : encNat (ciphertext (d.p * d.q) y.val.val m 1) ≠ c₂ := fun heq => by
    have hval := encNat.injective heq
    rw [ciphertext_eq_unit_val (ZMod.val_coe_unit_coprime y) (Nat.coprime_one_left _) m,
      ZMod.unitOfCoprime_val] at hval
    have hu := congrArg (fun u : (ZMod (d.p * d.q))ˣ => (u : ZMod (d.p * d.q)).val)
      (mul_left_cancel (Units.ext (ZMod.val_injective (d.p * d.q) hval)))
    have h4lt : 2 ^ 2 < d.p * d.q := by nlinarith [d.two_lt_p, d.two_lt_q]
    simp only [Units.val_pow_eq_pow_val, u2, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, one_pow,
      ZMod.val_natCast_of_lt h4lt, ZMod.val_natCast_of_lt d.one_lt_mul] at hu
    omega
  have hmem : c₂ ∈ (idealEncrypt (d.p * d.q) y m).support := by
    simp only [idealEncrypt, idealEncryptUnit, PMF.mem_support_map_iff]
    exact ⟨_, ⟨u2, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩, rfl⟩
  have hsum := sum_le_tsum (s := ({encNat (ciphertext (d.p * d.q) y.val.val m 1), c₂} :
    Finset (List Bool))) (f := fun x => idealEncrypt (d.p * d.q) y m x)
  rw [Finset.sum_pair hne, PMF.tsum_coe] at hsum
  exact (ENNReal.lt_add_right (PMF.apply_ne_top _ _) ((PMF.mem_support_iff _ _).mp hmem)).trans_le
    hsum

private theorem ennreal_quad_lt {ε q : ℝ≥0∞} (hε0 : 0 < ε) (hε1 : ε < 1) (hq1 : q < 1) :
    (1 - ε) * ((1 - ε) * q + ε * q) + ε * ((1 - ε) * q + ε) < (1 - ε) * q + ε := by
  have hsub : 1 - ε + ε = 1 := tsub_add_cancel_of_le hε1.le
  have h1 : (1 - ε) * q + ε * q = q := by rw [← add_mul, hsub, one_mul]
  have hmul : (1 - ε) * q < 1 - ε := by
    simpa only [mul_comm, one_mul] using ENNReal.mul_lt_mul_left (tsub_pos_of_lt hε1).ne'
      (ENNReal.sub_ne_top ENNReal.one_ne_top) hq1
  have h2 : (1 - ε) * q + ε < 1 :=
    (ENNReal.add_lt_add_right (ne_top_of_lt hε1) hmul).trans_eq hsub
  have hmul2 : ε * ((1 - ε) * q + ε) < ε := by
    simpa only [mul_comm, mul_one] using ENNReal.mul_lt_mul_left hε0.ne' (ne_top_of_lt hε1) h2
  rw [h1]
  exact ENNReal.add_lt_add_left
    (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (ne_top_of_lt hq1)) hmul2

/-- **Exact distributional XOR homomorphism fails for fair-bit `encrypt` at every `n`:**
for every `d : ModulusDesc`, unit `y : (ZMod (d.p * d.q))ˣ`, security parameter `n : ℕ`, and
message bits `b₁ b₂ : Bool`, multiplying two independent fair-bit encryptions of `b₁` and `b₂`
with `mulCiphertexts` puts strictly less probability mass on the fallback ciphertext
`encNat (ciphertext (d.p * d.q) y.val.val (b₁ ^^ b₂) 1)` than a fresh fair-bit encryption of
`b₁ ^^ b₂`. In particular, unlike `idealEncrypt` (`idealEncrypt_mulCiphertexts_eq`), the
implemented fair-bit encryption `encrypt` violates exact distributional XOR homomorphism at every
`n` (`eval_mulCiphertexts_encrypt_ne_encrypt`). -/
theorem eval_mulCiphertexts_encrypt_apply_fallback_lt (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (b₁ b₂ : Bool) :
    (ProbComp.eval (do
      let ct₁ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₁
      let ct₂ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₂
      return mulCiphertexts (encProd encNat encNat (d.p * d.q, y.val.val)) ct₁ ct₂))
      (encNat (ciphertext (d.p * d.q) y.val.val (b₁ ^^ b₂) 1)) <
    (ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) (b₁ ^^ b₂)))
      (encNat (ciphertext (d.p * d.q) y.val.val (b₁ ^^ b₂) 1)) := by
  let ε := (unitRejectionSpec d).rejectProb ^ (3 * (n + 1))
  let ct0 := encNat (ciphertext (d.p * d.q) y.val.val (b₁ ^^ b₂) 1)
  have hε_lt : ε < 1 :=
    (pow_le_pow_left (rejectProb_unitRejectionSpec_le d) _).trans_lt <| by
      rw [← ENNReal.coe_pow, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  have hε_pos : 0 < ε :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (rejectProb_unitRejectionSpec_pos d).ne')
  have hc_eq (m : Bool) :
      ciphertext (d.p * d.q) y.val.val m 1 =
        ((if m then y else 1) * (1 : (ZMod (d.p * d.q))ˣ) ^ 2).val.val := by
    have h1u : ZMod.unitOfCoprime 1 (Nat.coprime_one_left (d.p * d.q)) = 1 :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    rw [ciphertext_eq_unit_val (ZMod.val_coe_unit_coprime y) (Nat.coprime_one_left _) m,
      ZMod.unitOfCoprime_val, h1u]
  rw [eval_encrypt_apply d n y (b₁ ^^ b₂), ite_eq_left rfl]
  refine lt_of_le_of_lt ?_
    (ennreal_quad_lt hε_pos hε_lt (idealEncrypt_fallback_lt_one d y (b₁ ^^ b₂)))
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  rw [tsum_eval_encrypt_mul d n y b₁]
  simp_rw [tsum_eval_encrypt_mul d n y b₂]
  have ha := congrArg (· ct0) (idealEncrypt_mulCiphertexts_eq (d.p * d.q) y b₁ b₂)
  have hb := congrArg (· ct0) (idealEncrypt_map_mulCiphertexts (d.p * d.q) y 1 y b₁ b₂)
  have hc := congrArg (· ct0) (idealEncrypt_map_mulCiphertexts (d.p * d.q) y 1 y b₂ b₁)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply] at ha
  simp only [PMF.map, PMF.bind_apply, Function.comp_apply, ← hc_eq b₂] at hb
  simp only [PMF.map, PMF.bind_apply, Function.comp_apply, ← hc_eq b₁, Bool.xor_comm b₂ b₁] at hc
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (add_le_add ?_ (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _))) zero_le)
  · refine le_of_eq (congrArg ((1 - ε) * ·) ?_)
    simp_rw [mul_add, mul_left_comm (idealEncrypt (d.p * d.q) y b₁ _)]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ha, hb]
  · refine le_of_eq (congrArg ((1 - ε) * ·) ?_)
    simp_rw [mulCiphertexts_comm (encProd encNat encNat (d.p * d.q, y.val.val)) (encNat _)]
    exact hc

/-- **Refutation of exact distributional XOR homomorphism for `encrypt`:** for every
`d : ModulusDesc`, unit `y : (ZMod (d.p * d.q))ˣ`, security parameter `n : ℕ`, and bits
`b₁ b₂ : Bool`, multiplying two independent fair-bit encryptions of `b₁` and `b₂` with
`mulCiphertexts` does **not** equal the fresh fair-bit encryption distribution
`encrypt n pk (b₁ ^^ b₂)` (contrast `idealEncrypt_mulCiphertexts_eq` for the abstract
uniform-unit law `idealEncrypt`, and `closeTo_mulCiphertexts` for `1 / 2 ^ n` statistical
closeness). -/
theorem eval_mulCiphertexts_encrypt_ne_encrypt (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (b₁ b₂ : Bool) :
    ProbComp.eval (do
      let ct₁ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₁
      let ct₂ ← encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) b₂
      return mulCiphertexts (encProd encNat encNat (d.p * d.q, y.val.val)) ct₁ ct₂) ≠
    ProbComp.eval (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) (b₁ ^^ b₂)) := by
  intro h
  exact ne_of_lt (eval_mulCiphertexts_encrypt_apply_fallback_lt d n y b₁ b₂)
    (congrArg (fun μ => μ (encNat (ciphertext (d.p * d.q) y.val.val (b₁ ^^ b₂) 1))) h)

/-- Replacing `encrypt` by `idealEncrypt` inside any continuation `k` changes game advantage by at
most `1 / 2 ^ (n + 1)` for every `d : ModulusDesc` (no prime bit-length lower bound). -/
theorem advantage_encrypt_idealEncrypt_le (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval
        (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m)).bind k)
      ((idealEncrypt (d.p * d.q) y m).bind k) ≤
      1 / 2 ^ (n + 1) :=
  Game.advantage_bind_le_of_closeTo (closeTo_encrypt_idealEncrypt d n y m) k

/-! ### Ideal-key-law single-bit QR reduction step -/

/-- **Single-bit QR reduction distinguisher** ([KatzLindell2020], proof of Theorem 15.29). -/
noncomputable def qrDistinguisher (adversary : Encryption.Adversary) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool :=
  Encryption.keyDistinguisher encrypt adversary n (encProd encNat encNat input)

/-- `qrDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
theorem isPPTOn_qrDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => qrDistinguisher adversary input.1 input.2) := by
  have hD := (Encryption.isPPT_keyDistinguisher isPPTOn_encrypt hA).on
  realize_ppt [qrDistinguisher]

private theorem advantage_publicKeyGameOn_qrRealEnsemble_le {M : Type}
    (valid : ℕ → List Bool → M → M → Bool) (setup : ℕ → PMF ModulusDesc)
    (enc : ℕ → List Bool → M → ProbComp (List Bool))
    (idealEnc : ∀ d : ModulusDesc, (ZMod (d.p * d.q))ˣ → M → PMF (List Bool))
    (adversary : Encryption.AdversaryOf M) (n : ℕ) (B : ℝ≥0)
    (hideal : ∀ d (y : quadResidueSet d.p d.q) pk m₀ m₁,
      valid n pk m₀ m₁ = true → idealEnc d y.val m₀ = idealEnc d y.val m₁)
    (hhop : ∀ bit : Bool,
      Game.advantage
        (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary bit n)
        ((setup n).bind fun d => (PMF.uniformOfFintype (quadResidueSet d.p d.q)).bind fun y =>
          let pk := encProd encNat encNat (d.p * d.q, y.val.val.val)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              (idealEnc d y.val (if bit then choice.msg₁ else choice.msg₀)).bind
                (fun ct => ProbComp.eval (adversary.guess n choice.state ct))
            else PMF.pure false) ≤ B) :
    Game.advantage
      (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary false n)
      (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary true n) ≤
      B + B := by
  refine (Game.advantage_triangle _ _ _).trans (add_le_add (hhop false) ?_)
  rw [Game.advantage_comm]
  refine (congrArg (fun g => Game.advantage _ g ≤ B) ?_).mp (hhop true)
  peel_binds d y choice
  exact ite_congr rfl (fun hv => by
    simp only [Bool.false_eq_true, ↓reduceIte, hideal d y _ _ _ hv]) fun _ => rfl

/-- Under `qrRealEnsemble`, the chosen-message advantage is at most `1 / 2 ^ n` (with no prime
bit-length lower bound). -/
theorem advantage_publicKeyGame_qrPublicKeyLaw_le {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary true n) ≤
      1 / 2 ^ n := by
  refine (advantage_publicKeyGameOn_qrRealEnsemble_le (fun _ _ _ _ => true) setup encrypt
    (fun d y m => idealEncrypt (d.p * d.q) y m) adversary n (1 / 2 ^ (n + 1))
    (fun d y _ _ _ _ => by
      simp only [idealEncrypt_of_isSquare (d.p * d.q) (Finset.mem_filter.mp y.property).2])
    fun bit => ?_).trans_eq <| by
      rw [pow_succ]
      ring
  simp only [Encryption.publicKeyGameOn, ↓reduceIte, qrRealEnsemble, rhl_inline]
  peel_binds d y _
  exact advantage_encrypt_idealEncrypt_le d n y.val _ _

/-- Ideal-key-law step toward `indcpa_textbookGoldwasserMicali` and #5293 (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified; not the cited result):
when public keys are drawn from the exact uniform `QNR_N^{+1}` distribution
`qrIdealEnsemble setup n` rather than a key-generation algorithm, single-bit chosen-plaintext
advantage is at most twice `qrDistinguisher adversary`'s QR advantage plus `1 / 2 ^ n`. -/
theorem advantage_idealPublicKeyGame_le_qr {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary true n) ≤
      2 * Game.advantage (qrRealGame setup (qrDistinguisher adversary) n)
        (qrIdealGame setup (qrDistinguisher adversary) n) +
      1 / 2 ^ n := by
  have hrep := Encryption.advantage_publicKeyGame_le
    (qrIdealEnsemble setup n) (qrRealEnsemble setup n) encrypt adversary n
  rw [distinguishingGame_qrIdealEnsemble, distinguishingGame_qrRealEnsemble,
    Game.advantage_comm (qrIdealGame _ _ n)] at hrep
  exact hrep.trans (add_le_add le_rfl (advantage_publicKeyGame_qrPublicKeyLaw_le adversary))

/-! ### Blum-modulus Goldwasser-Micali: IND-CPA from quadratic residuosity alone -/

/-- Blum-modulus Goldwasser-Micali public key `⟨N, N - 1⟩`. Its public nonresidue `N - 1`
represents `-1`, which lies in `QNR_N^{+1}` for every Blum modulus
(`neg_one_mem_positiveNonresidues`). -/
def blumPublicKey (N : ℕ) : List Bool :=
  encProd encNat encNat (N, N - 1)

/-- `blumPublicKey N` is `⟨N, z⟩` for the unit `z = -1` modulo `N = p * q`. -/
theorem blumPublicKey_eq (d : ModulusDesc) :
    blumPublicKey (d.p * d.q) =
      encProd encNat encNat (d.p * d.q, (-1 : (ZMod (d.p * d.q))ˣ).val.val) := by
  rw [blumPublicKey, d.val_neg_one]

/-- Every `ModulusDesc` yields a valid `blumPublicKey (d.p * d.q)`. -/
theorem validPublicKey_blum (d : ModulusDesc) :
    validPublicKey (blumPublicKey (d.p * d.q)) = true := by
  rw [blumPublicKey_eq d]
  exact validPublicKey_unit_val d.one_lt_mul (-1)

/-- **Blum-modulus Goldwasser-Micali key generation**: draw `d ← gen n` and output
`pk = blumPublicKey N` and `sk = ⟨p, q⟩` for `N = p * q`; encryption and decryption are `encrypt`
and `decrypt`. Unlike `keyGen`, nothing beyond the modulus is sampled: the public nonresidue `-1`
is computed from `N`, which is valid for Blum moduli (`KeyDesc.ofBlum`). -/
noncomputable def blumKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (blumPublicKey (d.p * d.q), encProd encNat encNat (d.p, d.q))

/-- `blumPublicKey` is computable in polynomial time. -/
theorem computableInPolyTime_blumPublicKey :
    ComputableInPolyTime blumPublicKey encNat encBits := by
  realize_ppt [blumPublicKey]

attribute [local fun_prop] computableInPolyTime_blumPublicKey

/-- `blumKeyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_blumKeyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (blumKeyGen gen) := by
  realize_ppt [blumKeyGen]

/-- **Perfect correctness of Blum-modulus Goldwasser-Micali encryption** whenever `gen n` draws
Blum moduli. -/
theorem decrypt_encrypt_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (m : Bool) {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some m := by
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact (KeyDesc.ofBlum d (hblum d hd)).decrypt_encrypt m
    (by simpa only [blumPublicKey, KeyDesc.ofBlum, KeyDesc.modulus] using hct)

/-- **Blum QR reduction distinguisher.** On a quadratic residuosity challenge `input = (N, y)`, run
message selection on `blumPublicKey N`, encrypt `m₀` honestly, multiply the ciphertext by `y` when
`m₀ ≠ m₁`, and return the adversary's guess. A quadratic residue `y` leaves a fresh encryption of
`m₀`. For a Blum modulus, `y ∈ QNR_N^{+1}` is `-1` times a square, so it turns the ciphertext into
a fresh encryption of `m₁` (`advantage_blumGame_le_qr`). -/
noncomputable def blumQRDistinguisher (adversary : Encryption.Adversary) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n (blumPublicKey input.1)
  let ct ← encrypt n (blumPublicKey input.1) choice.msg₀
  adversary.guess n choice.state
    (mulCiphertexts (blumPublicKey input.1) ct
      (encNat (if choice.msg₀ ^^ choice.msg₁ then input.2 else 1)))

/-- `blumQRDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
theorem isPPTOn_blumQRDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => blumQRDistinguisher adversary input.1 input.2) := by
  realize_ppt [blumQRDistinguisher]

private noncomputable def blumIdealBody (adversary : Encryption.Adversary) (n : ℕ)
    (d : ModulusDesc) (bit : Bool) : Game := do
  let choice ← ProbComp.eval (adversary.choose n (blumPublicKey (d.p * d.q)))
  let ct ← idealEncrypt (d.p * d.q) (-1) (if bit then choice.msg₁ else choice.msg₀)
  ProbComp.eval (adversary.guess n choice.state ct)

private theorem advantage_blumQR_ideal_le (gen : ℕ → ProbComp ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ)
    (S : ∀ d : ModulusDesc, Finset (ZMod (d.p * d.q))ˣ) [∀ d, Nonempty (S d)] (b : Bool)
    (h : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y : S d,
      ∃ s, y.val = (if b then -1 else 1) * s ^ 2) :
    Game.advantage
      ((ProbComp.eval (gen n)).bind fun d => (PMF.uniformOfFintype (S d)).bind fun y =>
        ProbComp.eval (blumQRDistinguisher adversary n (d.p * d.q, y.val.val.val)))
      ((ProbComp.eval (gen n)).bind (blumIdealBody adversary n · b)) ≤
      1 / 2 ^ (n + 1) := by
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (S d)) (blumIdealBody adversary n d b)]
  simp only [blumQRDistinguisher, blumIdealBody, rhl_inline]
  peel_binds y choice
  obtain ⟨s, hs⟩ := h d hd y
  have : Fact (1 < d.p * d.q) := ⟨d.one_lt_mul⟩
  have hw : (if choice.msg₀ ^^ choice.msg₁ then y.val.val.val else 1) =
      ((if b && (choice.msg₀ ^^ choice.msg₁) then -1 else 1) *
        (if choice.msg₀ ^^ choice.msg₁ then s else 1) ^ 2 : (ZMod (d.p * d.q))ˣ).val.val := by
    cases choice.msg₀ ^^ choice.msg₁ <;> cases b <;> simp [hs, ZMod.val_one]
  have hmsg : (if b then choice.msg₁ else choice.msg₀) =
      (choice.msg₀ ^^ (b && (choice.msg₀ ^^ choice.msg₁))) := by grind
  rw [hmsg, ← idealEncrypt_map_mulCiphertexts _ _ _ (-1), ← hw, PMF.bind_map, blumPublicKey_eq d]
  exact advantage_encrypt_idealEncrypt_le d n (-1) _ _

/-- **Quantitative IND-CPA bound for Blum-modulus Goldwasser-Micali** (with no prime bit-length
lower bound): when `gen n` draws Blum moduli, every adversary's IND-CPA advantage against
`(blumKeyGen gen, encrypt)` is at most the QR advantage of `blumQRDistinguisher adversary` relative
to `gen`, plus `2 / 2 ^ n` for capped unit rejection sampling. -/
theorem advantage_blumGame_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt adversary) n ≤
      Game.advantage
        (qrRealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n)
        (qrIdealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n) +
      2 / 2 ^ n := by
  have hgame (bit : Bool) :
      Game.advantage (ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary bit n))
        ((ProbComp.eval (gen n)).bind (blumIdealBody adversary n · bit)) ≤
        1 / 2 ^ (n + 1) := by
    simp only [Encryption.eval_game_eq_publicKeyGame, Encryption.publicKeyGame,
      Encryption.publicKeyGameOn, ↓reduceIte, blumKeyGen, blumIdealBody, rhl_inline]
    peel_binds d choice
    rw [blumPublicKey_eq d]
    exact advantage_encrypt_idealEncrypt_le d n (-1) _ _
  have hreal := advantage_blumQR_ideal_le gen adversary n
    (fun d => quadResidueSet d.p d.q) false fun _ _ y =>
      (Finset.mem_filter.mp y.property).2.imp fun s hs => by simp [hs, pow_two]
  have hideal := advantage_blumQR_ideal_le gen adversary n
    (fun d => positiveNonresidues d.p d.q) true fun d hd y =>
      (isSquare_mul_of_mem_positiveNonresidues d.p d.q d.ne_pq d.two_lt_p d.two_lt_q
        (neg_one_mem_positiveNonresidues d.p d.q (hblum d hd)) y.property).imp fun s hs => by
          simp [← hs, pow_two]
  simp only [qrRealGame, qrIdealGame, PMF.monad_bind_eq_bind]
  have hsum : (1 : ℝ≥0) / 2 ^ (n + 1) + (1 / 2 ^ (n + 1) + (1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1))) =
      2 / 2 ^ n := by
    rw [pow_succ]
    ring
  calc
    Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt adversary) n
      ≤ 1 / 2 ^ (n + 1) +
        (1 / 2 ^ (n + 1) +
          (Game.advantage
            ((ProbComp.eval (gen n)).bind fun d =>
              (PMF.uniformOfFintype (quadResidueSet d.p d.q)).bind fun y =>
                ProbComp.eval (blumQRDistinguisher adversary n (d.p * d.q, y.val.val.val)))
            ((ProbComp.eval (gen n)).bind fun d =>
              (PMF.uniformOfFintype (positiveNonresidues d.p d.q)).bind fun y =>
                ProbComp.eval (blumQRDistinguisher adversary n (d.p * d.q, y.val.val.val))) +
          (1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1)))) := by
          game_trans using [hgame false, hreal, le_rfl, hideal, hgame true]
    _ = _ := by
          rw [← hsum]
          ring

/-- **Blum-modulus IND-CPA step for Goldwasser-Micali from quadratic residuosity** (step toward
#5293, parameterized by an external Blum-modulus generator `gen : ℕ → ProbComp ModulusDesc`;
native prime-pair modulus generation remains tracked in #5293 §3). Let `gen` draw Blum moduli
`N = p * q` (`p ≡ q ≡ 3 (mod 4)`). If quadratic residuosity is hard relative to `gen`, then
Goldwasser-Micali with public nonresidue `-1` (`blumKeyGen gen`, `encrypt`) is single-bit
`Encryption.INDCPA` against uniform strict-PPT adversaries, with no separate prime bit-length
lower bound. These are the only premises; nothing is assumed about the key generator beyond its
modulus law. The reduction `blumQRDistinguisher` is certified strict PPT
(`isPPTOn_blumQRDistinguisher`), and the concrete bound is `advantage_blumGame_le_qr`.

This is the parameterized Blum-modulus `-1` variant of the Goldwasser-Micali security theorem of
[KatzLindell2020], Section 15.4.4 (Theorem 15.29; locator not verified against the source), not an
unparameterized end-to-end instantiation with native prime-pair modulus generation. The textbook
samples the public nonresidue uniformly from `QNR_N^{+1}` (see `indcpa_textbookGoldwasserMicali`);
here it is `-1`, which needs Blum moduli and makes key generation exactly the modulus draw. The
modulus sampler `gen` is an arbitrary probabilistic program: the theorem does not use its
efficiency, which `isPPTOn_blumKeyGen` transfers to key generation. -/
theorem indcpa_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (blumKeyGen gen) encrypt := by
  intro adversary hA
  have hD := hQR (blumQRDistinguisher adversary) (isPPTOn_blumQRDistinguisher hA)
  negligible using fun n => advantage_blumGame_le_qr (hblum n) adversary

/-! ### Multi-bit bitwise Goldwasser-Micali encryption and IND-CPA -/

/-- Encrypt each bit of `bits` independently with `encrypt n pk`. -/
noncomputable def encryptBits (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List (List Bool)) :=
  bits.mapM (encrypt n pk)

/-- Word-valued bitwise encryption for `Encryption.gameOn`: frame `encryptBits` via
`encList encBits` (definitionally `Encryption.bitwiseEncrypt encrypt`). -/
noncomputable def encryptWord (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List Bool) :=
  encList encBits <$> encryptBits n pk bits

/-- Decrypt a list of Goldwasser-Micali bit ciphertexts, validating `sk` and every bit ciphertext
and failing closed to `none` on any invalid input. -/
def decryptBits (sk : List Bool) (cts : List (List Bool)) : Option (List Bool) :=
  if validSecretKey sk then cts.mapM (decrypt sk) else none

/-- Word-valued bitwise decryption (`Encryption.bitwiseDecryptOpt validSecretKey decrypt`):
check `validSecretKey sk` and canonical `encList encBits` framing, then decrypt each bit
ciphertext via `List.mapM (decrypt sk)`, returning `none` if framing, secret key, or any bit
ciphertext is invalid. -/
def decryptWord (sk ct : List Bool) : Option (List Bool) :=
  Encryption.bitwiseDecryptOpt validSecretKey decrypt sk ct

/-- Componentwise homomorphic XOR of two ciphertext lists. -/
def xorCiphertexts (pk : List Bool) (cts₁ cts₂ : List (List Bool)) : List (List Bool) :=
  List.zipWith (mulCiphertexts pk) cts₁ cts₂

/-- `encryptWord` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encryptWord :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, bits⟩ => encryptWord n pk bits) :=
  Encryption.isPPTOn_bitwiseEncrypt isPPTOn_encrypt

/-- `encryptBits` is uniformly strict PPT. -/
theorem isPPTOn_encryptBits :
    IsPPTOn (encKeyedInput encBits) (encList encBits)
      (fun ⟨n, pk, bits⟩ => encryptBits n pk bits) :=
  isPPTOn_iff_encoded.mpr isPPTOn_encryptWord

/-- `decryptWord sk` on a canonically framed list of bit ciphertexts evaluates
`decryptBits sk cts`. -/
@[simp, scoped grind =]
theorem decryptWord_encList (sk : List Bool) (cts : List (List Bool)) :
    decryptWord sk (encList encBits cts) = decryptBits sk cts :=
  Encryption.bitwiseDecryptOpt_encList validSecretKey decrypt sk cts

/-- `decryptWord` is computable in polynomial time under `encSilentOption encBits`. -/
theorem computableInPolyTime_decryptWord :
    ComputableInPolyTime (fun ⟨sk, ct⟩ => decryptWord sk ct)
      (encProd encBits encBits) (encSilentOption encBits) :=
  Encryption.computableInPolyTime_bitwiseDecryptOpt
    computableInPolyTime_validSecretKey computableInPolyTime_decrypt

private theorem decryptBits_encryptBits_of_correct {n : ℕ} {pk sk : List Bool}
    (hcorrect : ∀ b ct, ct ∈ (ProbComp.eval (encrypt n pk b)).support → decrypt sk ct = some b)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n pk bits)).support) :
    decryptBits sk cts = some bits := by
  have hsk : validSecretKey sk = true := by
    obtain ⟨ct₀, hct₀⟩ := PMF.support_nonempty (ProbComp.eval (encrypt n pk false))
    by_contra hfalse
    have hnone : decrypt sk ct₀ = none :=
      (decrypt_eq_none_iff sk ct₀).mpr (Or.inl (Bool.eq_false_iff.mpr hfalse))
    exact Option.some_ne_none _ ((hcorrect false ct₀ hct₀).symm.trans hnone)
  rw [encryptBits, ProbComp.mem_support_mapM_iff] at hcts
  rw [decryptBits, ite_eq_left hsk]
  induction hcts with
  | nil => rfl
  | cons hhead _ ih =>
    simp only [List.mapM_cons, hcorrect _ _ hhead, ih]
    rfl

/-- Perfect word-level correctness for the key pair `(⟨N, z⟩, ⟨p, q⟩)` of a valid `KeyDesc`. -/
theorem KeyDesc.decryptWord_encryptWord (k : KeyDesc) {n : ℕ} (bits : List Bool) {ct : List Bool}
    (hct : ct ∈
      (ProbComp.eval (encryptWord n (encProd encNat encNat (k.modulus, k.z)) bits)).support) :
    decryptWord (encProd encNat encNat (k.p, k.q)) ct = some bits := by
  supp_cases hct [encryptWord] with ⟨cts, hcts, rfl⟩
  rw [decryptWord_encList]
  exact decryptBits_encryptBits_of_correct (fun b _ h => k.decrypt_encrypt b h) bits hcts

/-- Perfect correctness of bitwise Goldwasser-Micali encryption on ciphertext lists. -/
theorem decryptBits_encryptBits {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n keys.1 bits)).support) :
    decryptBits keys.2 cts = some bits := by
  obtain ⟨k, rfl⟩ := exists_of_mem_support_keyGen hkeys
  exact decryptBits_encryptBits_of_correct (fun b _ h => k.decrypt_encrypt b h) bits hcts

/-- Componentwise XOR homomorphism of `xorCiphertexts` on supported `encryptBits` ciphertext lists:
decrypting `xorCiphertexts keys.1 cts₁ cts₂` recovers `some (List.zipWith Bool.xor bits₁ bits₂)`. -/
theorem decryptBits_xorCiphertexts {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    {bits₁ bits₂ : List Bool} {cts₁ cts₂ : List (List Bool)}
    (hcts₁ : cts₁ ∈ (ProbComp.eval (encryptBits n keys.1 bits₁)).support)
    (hcts₂ : cts₂ ∈ (ProbComp.eval (encryptBits n keys.1 bits₂)).support) :
    decryptBits keys.2 (xorCiphertexts keys.1 cts₁ cts₂) =
      some (List.zipWith Bool.xor bits₁ bits₂) := by
  obtain ⟨k, hkeq⟩ := exists_of_mem_support_keyGen hkeys
  have hsk : validSecretKey keys.2 = true := by
    rw [(Prod.ext_iff.mp hkeq).2]
    exact validSecretKey_modulusDesc k.toModulusDesc
  rw [encryptBits, ProbComp.mem_support_mapM_iff] at hcts₁ hcts₂
  rw [decryptBits, ite_eq_left hsk, xorCiphertexts]
  induction hcts₁ generalizing bits₂ cts₂ with
  | nil => simp
  | cons hhead₁ _ ih =>
    cases hcts₂ with
    | nil => simp
    | cons hhead₂ htail₂ =>
      simp only [List.zipWith_cons_cons, List.mapM_cons, decrypt_mulCiphertexts hkeys hhead₁ hhead₂,
        ih htail₂]
      rfl

/-- Perfect correctness of word-valued bitwise Goldwasser-Micali encryption (`encryptWord` /
`decryptWord`). -/
theorem decryptWord_encryptWord {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n keys.1 bits)).support) :
    decryptWord keys.2 ct = some bits := by
  obtain ⟨k, rfl⟩ := exists_of_mem_support_keyGen hkeys
  exact k.decryptWord_encryptWord bits hct

/-- Perfect correctness of Blum-modulus bitwise Goldwasser-Micali encryption on ciphertext lists. -/
theorem decryptBits_encryptBits_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n keys.1 bits)).support) :
    decryptBits keys.2 cts = some bits := by
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact decryptBits_encryptBits_of_correct
    (fun b _ h => (KeyDesc.ofBlum d (hblum d hd)).decrypt_encrypt b
      (by simpa only [blumPublicKey, KeyDesc.ofBlum, KeyDesc.modulus] using h)) bits hcts

/-- Blum-modulus word-level round-trip correctness step (`blumKeyGen gen`, `encryptWord`,
`decryptWord`) whenever `gen n` draws Blum moduli. -/
theorem decryptWord_encryptWord_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n keys.1 bits)).support) :
    decryptWord keys.2 ct = some bits := by
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact (KeyDesc.ofBlum d (hblum d hd)).decryptWord_encryptWord bits
    (by simpa only [blumPublicKey, KeyDesc.ofBlum, KeyDesc.modulus] using hct)

/-- Encoded bit length of `blumPublicKey (p * q)` in terms of an upper bound `B` on `p.size` and
`q.size`. -/
theorem length_blumPublicKey_le {p q B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) :
    (blumPublicKey (p * q)).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) :=
    (Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq (by rw [two_mul, pow_add])
  have hsizeN : (p * q).bits.length ≤ 2 * B := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeSub : (p * q - 1).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hmul)
  simp only [blumPublicKey, encProd_apply, List.length_append, length_delimit, encNat_apply]; omega

/-- Length-bounded bitwise `Encryption.INDCPAOn` for `(blumKeyGen gen, encryptWord)` for any unary
polynomial-time length cap `maxLen`, from `QuadraticResiduosityHard` on Blum moduli without any
prime-size bounds. -/
theorem indcpaOn_validBoundedWords_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (blumKeyGen gen) encryptWord :=
  (indcpa_blumGoldwasserMicali hblum hQR).indcpaOn_bitwiseEncrypt
    (Encryption.computableInPolyTime_validBoundedWords hmax)
    isPPTOn_encrypt hmax fun _ _ _ _ _ hv => by
      simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] using hv

/-- Blum-modulus multi-bit IND-CPA step toward #5293 (after [KatzLindell2020], Section 15.4.4 and
Exercise 15.12, locator not verified; not the textbook `QNR_N^{+1}` key-generator endpoint). Let
`gen` draw Blum moduli `N = p * q` (`p ≡ q ≡ 3 (mod 4)`) whose prime factors have bit-length at
most `sizeBound n` for a polynomially bounded function `sizeBound` (for example `fun n => n + c`,
or the length cap of any uniform strict-PPT modulus sampler `gen`, with no separate prime
bit-length lower bound). If quadratic residuosity is hard relative to `gen`, then bitwise
Goldwasser-Micali encryption with public nonresidue `-1` (`blumKeyGen gen`, `encryptWord`)
satisfies `Encryption.WordINDCPA` against all uniform strict-PPT word adversaries.

This combines `indcpa_blumGoldwasserMicali` with the certified single-bit-to-multi-bit hybrid
reduction step `Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le`
(`Encryption.bitwiseToSingle`, `Encryption.isPPT_bitwiseToSingle`). The upper bound `hupper`
keeps public keys polynomially long in `n` (`length_blumPublicKey_le`), bounding the length of any
strict-PPT adversary's challenge words; `sizeBound` and `gen` need not be computable. -/
theorem wordINDCPA_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (blumKeyGen gen) encryptWord := by
  refine (indcpa_blumGoldwasserMicali hblum
    hQR).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    (by fun_prop : PolynomiallyBounded (fun n => 6 * sizeBound n + 1)) (fun n keys hkeys => ?_)
    isPPTOn_encrypt
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact length_blumPublicKey_le (hupper n d hd).1 (hupper n d hd).2

/-- Ideal bitwise encryption law on a bit list `bits`. -/
noncomputable def idealEncryptBits (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (bits : List Bool) :
    PMF (List (List Bool)) :=
  bits.mapM (idealEncrypt N z)

/-- When `IsSquare y`, `idealEncryptBits N y` agrees on any two equal-length bit lists. -/
theorem idealEncryptBits_eq_of_isSquare_of_length_eq (N : ℕ) [NeZero N] {y : (ZMod N)ˣ}
    (hy : IsSquare y) {m₀ m₁ : List Bool} (hlen : m₀.length = m₁.length) :
    idealEncryptBits N y m₀ = idealEncryptBits N y m₁ := by
  induction m₀ generalizing m₁ with
  | nil => cases m₁ <;> simp_all
  | cons b₀ bs₀ ih =>
    cases m₁ with
    | nil => simp at hlen
    | cons b₁ bs₁ =>
      simp only [idealEncryptBits, List.mapM_cons, rhl_inline, idealEncrypt_of_isSquare N hy,
        show bs₀.mapM (idealEncrypt N y) = bs₁.mapM (idealEncrypt N y) from ih (Nat.succ.inj hlen)]

/-- Statistical distance between `encryptBits` and `idealEncryptBits` is at most
`bits.length / 2 ^ (n + 1)` for every `d : ModulusDesc` (no prime bit-length lower bound). -/
theorem advantage_encryptBits_idealEncryptBits_le (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (bits : List Bool) (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (encryptBits n
        (encProd encNat encNat (d.p * d.q, y.val.val)) bits)).bind k)
      ((idealEncryptBits (d.p * d.q) y bits).bind k) ≤
      (bits.length : ℝ≥0) / 2 ^ (n + 1) := by
  induction bits generalizing k with
  | nil => simp [encryptBits, idealEncryptBits, rhl_inline]
  | cons b bs ih =>
    simp only [encryptBits, idealEncryptBits, List.mapM_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_div, rhl_inline]
    refine (Game.advantage_triangle _ _ _).trans
      ((add_le_add (advantage_encrypt_idealEncrypt_le d n y b _) ?_).trans_eq (add_comm ..))
    peel_binds ct
    exact ih fun cts => k (ct :: cts)

/-- Chosen-message experiment for `encryptWord` under a given public-key `PMF` law and
`Encryption.validBoundedWords maxLen`. -/
noncomputable abbrev publicKeyWordGame (maxLen : ℕ → ℕ) (keys : PMF (List Bool))
    (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) : Game :=
  Encryption.publicKeyGameOn (validBoundedWords maxLen) keys encryptWord adversary bit n

/-- **Multi-bit QR reduction distinguisher** via Goldwasser-Micali lossy public keys: the
public-key replacement distinguisher for `encryptWord` and `validBoundedWords maxLen`. -/
noncomputable def qrWordDistinguisher (maxLen : ℕ → ℕ) (adversary : Encryption.WordAdversary)
    (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool :=
  Encryption.keyDistinguisherOn (validBoundedWords maxLen) encryptWord adversary n
    (encProd encNat encNat input)

/-- `qrWordDistinguisher maxLen adversary` is uniformly strict PPT whenever `maxLen` is unary
polynomial-time computable and `adversary` is strict PPT. -/
theorem isPPTOn_qrWordDistinguisher {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adversary : Encryption.WordAdversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => qrWordDistinguisher maxLen adversary input.1 input.2) := by
  have hD := (Encryption.isPPT_keyDistinguisherOn (computableInPolyTime_validBoundedWords hmax)
    isPPTOn_encryptWord hA).on
  realize_ppt [qrWordDistinguisher]

/-- Ideal-key-law step toward `wordINDCPA_textbookGoldwasserMicali` and #5293 (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified; not the cited result):
when public keys are drawn from `qrIdealEnsemble setup n` rather than a key-generation algorithm,
chosen-plaintext advantage against `encryptWord` on equal-length words of length at most `maxLen n`
is at most twice `qrWordDistinguisher maxLen adversary`'s QR advantage (independent of `maxLen n`)
plus `(maxLen n) / 2 ^ n` (with no prime bit-length lower bound). -/
theorem advantage_idealPublicKeyWordGame_le_qr (maxLen : ℕ → ℕ) {setup : ℕ → PMF ModulusDesc}
    {n : ℕ} (adversary : Encryption.WordAdversary) :
    Game.advantage
      (publicKeyWordGame maxLen (qrIdealEnsemble setup n) adversary false n)
      (publicKeyWordGame maxLen (qrIdealEnsemble setup n) adversary true n) ≤
      2 * Game.advantage (qrRealGame setup (qrWordDistinguisher maxLen adversary) n)
        (qrIdealGame setup (qrWordDistinguisher maxLen adversary) n) +
      (maxLen n : ℝ≥0) / 2 ^ n := by
  have hrep := Encryption.advantage_publicKeyGameOn_le (validBoundedWords maxLen)
    (qrIdealEnsemble setup n) (qrRealEnsemble setup n) encryptWord adversary n
  rw [distinguishingGame_qrIdealEnsemble, distinguishingGame_qrRealEnsemble,
    Game.advantage_comm (qrIdealGame _ _ n)] at hrep
  have hreal :
      Game.advantage
        (Encryption.publicKeyGameOn (validBoundedWords maxLen)
          (qrRealEnsemble setup n) encryptWord adversary false n)
        (Encryption.publicKeyGameOn (validBoundedWords maxLen)
          (qrRealEnsemble setup n) encryptWord adversary true n) ≤
        (maxLen n : ℝ≥0) / 2 ^ n := by
    refine (advantage_publicKeyGameOn_qrRealEnsemble_le
      (validBoundedWords maxLen) setup encryptWord
      (fun d y m => (idealEncryptBits (d.p * d.q) y m).map (encList encBits)) adversary n
      ((maxLen n : ℝ≥0) / 2 ^ (n + 1))
      (fun d y _ m₀ m₁ hv => by
        simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq] at hv
        simp only [idealEncryptBits_eq_of_isSquare_of_length_eq (d.p * d.q)
          (Finset.mem_filter.mp y.property).2 hv.1])
      fun bit => ?_).trans_eq <| by
      rw [pow_succ]
      ring
    simp only [Encryption.publicKeyGameOn, qrRealEnsemble, encryptWord, rhl_inline]
    peel_binds d y choice
    split
    · rename_i hv
      simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      have hlen : ((if bit then choice.msg₁ else choice.msg₀).length : ℝ≥0) ≤ maxLen n :=
        Nat.cast_le.mpr (by grind)
      exact (advantage_encryptBits_idealEncryptBits_le d n y.val _ _).trans
        (div_le_div_of_nonneg_right hlen zero_le)
    · simp only [Game.advantage_self, zero_le]
  exact hrep.trans (add_le_add le_rfl hreal)

/-! ### Necessity of `J_N(z) = +1`: polynomial-time Jacobi-symbol attack on `jacobiNegSet` -/

/-- Chosen-message adversary exploiting a public parameter `z` with Jacobi symbol `-1`:
challenge on `(false, true)`, save `undelimit pk`, and test `jacobiSym (ofBits ct) N = -1`. -/
def jacobiAttackAdversary : Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := undelimit pk }
  guess _ state ct := pure (decide (jacobiSym (ofBits ct : ℤ) (ofBits state) = -1))

/-- `jacobiAttackAdversary` is a certified uniform strict-PPT `Encryption.Adversary`. -/
theorem jacobiAttackAdversary_isPPT : jacobiAttackAdversary.IsPPT where
  choose := by realize_ppt [jacobiAttackAdversary]
  guess := by realize_ppt [jacobiAttackAdversary]

/-- **Necessity of `z ∈ QNR_N^{+1}`** ([KatzLindell2020], Section 15.4.4): if `z ∈ jacobiNegSet p q`
(`J_N(z) = -1`), `jacobiAttackAdversary` distinguishes `encrypt` of `false` from `true` with exact
IND-CPA advantage `1` at every `n` without factoring `N`. -/
theorem advantage_jacobiAttackAdversary_eq_one (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (n : ℕ) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    Game.advantage
      (Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary false n)
      (Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary true n) = 1 := by
  intro pk
  simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  have hgame (bit : Bool) :
      Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n =
        PMF.pure bit := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
      jacobiAttackAdversary, pk, rhl_inline]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    rw [show (if bit = true then true else false) = bit by cases bit <;> rfl] at hct
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl
      (validPublicKey_unit_val d.one_lt_mul z) hct
    congr 1
    simp only [undelimit_encProd, ofBits_encNat]
    rw [ciphertext, powMod_of_ne_zero (NeZero.ne _)]
    push_cast
    rw [← Nat.cast_mul d.p d.q, ← jacobiSym.mod_left, jacobiSym.mul_left, ← jacobiSym.mod_left,
      jacobiSym.sq_one' ((Int.gcd_natCast_natCast _ _).trans hr), mul_one]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, jacobiSym.one_left]
      decide
    · simp only [↓reduceIte, ← jacobiSymbol_eq_jacobiSym, hz, decide_true]
  rw [hgame false, hgame true]
  exact NNReal.coe_injective (by simp [Game.succProbability])

end Cslib.Crypto.GoldwasserMicali
