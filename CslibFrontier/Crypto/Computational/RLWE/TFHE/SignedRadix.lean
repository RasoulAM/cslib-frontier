/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.OfDigits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two's-Complement Signed Radix-`B` Arithmetic for TFHE

Extends `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArith.lean` with computable
two's-complement signed `k`-limb radix-`B` arithmetic for even bases `2 ≤ B` over
`LWECiphertext n q` using `fullDomainPBS` (background: [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013]):

1. **Two's-complement interpretation (`signedOfDigits`)**: interprets `a : Fin k → ℕ` in
   `[-(B ^ k / 2), B ^ k / 2)` as `u` if `2 * u < B ^ k` and `u - B ^ k` otherwise, where
   `u = Nat.ofDigits B (List.ofFn a)`, proving the range bound (`signedOfDigits_bounds`), the
   MSB sign-bit characterization `signedOfDigits B a < 0 ↔ B / 2 ≤ a (Fin.last m)`
   (`signedOfDigits_lt_zero_iff`), and the `Int.ModEq` congruence modulo `B ^ k`
   (`signedOfDigits_modEq_ofDigits`).
2. **Sign-bit extraction and negation (`tfheSignedSignBit`, `tfheSignedSignBit_correct`,
   `tfheSignedNeg`, `tfheSignedNeg_correct`)**: extracts the sign bit of the MSB limb via one
   `fullDomainPBS`, and negates via `tfheRadixSub` from zero under a `k`-independent flat-bucket
   margin on `B_in + B_fd`, proving exact negation above `-(B ^ k / 2)` and self-negation at
   `-(B ^ k / 2)`.
3. **Signed addition and subtraction with exact overflow (`tfheSignedAdd`,
   `tfheSignedAdd_correct`, `tfheSignedAdd_decode_correct`, `tfheSignedSub`,
   `tfheSignedSub_correct`)**: computes limbs via `tfheRadixAdd` / `tfheRadixSub` and derives the
   signed overflow indicator `ovf ∈ {0, 1}` from the extracted sign bits of both operands and the
   result (valid for all even `2 ≤ B`, including `B = 2`), under a single `k`-independent
   flat-bucket margin on `B_fd + max (2 * B_in) B_fd`.
4. **Signed comparison and sign extension (`ofDigits_flipMsb`, `tfheSignedLt`,
   `tfheSignedLt_correct`,
   `tfheSignedLt_decode_correct`, `tfheSignedExtend`, `tfheSignedExtend_correct`)**: compares by
   shifting only the MSB limb by `B / 2 (mod B)` and delegating to `tfheRadixLt` (with input noise
   `max B_in B_fd`), and sign-extends `k → k'` (requiring `k ≤ k'`) by appending a single refreshed
   `0` / `B - 1` fill limb computed from the MSB (requiring PBS hypotheses only when `k ≠ 0` and
   `k < k'`).

## Scope

* All definitions are computable; intermediate sums and `fullDomainPBS` outputs are materialized via
  `materializeLWECt`, and multi-limb outputs are stored in `Vector (LWECiphertext n q) _` via
  `Vector.ofFn` so repeated limb indexing does not recompute ciphertexts.
* Noise bounds are deterministic worst-case bounds via `fullDomainPBSNoiseBound` and are
  independent of the limb width `k` (and `k'`).
* The empty width `k = 0` is guarded via `k ≠ 0 →` on `2 ∣ B`, `B ∣ d`, `ValidFDPBSKeys`, and
  flat-bucket margins (the `ZMod.modulusSwitch (2 * B)` decoding budget is derived from the
  flat-bucket margin alone via `budget_of_flat_margin` rather than assumed separately; `1 ≤ B` is
  derived from `a 0 < B` for `k ≠ 0` and guarded on `k = 0` only where a noiseless `lweConst`
  limb must satisfy `EncryptsLimb`). At `k = 0`, `signedOfDigits` is `0`, `ovf = 0`, and the
  half-open range `[-(B ^ 0 / 2), B ^ 0 / 2) = [0, 0)` is empty, so the overflow iff in
  `tfheSignedAdd` and `tfheSignedSub` is guarded by `k ≠ 0 →`, with `k = 0 → ovf = 0` stated
  separately. Thin decoding corollaries `tfheSignedAdd_decode_correct` and
  `tfheSignedLt_decode_correct` are also provided alongside the `EncryptsLimb` theorems.
* Signed multiplication, equality/select multiplexers, probabilistic noise bounds, and
  computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.signedOfDigits`: two's-complement `ℤ` interpretation of radix-`B` limbs.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBit`, `Cslib.Crypto.RLWE.TFHE.tfheSignedNeg`: homomorphic
  MSB sign-bit extraction and two's-complement negation.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedAdd`, `Cslib.Crypto.RLWE.TFHE.tfheSignedSub`: homomorphic
  signed addition and subtraction returning limbs paired with an exact overflow indicator.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedLt`, `Cslib.Crypto.RLWE.TFHE.tfheSignedExtend`: homomorphic
  signed `<` comparison and sign extension `k → k'` (for `k ≤ k'`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.signedOfDigits_bounds`,
  `Cslib.Crypto.RLWE.TFHE.signedOfDigits_lt_zero_iff`,
  `Cslib.Crypto.RLWE.TFHE.signedOfDigits_modEq_ofDigits`: range, MSB sign-bit equivalence, and
  modular congruence for `signedOfDigits`.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedSignBit_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheSignedNeg_correct`: sign-bit extraction and two's-complement negation
  correctness (including `-(B ^ k / 2)` self-negation).
* `Cslib.Crypto.RLWE.TFHE.tfheSignedAdd_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheSignedSub_correct`: signed addition/subtraction and overflow
  correctness under a `k`-independent noise margin.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedLt_correct`: signed strict comparison correctness.
* `Cslib.Crypto.RLWE.TFHE.tfheSignedExtend_correct`: exact value preservation under sign extension.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3--33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75--92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Two's-Complement Radix Representation -/

/-- Two's-complement signed interpretation of `k` little-endian radix-`B` digits `a : Fin k → ℕ`:
returns `u` if `2 * u < B ^ k` and `u - B ^ k` otherwise, where `u = Nat.ofDigits B (List.ofFn a)`.
-/
@[expose] def signedOfDigits (B : ℕ) {k : ℕ} (a : Fin k → ℕ) : ℤ :=
  let u := Nat.ofDigits B (List.ofFn a)
  if 2 * u < B ^ k then (u : ℤ) else (u : ℤ) - (B ^ k : ℤ)

private theorem two_mul_half_pow {B k : ℕ} (hk : 1 ≤ k) (hEven : 2 ∣ B) :
    2 * ((B ^ k : ℤ) / 2) = (B ^ k : ℤ) := by
  have h := Nat.mul_div_cancel' (dvd_pow hEven (by omega : k ≠ 0))
  have hZ : 2 * ((B ^ k / 2 : ℕ) : ℤ) = (B ^ k : ℤ) := by exact_mod_cast h
  omega

private theorem pow_succ_half {B m : ℕ} (hEven : 2 ∣ B) :
    B ^ (m + 1) = 2 * (B / 2 * B ^ m) := by
  calc B ^ (m + 1) = B * B ^ m := pow_succ' B m
    _ = 2 * (B / 2) * B ^ m := by rw [Nat.mul_div_cancel' hEven]
    _ = 2 * (B / 2 * B ^ m) := mul_assoc _ _ _

/-- Range of `signedOfDigits` for `1 ≤ k`, even `B`, and digits `a i < B`:
`-(B ^ k / 2) ≤ signedOfDigits B a < B ^ k / 2`. -/
theorem signedOfDigits_bounds {B k : ℕ} (hk : 1 ≤ k) (hEven : 2 ∣ B) (a : Fin k → ℕ)
    (ha : ∀ i, a i < B) :
    -((B ^ k : ℤ) / 2) ≤ signedOfDigits B a ∧ signedOfDigits B a < (B ^ k : ℤ) / 2 := by
  have hu : ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) < (B ^ k : ℤ) := by
    exact_mod_cast Nat.ofDigits_ofFn_lt a ha
  have h2 := two_mul_half_pow hk hEven
  unfold signedOfDigits
  dsimp only
  split_ifs with h
  · have h' : 2 * ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) < (B ^ k : ℤ) := by exact_mod_cast h
    omega
  · have h' : (B ^ k : ℤ) ≤ 2 * ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) := by
      exact_mod_cast not_lt.mp h
    omega

/-- For `k = m + 1` and even `B`, `signedOfDigits B a` is negative iff the MSB limb satisfies
`B / 2 ≤ a (Fin.last m)`. -/
theorem signedOfDigits_lt_zero_iff {B m : ℕ} (hEven : 2 ∣ B) (a : Fin (m + 1) → ℕ)
    (ha : ∀ i, a i < B) :
    signedOfDigits B a < 0 ↔ B / 2 ≤ a (Fin.last m) := by
  have hu_lt : Nat.ofDigits B (List.ofFn a) < B ^ (m + 1) := Nat.ofDigits_ofFn_lt a ha
  have hu_ltZ : ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) < (B ^ (m + 1) : ℤ) := by
    exact_mod_cast hu_lt
  have hlo : Nat.ofDigits B (List.ofFn (Fin.init a)) < B ^ m :=
    Nat.ofDigits_ofFn_lt _ fun i => ha i.castSucc
  have hsp := Cslib.ForMathlib.Nat.ofDigits_ofFn_split_last B a
  have hpow := pow_succ_half (m := m) hEven
  unfold signedOfDigits
  dsimp only
  by_cases hge : B / 2 ≤ a (Fin.last m)
  · have hmul := Nat.mul_le_mul_right (B ^ m) hge
    simp only [show ¬ 2 * Nat.ofDigits B (List.ofFn a) < B ^ (m + 1) by omega, ↓reduceIte, hge,
      iff_true]
    omega
  · have hmul := Nat.mul_le_mul_right (B ^ m) (by omega : a (Fin.last m) + 1 ≤ B / 2)
    rw [add_mul, one_mul] at hmul
    simp only [show 2 * Nat.ofDigits B (List.ofFn a) < B ^ (m + 1) by omega, ↓reduceIte, hge,
      iff_false]
    omega

/-- `signedOfDigits B a` is congruent modulo `B ^ k` to `Nat.ofDigits B (List.ofFn a)`. -/
theorem signedOfDigits_modEq_ofDigits (B : ℕ) {k : ℕ} (a : Fin k → ℕ) :
    signedOfDigits B a ≡ ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) [ZMOD (B ^ k : ℤ)] := by
  unfold signedOfDigits
  dsimp only
  split_ifs
  · exact Int.ModEq.refl _
  · exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

private theorem signedOfDigits_eq_of_modEq {B k : ℕ} {a : Fin k → ℕ} {z : ℤ} (hk : 1 ≤ k)
    (hEven : 2 ∣ B) (ha : ∀ i, a i < B)
    (hmod : signedOfDigits B a ≡ z [ZMOD (B ^ k : ℤ)])
    (hz_lo : -((B ^ k : ℤ) / 2) ≤ z) (hz_hi : z < (B ^ k : ℤ) / 2) :
    signedOfDigits B a = z := by
  have hb := signedOfDigits_bounds hk hEven a ha
  have h2 := two_mul_half_pow hk hEven
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc
  omega

private theorem encryptsLimb_ofFn_get {n q k t B : ℕ} {s : Fin n → Bool}
    {f : Fin k → LWECiphertext n q} {v : ℕ} {i : Fin k}
    (h : EncryptsLimb t s B (f i) v) : EncryptsLimb t s B ((Vector.ofFn f).get i) v := by
  rw [show (Vector.ofFn f).get i = f i from Vector.getElem_ofFn i.isLt]
  exact h

private theorem encryptsLimb_matFDPBS {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    {B B_sum B_m b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf v : ℕ}
    {s_in : Fin n → Bool} {cbk : CircuitBootKey n d q ℓ_br ℓ_pf}
    {ksk : LWEKeySwitchKey d n q ℓ_ks} {ct : LWECiphertext n q} {g : ℕ → ℕ}
    (hBd : B ∣ d)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hsum : B_sum ≤ B_m)
    (hfm : 2 * (2 * d * B_m + (2 * B - 1) * (d / B) * (q % (2 * B))) +
      q * (1 + BitString.weight s_in) < q * (d / B))
    (hct : EncryptsLimb (2 * B) s_in B_sum ct v) (hgv : g v < 2 * B) :
    EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * B) d q g) ct)) (g v) := by
  rw [materializeLWECt_eq]
  exact encryptsLimb_fullDomainPBS B B_sum b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
    cbk ksk hkeys (flatMargin_mono hsum hfm) g ct v hct hgv

/-! ### 2. Sign-Bit Extraction and Two's-Complement Negation -/

/-- Homomorphic sign-bit extraction for a `k`-limb two's-complement radix-`B` integer: returns
noiseless `0` at `k = 0`, and evaluates `u ↦ if B / 2 ≤ u then 1 else 0` on the MSB limb via
`fullDomainPBS` when `k = m + 1`. -/
@[expose] def tfheSignedSignBit {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → LWECiphertext n q
  | 0, _ => lweConst (2 * B) q 0
  | m + 1, A =>
    materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if B / 2 ≤ u then 1 else 0) (A (Fin.last m)))

/-- Correctness of `tfheSignedSignBit`: encrypts `if signedOfDigits B a < 0 then 1 else 0` with
noise `≤ if k = 0 then 0 else B_fd`, guarding PBS hypotheses on `k ≠ 0 →`. -/
theorem tfheSignedSignBit_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : k = 0 → 1 ≤ B) (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * B_in + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i)) :
    EncryptsLimb (2 * B) s_in
      (if k = 0 then 0 else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
        b_pf ℓ_pf B_pf b_out ℓ_out)
      (tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A)
      (if signedOfDigits B a < 0 then 1 else 0) := by
  cases k with
  | zero =>
    have := hB rfl
    have h0 : ¬ signedOfDigits B a < 0 := by simp [signedOfDigits]
    simpa only [tfheSignedSignBit, h0, ↓reduceIte] using encryptsLimb_lweConst s_in (by omega)
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have := ha_lt 0
    simp only [hne, ↓reduceIte, signedOfDigits_lt_zero_iff (hEven hne) a ha_lt]
    exact encryptsLimb_matFDPBS (hBd hne) (hkeys hne) le_rfl (hflat_margin hne)
      (hA (Fin.last m)) (by split_ifs <;> omega)

/-- Homomorphic two's-complement negation of a `k`-limb radix-`B` integer, delegating to
`tfheRadixSub` from `0`. -/
@[expose] def tfheSignedNeg {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (A : Fin k → LWECiphertext n q) :
    Vector (LWECiphertext n q) k :=
  Vector.ofFn (tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk
    (fun _ => lweConst (2 * B) q 0) A).1

/-- Correctness of `tfheSignedNeg`: under a `k`-independent flat-bucket margin on `B_in + B_fd`,
yields limbs `neg i < B` with noise `≤ B_fd` satisfying
`signedOfDigits B neg ≡ -signedOfDigits B a [ZMOD B ^ k]`, exact equality `-signedOfDigits B a`
above `-(B ^ k / 2)`, and self-negation at `-(B ^ k / 2)`. -/
theorem tfheSignedNeg_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      2 * (2 * d * (B_in + fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ neg : Fin k → ℕ, (∀ i, neg i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd
        ((tfheSignedNeg B b_br b_ks b_pf b_out ℓ_out cbk ksk A).get i) (neg i)) ∧
      signedOfDigits B neg ≡ -signedOfDigits B a [ZMOD (B ^ k : ℤ)] ∧
      (-((B ^ k : ℤ) / 2) < signedOfDigits B a → signedOfDigits B neg = -signedOfDigits B a) ∧
      (signedOfDigits B a = -((B ^ k : ℤ) / 2) → signedOfDigits B neg = -((B ^ k : ℤ) / 2)) := by
  cases k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [signedOfDigits],
      fun h => by simp [signedOfDigits] at h, fun _ => by simp [signedOfDigits]⟩
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hEv := hEven hne
    have := ha_lt 0
    obtain ⟨neg, cout, hneg_lt, _, hneg_enc, _, hrel, _, _⟩ :=
      tfheRadixSub_correct_asym B 0 B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (by omega)
        hBd s_in cbk ksk hkeys (fun hk => by simpa only [Nat.zero_add] using hflat_margin hk)
        (fun _ => lweConst (2 * B) q 0) A (fun _ => 0) a (fun _ => by omega) ha_lt
        (fun _ => encryptsLimb_lweConst s_in (by omega)) hA
    have hz : Nat.ofDigits B (List.ofFn fun _ : Fin (m + 1) => 0) = 0 := by
      rw [Nat.ofDigits_ofFn_eq_sum]
      simp
    have hmod_u : ((Nat.ofDigits B (List.ofFn neg) : ℕ) : ℤ) ≡
        -((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) [ZMOD (B ^ (m + 1) : ℤ)] := by
      rw [hz, zero_add] at hrel
      have hr : ((Nat.ofDigits B (List.ofFn neg) : ℕ) : ℤ) + (cout : ℤ) * (B ^ (m + 1) : ℤ) +
          ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) = (B ^ (m + 1) : ℤ) := by exact_mod_cast hrel
      exact Int.modEq_iff_dvd.mpr ⟨(cout : ℤ) - 1, by linarith⟩
    have hmod := ((signedOfDigits_modEq_ofDigits B neg).trans hmod_u).trans
      (signedOfDigits_modEq_ofDigits B a).symm.neg
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    refine ⟨neg, hneg_lt, fun i => encryptsLimb_ofFn_get (hneg_enc i),
      hmod, fun hgt => ?_, fun hmin => ?_⟩
    · have ha_bd := signedOfDigits_bounds hm1 hEv a ha_lt
      exact signedOfDigits_eq_of_modEq hm1 hEv hneg_lt hmod (by omega) (by omega)
    · have h2 := two_mul_half_pow hm1 hEv
      have hposZ : (1 : ℤ) ≤ (B ^ (m + 1) : ℤ) := by
        exact_mod_cast Nat.one_le_pow (m + 1) B (by omega)
      rw [hmin, neg_neg] at hmod
      exact signedOfDigits_eq_of_modEq hm1 hEv hneg_lt
        (hmod.trans (Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩)) le_rfl (by omega)

/-! ### 3. Signed Addition and Subtraction with Exact Overflow Detection -/

private theorem encryptsLimb_ovfCombine {n d q ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    {B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ}
    (hEven : 2 ∣ B) (hBd : B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hfm : 2 * (2 * d * (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
          b_pf ℓ_pf B_pf b_out ℓ_out + max (2 * B_in)
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct O_ct : Fin (m + 1) → LWECiphertext n q) (a b o : Fin (m + 1) → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (ho_lt : ∀ i, o i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i))
    (hO : ∀ i, EncryptsLimb (2 * B) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (O_ct i) (o i))
    (gAB : ℕ → ℕ) (hgAB : ∀ u, u ≤ 2 → gAB u < 2) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let sa := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    let sb := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk B_ct
    let so := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk O_ct
    let c1 := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q gAB) (materializeLWECt (sa + sb)))
    let c2 := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0) (materializeLWECt (sa + so)))
    let ovf := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 2 then 1 else 0) (materializeLWECt (c1 + c2)))
    let ba := if signedOfDigits B a < 0 then 1 else 0
    let bb := if signedOfDigits B b < 0 then 1 else 0
    let bo := if signedOfDigits B o < 0 then 1 else 0
    EncryptsLimb (2 * B) s_in B_fd ovf
      (if gAB (ba + bb) + (if ba + bo = 1 then 1 else 0) = 2 then 1 else 0) := by
  have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hB : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt 0)) hEven
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  have hfm_in := flatMargin_mono (by omega : B_in ≤ B_fd + max (2 * B_in) B_fd) hfm
  have hfm_fd := flatMargin_mono (by omega : B_fd ≤ B_fd + max (2 * B_in) B_fd) hfm
  have h2fd : B_fd + B_fd ≤ B_fd + max (2 * B_in) B_fd := by omega
  have hsa := tfheSignedSignBit_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (fun h => absurd h hne) (fun _ => hEven) (fun _ => hBd) s_in cbk ksk (fun _ => hkeys)
    (fun _ => hfm_in) A a ha_lt hA
  have hsb := tfheSignedSignBit_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (fun h => absurd h hne) (fun _ => hEven) (fun _ => hBd) s_in cbk ksk (fun _ => hkeys)
    (fun _ => hfm_in) B_ct b hb_lt hB_ct
  have hso := tfheSignedSignBit_correct B B_fd b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (fun h => absurd h hne) (fun _ => hEven) (fun _ => hBd) s_in cbk ksk (fun _ => hkeys)
    (fun _ => hfm_fd) O_ct o ho_lt hO
  simp only [hne, ↓reduceIte] at hsa hsb hso
  have hite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by
    by_cases h : p <;> simp only [h, ↓reduceIte, le_rfl, Nat.zero_le]
  have hba := hite (signedOfDigits B a < 0)
  have hbb := hite (signedOfDigits B b < 0)
  have hbo := hite (signedOfDigits B o < 0)
  have hstep {v₁ v₂ : ℕ} {x₁ x₂ : LWECiphertext n q} (hlt : v₁ + v₂ < 2 * B)
      (h₁ : EncryptsLimb (2 * B) s_in B_fd x₁ v₁) (h₂ : EncryptsLimb (2 * B) s_in B_fd x₂ v₂)
      (g : ℕ → ℕ) (hg : g (v₁ + v₂) < 2 * B) :
      EncryptsLimb (2 * B) s_in B_fd (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out
        cbk ksk (radixLUT (2 * B) d q g) (materializeLWECt (x₁ + x₂)))) (g (v₁ + v₂)) :=
    encryptsLimb_matFDPBS hBd hkeys h2fd hfm
      (by
        rw [materializeLWECt_eq]
        exact encryptsLimb_add hlt h₁ h₂) hg
  have hgab : gAB ((if signedOfDigits B a < 0 then 1 else 0) +
      (if signedOfDigits B b < 0 then 1 else 0)) < 2 := hgAB _ (by omega)
  have hc1 := hstep (by omega) hsa hsb gAB (by omega)
  have hc2v := hite ((if signedOfDigits B a < 0 then 1 else 0) +
    (if signedOfDigits B o < 0 then 1 else 0) = 1)
  have hc2 := hstep (by omega) hsa hso (fun u => if u = 1 then 1 else 0) (by omega)
  have hovv := hite (gAB ((if signedOfDigits B a < 0 then 1 else 0) +
    (if signedOfDigits B b < 0 then 1 else 0)) +
    (if (if signedOfDigits B a < 0 then 1 else 0) +
      (if signedOfDigits B o < 0 then 1 else 0) = 1 then 1 else 0) = 2)
  exact hstep (by omega) hc1 hc2 (fun u => if u = 2 then 1 else 0) (by omega)

private theorem signedOvf_iff {B m : ℕ} (hEven : 2 ∣ B) (isSub : Bool)
    {a b out : Fin (m + 1) → ℕ}
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B) (ho_lt : ∀ i, out i < B)
    (hmod : signedOfDigits B out ≡
      (if isSub then signedOfDigits B a - signedOfDigits B b
        else signedOfDigits B a + signedOfDigits B b) [ZMOD (B ^ (m + 1) : ℤ)]) :
    let sa := signedOfDigits B a
    let sb := signedOfDigits B b
    let so := signedOfDigits B out
    let ba := if sa < 0 then 1 else 0
    let bb := if sb < 0 then 1 else 0
    let bo := if so < 0 then 1 else 0
    let c1 := if isSub then (if ba + bb = 1 then 1 else 0)
      else (if ba + bb = 0 ∨ ba + bb = 2 then 1 else 0)
    let ovf := if c1 + (if ba + bo = 1 then 1 else 0) = 2 then 1 else 0
    let target := if isSub then sa - sb else sa + sb
    ovf < 2 ∧
      (ovf = 1 ↔ ¬ (-((B ^ (m + 1) : ℤ) / 2) ≤ target ∧ target < (B ^ (m + 1) : ℤ) / 2)) ∧
      (ovf = 0 → so = target) := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have ha_bd := signedOfDigits_bounds hm1 hEven a ha_lt
  have hb_bd := signedOfDigits_bounds hm1 hEven b hb_lt
  have ho_bd := signedOfDigits_bounds hm1 hEven out ho_lt
  have h2 := two_mul_half_pow hm1 hEven
  have hB1 : 1 ≤ B := Nat.zero_lt_of_lt (ha_lt 0)
  have hP : (1 : ℤ) ≤ (B ^ (m + 1) : ℤ) := by exact_mod_cast Nat.one_le_pow (m + 1) B hB1
  set H : ℤ := (B ^ (m + 1) : ℤ) / 2
  set sa := signedOfDigits B a
  set sb := signedOfDigits B b
  set so := signedOfDigits B out
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
  have hH : 0 < H := by omega
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;>
    (have hcbd : c = -1 ∨ c = 0 ∨ c = 1 := by
      have : -2 < c := by nlinarith
      have : c < 2 := by nlinarith
      omega) <;>
    (rcases hcbd with rfl | rfl | rfl <;>
      by_cases hsa : sa < 0 <;> by_cases hsb : sb < 0 <;> by_cases hso : so < 0 <;>
      simp only [hsa, hsb, hso, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
        eq_self, Nat.reduceEqDiff, or_self, true_or, or_true, true_iff, false_iff,
        true_imp_iff, false_imp_iff, Nat.reduceLT, true_and, and_true] <;>
      omega)

/-- Homomorphic two's-complement `k`-limb radix-`B` signed addition with exact overflow indicator:
returns `(out, ovf)` where `out` is computed via `tfheRadixAdd` (with carry-in `0`) and `ovf`
encrypts `1` iff the two operands share a sign that differs from the output sign (or `0` at
`k = 0`). -/
@[expose] def tfheSignedAdd {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      Vector (LWECiphertext n q) k × LWECiphertext n q
  | 0, _, _ => (Vector.ofFn Fin.elim0, lweConst (2 * B) q 0)
  | m + 1, A, B_ct =>
    let out : Vector (LWECiphertext n q) (m + 1) := Vector.ofFn
      (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct (lweConst (2 * B) q 0)).1
    let sa := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    let sb := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk B_ct
    let so := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk out.get
    let sameSign := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 0 ∨ u = 2 then 1 else 0) (materializeLWECt (sa + sb)))
    let diffOut := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0) (materializeLWECt (sa + so)))
    let ovf := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 2 then 1 else 0)
      (materializeLWECt (sameSign + diffOut)))
    (out, ovf)

/-- Correctness of `tfheSignedAdd` under a single `k`-independent flat-bucket margin on
`B_fd + max (2 * B_in) B_fd`: proves limb bounds, noise bounds, exact modular congruence, exact
overflow detection for `k ≠ 0` (and `ovf = 0` at `k = 0`), and exact integer equality whenever
`ovf = 0`. -/
theorem tfheSignedAdd_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : k = 0 → 1 ≤ B) (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (B_fd + max (2 * B_in) B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheSignedAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ (out : Fin k → ℕ) (ovf : ℕ),
      (∀ i, out i < B) ∧ ovf < 2 ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.1.get i) (out i)) ∧
      EncryptsLimb (2 * B) s_in (if k = 0 then 0 else B_fd) res.2 ovf ∧
      signedOfDigits B out ≡ signedOfDigits B a + signedOfDigits B b [ZMOD (B ^ k : ℤ)] ∧
      (k ≠ 0 → (ovf = 1 ↔ ¬ (-((B ^ k : ℤ) / 2) ≤ signedOfDigits B a + signedOfDigits B b ∧
        signedOfDigits B a + signedOfDigits B b < (B ^ k : ℤ) / 2))) ∧
      (k = 0 → ovf = 0) ∧
      (ovf = 0 → signedOfDigits B out = signedOfDigits B a + signedOfDigits B b) := by
  cases k with
  | zero =>
    have := hB rfl
    exact ⟨Fin.elim0, 0, fun i => i.elim0, by decide, fun i => i.elim0,
      encryptsLimb_lweConst s_in (by omega), by simp [signedOfDigits],
      fun h => absurd rfl h, fun _ => rfl, fun _ => by simp [signedOfDigits]⟩
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hEv := hEven hne
    have := ha_lt 0
    have hfm := hflat_margin hne
    obtain ⟨out, cout, hout_lt, _, hout_enc, _, hrel⟩ :=
      tfheRadixAdd_correct B B_in 0 b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd hne) s_in cbk ksk (fun _ => hkeys hne)
        (fun _ => flatMargin_mono (by omega : 2 * B_in + max 0 _ ≤ _) hfm)
        A B_ct (lweConst (2 * B) q 0) a b 0 ha_lt hb_lt (by decide) hA hB_ct
        (encryptsLimb_lweConst s_in (by omega))
    have hout_vec := fun i => encryptsLimb_ofFn_get (hout_enc i)
    have hovf_enc := encryptsLimb_ovfCombine hEv (hBd hne) s_in cbk ksk (hkeys hne) hfm
      A B_ct _ a b out ha_lt hb_lt hout_lt hA hB_ct hout_vec
      (fun u => if u = 0 ∨ u = 2 then 1 else 0) (fun _ _ => by split_ifs <;> omega)
    have hmod_u : ((Nat.ofDigits B (List.ofFn out) : ℕ) : ℤ) ≡
        ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) + ((Nat.ofDigits B (List.ofFn b) : ℕ) : ℤ)
          [ZMOD (B ^ (m + 1) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨(cout : ℤ), by
        have hr : ((Nat.ofDigits B (List.ofFn out) : ℕ) : ℤ) + (cout : ℤ) * (B ^ (m + 1) : ℤ) =
            ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) +
              ((Nat.ofDigits B (List.ofFn b) : ℕ) : ℤ) := by
          exact_mod_cast (by simpa only [add_zero] using hrel)
        linarith⟩
    have hmod := ((signedOfDigits_modEq_ofDigits B out).trans hmod_u).trans
      ((signedOfDigits_modEq_ofDigits B a).symm.add (signedOfDigits_modEq_ofDigits B b).symm)
    obtain ⟨hlt, hiff, heq⟩ := signedOvf_iff hEv false ha_lt hb_lt hout_lt hmod
    exact ⟨out, _, hout_lt, hlt, hout_vec,
      by simpa only [tfheSignedAdd, hne, Bool.false_eq_true, ↓reduceIte] using hovf_enc, hmod,
      fun _ => hiff, fun h => absurd h hne, heq⟩

/-- Decoding corollary of `tfheSignedAdd_correct`: every output limb and the overflow indicator
decode exactly via `ZMod.modulusSwitch (2 * B)` (deriving the decoding budget from `hflat_margin`
alone when `k ≠ 0`). -/
theorem tfheSignedAdd_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (B_fd + max (2 * B_in) B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let res := tfheSignedAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ (out : Fin k → ℕ) (ovf : ℕ),
      (∀ i, out i < B) ∧ ovf < 2 ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
        (out i : ZMod (2 * B))) ∧
      ZMod.modulusSwitch (2 * B) (res.2.phase (binarySecret q s_in)) = (ovf : ZMod (2 * B)) ∧
      signedOfDigits B out ≡ signedOfDigits B a + signedOfDigits B b [ZMOD (B ^ k : ℤ)] ∧
      (k ≠ 0 → (ovf = 1 ↔ ¬ (-((B ^ k : ℤ) / 2) ≤ signedOfDigits B a + signedOfDigits B b ∧
        signedOfDigits B a + signedOfDigits B b < (B ^ k : ℤ) / 2))) ∧
      (k = 0 → ovf = 0) ∧
      (ovf = 0 → signedOfDigits B out = signedOfDigits B a + signedOfDigits B b) := by
  cases k with
  | zero =>
    exact ⟨Fin.elim0, 0, fun i => i.elim0, by decide, fun i => i.elim0,
      by simp [tfheSignedAdd, lweConst, LWECiphertext.phase, ZMod.modulusSwitch],
      by simp [signedOfDigits], fun h => absurd rfl h, fun _ => rfl,
      fun _ => by simp [signedOfDigits]⟩
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hbud := budget_of_flat_margin (Nat.le_add_right _ _) (hflat_margin hne)
    obtain ⟨out, ovf, hout_lt, hovf_lt, hout_enc, hovf_enc, hmod, hiff, hk0, hzero⟩ :=
      tfheSignedAdd_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun h => absurd h hne) hEven hBd s_in cbk ksk hkeys hflat_margin A B_ct a b ha_lt hb_lt
        hA hB_ct
    exact ⟨out, ovf, hout_lt, hovf_lt, fun i => encryptsLimb_decode (hout_enc i) hbud,
      encryptsLimb_decode (by simpa only [hne, ↓reduceIte] using hovf_enc) hbud, hmod, hiff, hk0,
      hzero⟩

/-- Homomorphic two's-complement `k`-limb radix-`B` signed subtraction with exact overflow
indicator: returns `(out, ovf)` where `out` is computed via `tfheRadixSub` and `ovf` encrypts `1`
iff the operands have differing signs and the output sign differs from `A`'s sign (or `0` at
`k = 0`). -/
@[expose] def tfheSignedSub {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) →
      Vector (LWECiphertext n q) k × LWECiphertext n q
  | 0, _, _ => (Vector.ofFn Fin.elim0, lweConst (2 * B) q 0)
  | m + 1, A, B_ct =>
    let out : Vector (LWECiphertext n q) (m + 1) :=
      Vector.ofFn (tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).1
    let sa := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk A
    let sb := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk B_ct
    let so := tfheSignedSignBit B b_br b_ks b_pf b_out ℓ_out cbk ksk out.get
    let diffSign := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0) (materializeLWECt (sa + sb)))
    let diffOut := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 1 then 1 else 0) (materializeLWECt (sa + so)))
    let ovf := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * B) d q fun u => if u = 2 then 1 else 0)
      (materializeLWECt (diffSign + diffOut)))
    (out, ovf)

/-- Correctness of `tfheSignedSub` under a single `k`-independent flat-bucket margin on
`B_fd + max (2 * B_in) B_fd`: proves limb bounds, noise bounds, exact modular congruence, exact
overflow detection for `k ≠ 0` (including when `signedOfDigits B b = -(B ^ k / 2)`), `ovf = 0` at
`k = 0`, and exact integer equality whenever `ovf = 0`. -/
theorem tfheSignedSub_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : k = 0 → 1 ≤ B) (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (B_fd + max (2 * B_in) B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheSignedSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    ∃ (out : Fin k → ℕ) (ovf : ℕ),
      (∀ i, out i < B) ∧ ovf < 2 ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.1.get i) (out i)) ∧
      EncryptsLimb (2 * B) s_in (if k = 0 then 0 else B_fd) res.2 ovf ∧
      signedOfDigits B out ≡ signedOfDigits B a - signedOfDigits B b [ZMOD (B ^ k : ℤ)] ∧
      (k ≠ 0 → (ovf = 1 ↔ ¬ (-((B ^ k : ℤ) / 2) ≤ signedOfDigits B a - signedOfDigits B b ∧
        signedOfDigits B a - signedOfDigits B b < (B ^ k : ℤ) / 2))) ∧
      (k = 0 → ovf = 0) ∧
      (ovf = 0 → signedOfDigits B out = signedOfDigits B a - signedOfDigits B b) := by
  cases k with
  | zero =>
    have := hB rfl
    exact ⟨Fin.elim0, 0, fun i => i.elim0, by decide, fun i => i.elim0,
      encryptsLimb_lweConst s_in (by omega), by simp [signedOfDigits],
      fun h => absurd rfl h, fun _ => rfl, fun _ => by simp [signedOfDigits]⟩
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hEv := hEven hne
    have := ha_lt 0
    have hfm := hflat_margin hne
    obtain ⟨out, cout, hout_lt, _, hout_enc, _, hrel, _, _⟩ :=
      tfheRadixSub_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (by omega)
        (fun _ => hBd hne) s_in cbk ksk (fun _ => hkeys hne)
        (fun _ => flatMargin_mono (by omega : 2 * B_in + _ ≤ _) hfm) A B_ct a b ha_lt hb_lt hA
        hB_ct
    have hout_vec := fun i => encryptsLimb_ofFn_get (hout_enc i)
    have hovf_enc := encryptsLimb_ovfCombine hEv (hBd hne) s_in cbk ksk (hkeys hne) hfm
      A B_ct _ a b out ha_lt hb_lt hout_lt hA hB_ct hout_vec
      (fun u => if u = 1 then 1 else 0) (fun _ _ => by split_ifs <;> omega)
    have hmod_u : ((Nat.ofDigits B (List.ofFn out) : ℕ) : ℤ) ≡
        ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) - ((Nat.ofDigits B (List.ofFn b) : ℕ) : ℤ)
          [ZMOD (B ^ (m + 1) : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨(cout : ℤ) - 1, by
        have hr : ((Nat.ofDigits B (List.ofFn out) : ℕ) : ℤ) + (cout : ℤ) * (B ^ (m + 1) : ℤ) +
            ((Nat.ofDigits B (List.ofFn b) : ℕ) : ℤ) =
            ((Nat.ofDigits B (List.ofFn a) : ℕ) : ℤ) + (B ^ (m + 1) : ℤ) := by exact_mod_cast hrel
        linarith⟩
    have hmod := ((signedOfDigits_modEq_ofDigits B out).trans hmod_u).trans
      ((signedOfDigits_modEq_ofDigits B a).symm.sub (signedOfDigits_modEq_ofDigits B b).symm)
    obtain ⟨hlt, hiff, heq⟩ := signedOvf_iff hEv true ha_lt hb_lt hout_lt hmod
    exact ⟨out, _, hout_lt, hlt, hout_vec,
      by simpa only [tfheSignedSub, hne, ↓reduceIte] using hovf_enc, hmod, fun _ => hiff,
      fun h => absurd h hne, heq⟩

/-! ### 4. Signed Strict Comparison and Sign Extension -/

/-- Homomorphic two's-complement `k`-limb radix-`B` strict comparison (`a < b`): returns noiseless
`0` at `k = 0`; otherwise shifts only the MSB limb of each operand by `B / 2 (mod B)` via
`fullDomainPBS` and delegates to unsigned `tfheRadixLt`. -/
@[expose] def tfheSignedLt {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k : ℕ}, (Fin k → LWECiphertext n q) → (Fin k → LWECiphertext n q) → LWECiphertext n q
  | 0, _, _ => lweConst (2 * B) q 0
  | m + 1, A, B_ct =>
    let flip (X : Fin (m + 1) → LWECiphertext n q) : Vector (LWECiphertext n q) (m + 1) :=
      let msb := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * B) d q fun u => (u + B / 2) % B) (X (Fin.last m)))
      Vector.ofFn (Fin.snoc (Fin.init X) msb)
    let aFlip := flip A
    let bFlip := flip B_ct
    tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk aFlip.get bFlip.get

/-- Shifting only the MSB digit of an even-base `(m + 1)`-limb integer by `B / 2 (mod B)` maps its
unsigned value to `signedOfDigits B x + B ^ (m + 1) / 2`. -/
theorem ofDigits_flipMsb {B m : ℕ} (hEven : 2 ∣ B) (x : Fin (m + 1) → ℕ)
    (hx : ∀ i, x i < B) :
    ((Nat.ofDigits B (List.ofFn (Fin.snoc (Fin.init x) ((x (Fin.last m) + B / 2) % B))) : ℕ) :
        ℤ) =
      signedOfDigits B x + (B ^ (m + 1) : ℤ) / 2 := by
  have hB2 : 2 * (B / 2) = B := Nat.mul_div_cancel' hEven
  have hms := hx (Fin.last m)
  have hpow := pow_succ_half (m := m) hEven
  have hpowZ : (B ^ (m + 1) : ℤ) = 2 * ((B / 2 * B ^ m : ℕ) : ℤ) := by exact_mod_cast hpow
  have hd : (B ^ (m + 1) : ℤ) / 2 = ((B / 2 * B ^ m : ℕ) : ℤ) := by omega
  have hsp := Cslib.ForMathlib.Nat.ofDigits_ofFn_split_last B x
  have hsp' := Cslib.ForMathlib.Nat.ofDigits_ofFn_snoc B (Fin.init x) ((x (Fin.last m) + B / 2) % B)
  have hneg := signedOfDigits_lt_zero_iff hEven x hx
  unfold signedOfDigits at hneg ⊢
  dsimp only at hneg ⊢
  rw [hsp', hsp, hd]
  by_cases hge : B / 2 ≤ x (Fin.last m)
  · have h2u : ¬ 2 * (Nat.ofDigits B (List.ofFn (Fin.init x)) + x (Fin.last m) * B ^ m) <
        B ^ (m + 1) := by
      have := hneg.mpr hge
      rw [hsp] at this
      split_ifs at this <;> omega
    have hmod : (x (Fin.last m) + B / 2) % B = x (Fin.last m) - B / 2 := by
      rw [show x (Fin.last m) + B / 2 = (x (Fin.last m) - B / 2) + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, ite_eq_right h2u, hpowZ, Int.natCast_add, Int.natCast_add, Int.natCast_mul,
      Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hge]
    ring
  · have h2u : 2 * (Nat.ofDigits B (List.ofFn (Fin.init x)) + x (Fin.last m) * B ^ m) <
        B ^ (m + 1) := by
      have hltZ : ((Nat.ofDigits B (List.ofFn (Fin.init x)) + x (Fin.last m) * B ^ m : ℕ) : ℤ) <
          (B ^ (m + 1) : ℤ) := by
        rw [← hsp]
        exact_mod_cast Nat.ofDigits_ofFn_lt x hx
      have := mt hneg.mp hge
      rw [hsp] at this
      split_ifs at this <;> omega
    rw [Nat.mod_eq_of_lt (by omega : x (Fin.last m) + B / 2 < B), ite_eq_left h2u, Int.natCast_add,
      Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_add]
    ring

/-- Correctness of `tfheSignedLt`: encrypts `if signedOfDigits B a < signedOfDigits B b then 1 else
0` with noise `≤ if k = 0 then 0 else B_fd`, under a single `k`-independent flat-bucket margin on
`2 * max B_in B_fd + B_fd` (guarded by `k ≠ 0 →`). -/
theorem tfheSignedLt_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : k = 0 → 1 ≤ B) (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (2 * max B_in B_fd + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    EncryptsLimb (2 * B) s_in (if k = 0 then 0 else B_fd)
      (tfheSignedLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct)
      (if signedOfDigits B a < signedOfDigits B b then 1 else 0) := by
  cases k with
  | zero =>
    have := hB rfl
    have h0 : ¬ signedOfDigits B a < signedOfDigits B b := by simp [signedOfDigits]
    simpa only [tfheSignedLt, h0, ↓reduceIte] using encryptsLimb_lweConst s_in (by omega)
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hEv := hEven hne
    have := ha_lt 0
    set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    have hfm := hflat_margin hne
    have hin_le : B_in ≤ 2 * max B_in B_fd + B_fd := by omega
    let flipEnc (X : Fin (m + 1) → LWECiphertext n q) (x : Fin (m + 1) → ℕ)
        (hx : ∀ i, EncryptsLimb (2 * B) s_in B_in (X i) (x i)) (i : Fin (m + 1)) :
        EncryptsLimb (2 * B) s_in (max B_in B_fd)
          (Fin.snoc (Fin.init X) (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk
            ksk (radixLUT (2 * B) d q fun u => (u + B / 2) % B) (X (Fin.last m)))) i)
          (Fin.snoc (Fin.init x) ((x (Fin.last m) + B / 2) % B) i) :=
      Fin.lastCases (by
        simp only [Fin.snoc_last]
        exact encryptsLimb_mono (le_max_right _ _)
          (encryptsLimb_matFDPBS (hBd hne) (hkeys hne) hin_le hfm (hx (Fin.last m))
            ((Nat.mod_lt (x (Fin.last m) + B / 2) (by omega)).trans (by omega : B < 2 * B))))
        (fun j => by
          simp only [Fin.snoc_castSucc, Fin.init_def]
          exact encryptsLimb_mono (le_max_left _ _) (hx j.castSucc)) i
    have hlt_enc := (tfheRadixLt_correct B (max B_in B_fd) b_br b_ks b_pf b_out ℓ_out B_br B_S
      B_ks B_pf (by omega) (fun _ => hBd hne) s_in cbk ksk (fun _ => hkeys hne) (fun _ => hfm)
      (fun _ => budget_of_flat_margin (by omega) hfm)
      (Vector.ofFn (Fin.snoc (Fin.init A) (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out
        ℓ_out cbk ksk (radixLUT (2 * B) d q fun u => (u + B / 2) % B) (A (Fin.last m)))))).get
      (Vector.ofFn (Fin.snoc (Fin.init B_ct) (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out
        ℓ_out cbk ksk (radixLUT (2 * B) d q fun u => (u + B / 2) % B) (B_ct (Fin.last m)))))).get
      (Fin.snoc (Fin.init a) ((a (Fin.last m) + B / 2) % B))
      (Fin.snoc (Fin.init b) ((b (Fin.last m) + B / 2) % B))
      (Fin.lastCases (by simpa only [Fin.snoc_last] using Nat.mod_lt _ (by omega))
        (fun j => by simpa only [Fin.snoc_castSucc, Fin.init_def] using ha_lt j.castSucc))
      (Fin.lastCases (by simpa only [Fin.snoc_last] using Nat.mod_lt _ (by omega))
        (fun j => by simpa only [Fin.snoc_castSucc, Fin.init_def] using hb_lt j.castSucc))
      (fun i => encryptsLimb_ofFn_get (flipEnc A a hA i))
      (fun i => encryptsLimb_ofFn_get (flipEnc B_ct b hB_ct i))).1
    have ha' := ofDigits_flipMsb hEv a ha_lt
    have hb' := ofDigits_flipMsb hEv b hb_lt
    have hiff : Nat.ofDigits B (List.ofFn (Fin.snoc (Fin.init a) ((a (Fin.last m) + B / 2) % B))) <
        Nat.ofDigits B (List.ofFn (Fin.snoc (Fin.init b) ((b (Fin.last m) + B / 2) % B))) ↔
        signedOfDigits B a < signedOfDigits B b := by omega
    simpa only [tfheSignedLt, hiff] using hlt_enc

/-- Decoding corollary of `tfheSignedLt_correct`: `tfheSignedLt` decodes via
`ZMod.modulusSwitch (2 * B)` to `if signedOfDigits B a < signedOfDigits B b then 1 else 0`
(deriving the decoding budget from `hflat_margin` alone when `k ≠ 0`). -/
theorem tfheSignedLt_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hEven : k ≠ 0 → 2 ∣ B) (hBd : k ≠ 0 → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (2 * max B_in B_fd + B_fd) + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hb_lt : ∀ i, b i < B)
    (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * B) s_in B_in (B_ct i) (b i)) :
    ZMod.modulusSwitch (2 * B)
        ((tfheSignedLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).phase (binarySecret q s_in)) =
      ((if signedOfDigits B a < signedOfDigits B b then 1 else 0 : ℕ) : ZMod (2 * B)) := by
  cases k with
  | zero =>
    simp [tfheSignedLt, signedOfDigits, lweConst, LWECiphertext.phase, ZMod.modulusSwitch]
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have henc := tfheSignedLt_correct B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun h => absurd h hne) hEven hBd s_in cbk ksk hkeys hflat_margin A B_ct a b ha_lt hb_lt hA
      hB_ct
    exact encryptsLimb_decode (by simpa only [hne, ↓reduceIte] using henc)
      (budget_of_flat_margin (by omega) (hflat_margin hne))

/-- Homomorphic sign extension from width `k` to `k'` (requiring `k ≤ k'` so upper limbs including
the two's-complement sign limb are never dropped): at `k = 0`, fills with noiseless `0`; when
`k = m + 1` and `k < k'`, computes a single fill limb `if B / 2 ≤ msb then B - 1 else 0` via
`fullDomainPBS` and reuses it for every index `i ≥ k` (returning `A` without PBS when `k' = k`). -/
@[expose] def tfheSignedExtend {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    ∀ {k k' : ℕ}, k ≤ k' → (Fin k → LWECiphertext n q) → Vector (LWECiphertext n q) k'
  | 0, _, _, _ => Vector.ofFn fun _ => lweConst (2 * B) q 0
  | m + 1, k', hk, A =>
    if hlt : m + 1 < k' then
      let fill := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * B) d q fun u => if B / 2 ≤ u then B - 1 else 0) (A (Fin.last m)))
      Vector.ofFn fun i => if hi : i.val < m + 1 then A ⟨i.val, hi⟩ else fill
    else
      Vector.ofFn fun i =>
        A ⟨i.val, lt_of_lt_of_le i.isLt (le_of_eq (Nat.le_antisymm (not_lt.mp hlt) hk))⟩

/-- Correctness of `tfheSignedExtend` for `k ≤ k'`: preserves `signedOfDigits` exactly, keeps low
limbs at noise `≤ B_in`, and puts extended limbs at noise `≤ if k = 0 then 0 else B_fd`, guarding
`1 ≤ B` on `k = 0 → k < k' →` and `2 ∣ B`, `B ∣ d`, `ValidFDPBSKeys`, and `hflat_margin` on
`k ≠ 0 → k < k' →`. -/
theorem tfheSignedExtend_correct {n d q ℓ_br ℓ_ks ℓ_pf k k' : ℕ} [NeZero d]
    (B B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hB : k = 0 → k < k' → 1 ≤ B) (hEven : k ≠ 0 → k < k' → 2 ∣ B) (hk : k ≤ k')
    (hBd : k ≠ 0 → k < k' → B ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → k < k' →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → k < k' →
      2 * (2 * d * B_in + (2 * B - 1) * (d / B) * (q % (2 * B))) +
        q * (1 + BitString.weight s_in) < q * (d / B))
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < B) (hA : ∀ i, EncryptsLimb (2 * B) s_in B_in (A i) (a i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheSignedExtend B b_br b_ks b_pf b_out ℓ_out cbk ksk hk A
    ∃ ext : Fin k' → ℕ, (∀ i, ext i < B) ∧
      (∀ i : Fin k', if i.val < k then EncryptsLimb (2 * B) s_in B_in (res.get i) (ext i)
        else EncryptsLimb (2 * B) s_in (if k = 0 then 0 else B_fd) (res.get i) (ext i)) ∧
      signedOfDigits B ext = signedOfDigits B a := by
  cases k with
  | zero =>
    refine ⟨fun _ => 0, fun i => hB rfl i.pos, fun i => by
      simpa only [tfheSignedExtend, Nat.not_lt_zero, ↓reduceIte] using
        encryptsLimb_ofFn_get (f := fun _ : Fin k' => lweConst (2 * B) q 0) (i := i)
          (encryptsLimb_lweConst s_in (Nat.mul_pos Nat.two_pos (hB rfl i.pos))), ?_⟩
    have hp : 0 < B ^ k' := by
      cases k' with | zero => simp | succ r => exact Nat.one_le_pow _ B (hB rfl r.succ_pos)
    simp [signedOfDigits, hp]
  | succ m =>
    by_cases hlt : m + 1 < k'
    · have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hB2 : 2 ≤ B := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha_lt 0)) (hEven hne hlt)
      set fdig : ℕ := if B / 2 ≤ a (Fin.last m) then B - 1 else 0
      let mkExt (t : ℕ) (i : Fin t) : ℕ := if hi : i.val < m + 1 then a ⟨i.val, hi⟩ else fdig
      have hmk_lt : ∀ t (i : Fin t), mkExt t i < B := fun t i => by
        dsimp only [mkExt, fdig]
        split_ifs <;> first | exact ha_lt _ | omega
      have hval : ∀ t, m + 1 ≤ t → signedOfDigits B (mkExt t) = signedOfDigits B a := fun t ht => by
        induction t with
        | zero => omega
        | succ r ih =>
          by_cases hle : m + 1 ≤ r
          · have hsp := Cslib.ForMathlib.Nat.ofDigits_ofFn_split_last B (mkExt (r + 1))
            rw [show Fin.init (mkExt (r + 1)) = mkExt r from funext fun _ => by simp [Fin.init_def,
              mkExt], show mkExt (r + 1) (Fin.last r) = fdig from by
              simp only [mkExt, Fin.val_last, show ¬ r < m + 1 by omega, ↓reduceDIte]] at hsp
            have hpr := ih hle
            have hmul : B ^ (r + 1) = (B - 1) * B ^ r + B ^ r := by
              rw [pow_succ', ← Nat.add_one_mul (B - 1), Nat.sub_add_cancel (by omega)]
            have hmulZ : (B ^ (r + 1) : ℤ) = ((B - 1 : ℕ) : ℤ) * (B ^ r : ℤ) + (B ^ r : ℤ) := by
              exact_mod_cast hmul
            have huZ : ((Nat.ofDigits B (List.ofFn (mkExt r)) : ℕ) : ℤ) < (B ^ r : ℤ) := by
              exact_mod_cast Nat.ofDigits_ofFn_lt (mkExt r) (hmk_lt r)
            set sa := signedOfDigits B a
            have hneg' : sa < 0 ↔ _ := signedOfDigits_lt_zero_iff (hEven hne hlt) a ha_lt
            simp only [signedOfDigits] at hpr ⊢
            rw [hsp]
            by_cases hm : B / 2 ≤ a (Fin.last m)
            · have h1 := hneg'.mpr hm
              have hle_b : B ^ r ≤ (B - 1) * B ^ r := Nat.le_mul_of_pos_left _ (by omega)
              simp only [fdig, hm, ↓reduceIte, Int.natCast_add, Int.natCast_mul, Nat.cast_pow]
              split_ifs at hpr ⊢ <;> omega
            · have h1 := mt hneg'.mp hm
              simp only [fdig, hm, ↓reduceIte, zero_mul, add_zero]
              split_ifs at hpr ⊢ <;> omega
          · obtain rfl : r = m := by omega
            exact congrArg (signedOfDigits B) (funext fun i => by
              simp only [mkExt, i.isLt, ↓reduceDIte, Fin.eta])
      refine ⟨mkExt k', hmk_lt k', fun i => ?_, hval k' hk⟩
      simp only [tfheSignedExtend, hlt, ↓reduceDIte, ↓reduceIte, mkExt, hne]
      split_ifs with hi
      · exact encryptsLimb_ofFn_get (i := i) (by simpa only [hi, ↓reduceDIte] using hA ⟨i.val, hi⟩)
      · exact encryptsLimb_ofFn_get (i := i) (by
          simpa only [hi, ↓reduceDIte] using encryptsLimb_matFDPBS (hBd hne hlt) (hkeys hne hlt)
            le_rfl (hflat_margin hne hlt) (hA (Fin.last m)) (by split_ifs <;> omega))
    · obtain rfl : k' = m + 1 := Nat.le_antisymm (not_lt.mp hlt) hk
      exact ⟨a, ha_lt, fun i => by
        simpa only [tfheSignedExtend, hlt, i.isLt, ↓reduceDIte, ↓reduceIte] using
          encryptsLimb_ofFn_get (i := i) (by simpa only [Fin.eta] using hA i), rfl⟩

/-! ### 5. Concrete Non-Degenerate Witnesses (`B = 4`, `k = 2`, `d = 16`, `q = 2 ^ 28 - 1`) -/

private def witS : Negacyclic ℤ 16 :=
  Negacyclic.ofCoeffs fun i => if i.val ≤ 1 then 1 else 0

private def witCBK : CircuitBootKey 1 16 268435455 28 28 :=
  let S : Negacyclic (ZMod 268435455) 16 := castPoly witS
  let mkPFKS (out : Negacyclic (ZMod 268435455) 16) : PrivFuncKSKey 16 16 268435455 28 :=
    { maskKeys := fun i => kskEncrypt 1 S (S.coeffs i • out) (fun _ => 1) (fun _ => 1)
      bodyKey := kskEncrypt 1 S out (fun _ => 2) (fun _ => 1) }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2
      (fun _ => 1) (fun _ => 1)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witKSK : LWEKeySwitchKey 16 1 268435455 28 :=
  ⟨fun j r =>
    let a : Fin 1 → ZMod 268435455 := ![1]
    ⟨a, a ⬝ᵥ binarySecret 268435455 ![true] +
      (2 ^ (r.val * 1) : ZMod 268435455) * (castPoly witS).coeffs j + (1 : ZMod 268435455)⟩⟩

private theorem witValidKeys :
    ValidFDPBSKeys (n := 1) (d := 16) (q := 268435455) (ℓ_br := 28) (ℓ_ks := 28) (ℓ_pf := 28)
      1 1 1 1 28 1 1 1 1 ![true] witCBK witKSK := by
  have hS : ∀ r : Fin 16, |witS.coeffs r| ≤ (1 : ℕ) := fun r => by fin_cases r <;> decide
  have h1 : ∀ r : Fin 16, |(1 : Negacyclic ℤ 16).coeffs r| ≤ (1 : ℕ) := Negacyclic.abs_one_coeffs_le
  refine ⟨⟨134217727, by decide⟩, by decide, by decide, by decide, by decide, ?_, by decide⟩
  refine ⟨witS, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
    fun _ => 1, fun _ => 1, fun _ _ => 1, hS, ?_, fun _ _ => h1, fun _ _ => h1,
    fun _ _ => h1, fun _ => h1, fun _ _ => h1, fun _ => h1, ?_, fun _ _ => by simp⟩
  · refine ⟨fun i => isRGSW_rgswEncrypt 1 (castPoly witS)
        (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2 (fun _ => 1) (fun _ => 1),
      ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
      ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩⟩
  · intro _ _
    simp only [witKSK, LWECiphertext.phase]
    ring

private def witCt (a : Fin 1 → ZMod 268435455) (e : ℤ) (v : ℕ) : LWECiphertext 1 268435455 :=
  ⟨a, a ⬝ᵥ binarySecret 268435455 ![true] + (((v * (268435455 / 8) : ℕ) : ℤ) + e : ZMod 268435455)⟩

private theorem witEnc (a : Fin 1 → ZMod 268435455) (e : ℤ) (he : |e| ≤ (2 : ℤ))
    (v : ℕ) (hv : v < 8) :
    EncryptsLimb 8 ![true] 2 (witCt a e v) v :=
  ⟨hv, e, by
    simp only [witCt, LWECiphertext.phase]
    ring, he⟩

-- Base-4, width-2 signed arithmetic (`[-8, 7]`) at odd `q = 2 ^ 28 - 1`, `d = 16`, distinct masks
-- and errors `(1, 2)`: exact `-3 + 2 = -1` (`ovf = 0`), negative overflow `-5 + (-5)` (`ovf = 1`),
-- and `INT_MIN = -8` self-negation and subtraction `0 - (-8)` (`ovf = 1`).
private example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 268435455 := fun i => witCt ![1] 1 (v i)
    let mkB (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 268435455 := fun i => witCt ![2] 2 (v i)
    (∃ (out : Fin 2 → ℕ) (ovf : ℕ), ovf = 0 ∧ signedOfDigits 4 out = -1 ∧
      (∀ i, ZMod.modulusSwitch 8
        (((tfheSignedAdd 4 1 1 1 1 28 witCBK witKSK (mkA ![1, 3]) (mkB ![2, 0])).1.get i).phase
          (binarySecret 268435455 ![true])) = (out i : ZMod 8)) ∧
      ZMod.modulusSwitch 8
        ((tfheSignedAdd 4 1 1 1 1 28 witCBK witKSK (mkA ![1, 3]) (mkB ![2, 0])).2.phase
          (binarySecret 268435455 ![true])) = 0) ∧
    ZMod.modulusSwitch 8
      ((tfheSignedAdd 4 1 1 1 1 28 witCBK witKSK (mkA ![3, 2]) (mkB ![3, 2])).2.phase
        (binarySecret 268435455 ![true])) = 1 ∧
    (∃ neg, signedOfDigits 4 neg = -8 ∧
      ∀ i, EncryptsLimb 8 ![true]
        (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
        ((tfheSignedNeg 4 1 1 1 1 28 witCBK witKSK (mkA ![0, 2])).get i) (neg i)) ∧
    (∃ out ovf, ovf = 1 ∧ signedOfDigits 4 out = -8 ∧
      (∀ i, EncryptsLimb 8 ![true]
        (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
        ((tfheSignedSub 4 1 1 1 1 28 witCBK witKSK (mkA ![0, 0]) (mkB ![0, 2])).1.get i)
        (out i)) ∧
      EncryptsLimb 8 ![true]
        (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
        (tfheSignedSub 4 1 1 1 1 28 witCBK witKSK (mkA ![0, 0]) (mkB ![0, 2])).2 ovf) := by
  have hfm : 2 * (2 * 16 * (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28 +
      max (2 * 2) (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)) +
      (2 * 4 - 1) * (16 / 4) * (268435455 % (2 * 4))) +
      268435455 * (1 + BitString.weight (![true] : Fin 1 → Bool)) < 268435455 * (16 / 4) := by
    decide
  obtain ⟨o1, v1, _, hv1_lt, hdo1, hd1, _, hi1, _, he1⟩ :=
    tfheSignedAdd_decode_correct (k := 2) 4 2 1 1 1 1 28 1 1 1 1 (fun _ => by decide)
      (fun _ => by decide) ![true] witCBK witKSK (fun _ => witValidKeys) (fun _ => hfm)
      _ _ ![1, 3] ![2, 0] (by decide) (by decide)
      (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun i => witEnc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨_, v2, _, _, _, hd2, _, hi2, _, _⟩ :=
    tfheSignedAdd_decode_correct (k := 2) 4 2 1 1 1 1 28 1 1 1 1 (fun _ => by decide)
      (fun _ => by decide) ![true] witCBK witKSK (fun _ => witValidKeys) (fun _ => hfm)
      _ _ ![3, 2] ![3, 2] (by decide) (by decide)
      (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun i => witEnc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨neg, _, hne, _, _, hmin⟩ :=
    tfheSignedNeg_correct (k := 2) 4 2 1 1 1 1 28 1 1 1 1 (fun _ => by decide)
      (fun _ => by decide) ![true] witCBK witKSK (fun _ => witValidKeys) (fun _ => by decide)
      _ ![0, 2] (by decide) (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨o4, v4, ho4_lt, _, he4, hov4, hm4, hi4, _, _⟩ :=
    tfheSignedSub_correct (k := 2) 4 2 1 1 1 1 28 1 1 1 1 (fun h => by simp at h)
      (fun _ => by decide) (fun _ => by decide) ![true] witCBK witKSK (fun _ => witValidKeys)
      (fun _ => hfm) _ _ ![0, 0] ![0, 2] (by decide) (by decide)
      (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun i => witEnc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  have hm3 : signedOfDigits 4 (![1, 3] : Fin 2 → ℕ) = -3 := by decide
  have hp2 : signedOfDigits 4 (![2, 0] : Fin 2 → ℕ) = 2 := by decide
  have hm5 : signedOfDigits 4 (![3, 2] : Fin 2 → ℕ) = -5 := by decide
  have hm8 : signedOfDigits 4 (![0, 2] : Fin 2 → ℕ) = -8 := by decide
  have hz0 : signedOfDigits 4 (![0, 0] : Fin 2 → ℕ) = 0 := by decide
  have hv1 : v1 = 0 := by
    have h := mt (hi1 (by decide)).mp
    rw [hm3, hp2] at h
    omega
  have hv2 : v2 = 1 := (hi2 (by decide)).mpr (by
    rw [hm5]
    decide)
  have hv4 : v4 = 1 := (hi4 (by decide)).mpr (by
    rw [hz0, hm8]
    decide)
  refine ⟨⟨o1, v1, hv1, by
        rw [he1 hv1, hm3, hp2]
        rfl,
      hdo1, by simpa only [hv1, Nat.cast_zero, Nat.reduceMul] using hd1⟩,
    by simpa only [hv2, Nat.cast_one, Nat.reduceMul] using hd2,
    ⟨neg, hmin (by
      rw [hm8]
      rfl), hne⟩,
    ⟨o4, v4, hv4, ?_, he4, by simpa only [OfNat.ofNat_ne_zero, ↓reduceIte] using hov4⟩⟩
  rw [hz0, hm8] at hm4
  exact signedOfDigits_eq_of_modEq (by decide) (by decide) ho4_lt
    (hm4.trans (by decide)) (by decide) (by decide)

-- Signed comparison where `-3 < 2` disagrees with unsigned `13 > 2`, sign extension `2 → 3` of
-- `-5`, and guarded-boundary witnesses with universal keys at non-divisible `d = 3`, even `q = 4`:
-- `k = 0` at `B = 0` and `B = 1`, plus `k = k' = 1` at odd `B = 3` for `tfheSignedExtend_correct`.
private example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 268435455 := fun i => witCt ![1] 1 (v i)
    let mkB (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 268435455 := fun i => witCt ![2] 2 (v i)
    ZMod.modulusSwitch 8
      ((tfheSignedLt 4 1 1 1 1 28 witCBK witKSK (mkA ![1, 3]) (mkB ![2, 0])).phase
        (binarySecret 268435455 ![true])) = 1 ∧
    (∃ ext : Fin 3 → ℕ, (∀ i, ext i < 4) ∧ signedOfDigits 4 ext = -5 ∧
      ∀ i, if i.val < 2 then
          EncryptsLimb 8 ![true] 2
            ((tfheSignedExtend (k' := 3) 4 1 1 1 1 28 witCBK witKSK (by decide) (mkA ![3, 2])).get
              i) (ext i)
        else
          EncryptsLimb 8 ![true]
            (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
            ((tfheSignedExtend (k' := 3) 4 1 1 1 1 28 witCBK witKSK (by decide) (mkA ![3, 2])).get
              i) (ext i)) ∧
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1),
      ZMod.modulusSwitch 0
        ((tfheSignedLt 0 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).phase
          (binarySecret 4 ![false])) = 0 ∧
      ZMod.modulusSwitch 0
        ((tfheSignedAdd 0 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).2.phase
          (binarySecret 4 ![false])) = 0 ∧
      EncryptsLimb 2 ![false] 0 (tfheSignedSignBit 1 1 1 1 1 1 cbk ksk Fin.elim0) 0 ∧
      ∃ ext : Fin 1 → ℕ, signedOfDigits 3 ext = 1 ∧
        ∀ i, EncryptsLimb 6 ![false] 0
          ((tfheSignedExtend (k := 1) (k' := 1) 3 1 1 1 1 1 cbk ksk le_rfl
            (fun _ => lweConst 6 4 1)).get i)
          (ext i)) := by
  have hlt := tfheSignedLt_decode_correct (k := 2) 4 2 1 1 1 1 28 1 1 1 1 (fun _ => by decide)
    (fun _ => by decide) ![true] witCBK witKSK (fun _ => witValidKeys) (fun _ => by decide)
    _ _ ![1, 3] ![2, 0] (by decide) (by decide)
    (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
    (fun i => witEnc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨ext, hext_lt, hext_enc, hext_val⟩ :=
    tfheSignedExtend_correct (k := 2) (k' := 3) 4 2 1 1 1 1 28 1 1 1 1 (fun h _ => by simp at h)
      (fun _ _ => by decide) (by decide) (fun _ _ => by decide) ![true] witCBK witKSK
      (fun _ _ => witValidKeys) (fun _ _ => by decide) _ ![3, 2] (by decide)
      (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
  refine ⟨by simpa only [show signedOfDigits 4 (![1, 3] : Fin 2 → ℕ) = -3 by decide,
      show signedOfDigits 4 (![2, 0] : Fin 2 → ℕ) = 2 by decide, show (-3 : ℤ) < 2 by decide,
      ↓reduceIte, Nat.cast_one] using hlt,
    ⟨ext, hext_lt, hext_val.trans (by decide), by simpa using hext_enc⟩, fun cbk ksk => ?_⟩
  obtain ⟨_, ovf, _, _, _, hdec, _, _, hk0, _⟩ :=
    tfheSignedAdd_decode_correct (k := 0) (d := 3) 0 0 1 1 1 1 1 0 0 0 0 (fun h => absurd rfl h)
      (fun h => absurd rfl h) ![false] cbk ksk (fun h => absurd rfl h) (fun h => absurd rfl h)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have hlt0 := tfheSignedLt_decode_correct (k := 0) (d := 3) 0 0 1 1 1 1 1 0 0 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) ![false] cbk ksk (fun h => absurd rfl h)
    (fun h => absurd rfl h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have hsb1 := tfheSignedSignBit_correct (k := 0) (d := 3) 1 0 1 1 1 1 1 0 0 0 0 (fun _ => le_rfl)
    (fun h => absurd rfl h) (fun h => absurd rfl h) ![false] cbk ksk (fun h => absurd rfl h)
    (fun h => absurd rfl h) Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨ext3, _, hext3_enc, hext3_val⟩ :=
    tfheSignedExtend_correct (k := 1) (k' := 1) (d := 3) 3 0 1 1 1 1 1 0 0 0 0
      (fun h _ => by simp at h) (fun _ h => by simp at h) le_rfl (fun _ h => by simp at h)
      ![false] cbk ksk (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ => lweConst 6 4 1) (fun _ => 1) (fun _ => by decide)
      (fun _ => encryptsLimb_lweConst ![false] (by decide))
  exact ⟨by simpa [signedOfDigits] using hlt0,
    by simpa only [hk0 rfl, Nat.cast_zero, Nat.reduceMul] using hdec,
    by simpa [signedOfDigits] using hsb1,
    ext3, hext3_val.trans (by decide),
    fun i => by simpa only [i.isLt, ↓reduceIte] using hext3_enc i⟩

-- Sign-extension boundary witness at `B = 4`: widening `2 → 3` preserves `+2` (`![2, 0]`; negative
-- widening `-5` is checked above), whereas narrowing `2 → 1` flips `+2` (`![2]`) to `-2` and `-3`
-- (`![1]`) to `+1` and admits no valid 1-limb base-4 representation of `+2` or `-3`.
private example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 268435455 := fun i => witCt ![1] 1 (v i)
    (∃ ext : Fin 3 → ℕ, signedOfDigits 4 ext = 2 ∧
      ∀ i, EncryptsLimb 8 ![true] (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
        ((tfheSignedExtend (k' := 3) 4 1 1 1 1 28 witCBK witKSK (by decide) (mkA ![2, 0])).get i)
        (ext i)) ∧
    signedOfDigits 4 (![2, 0] : Fin 2 → ℕ) = 2 ∧
    signedOfDigits 4 (![2] : Fin 1 → ℕ) = -2 ∧
    signedOfDigits 4 (![1, 3] : Fin 2 → ℕ) = -3 ∧
    signedOfDigits 4 (![1] : Fin 1 → ℕ) = 1 ∧
    (∀ out : Fin 1 → ℕ, (∀ i, out i < 4) →
      signedOfDigits 4 out ≠ 2 ∧ signedOfDigits 4 out ≠ -3) := by
  intro mkA
  obtain ⟨ext, _, hext_enc, hext_val⟩ :=
    tfheSignedExtend_correct (k := 2) (k' := 3) 4 2 1 1 1 1 28 1 1 1 1 (fun h _ => by simp at h)
      (fun _ _ => by decide) (by decide) (fun _ _ => by decide) ![true] witCBK witKSK
      (fun _ _ => witValidKeys) (fun _ _ => by decide) (mkA ![2, 0]) ![2, 0] (by decide)
      (fun i => witEnc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
  refine ⟨⟨ext, hext_val.trans (by decide), fun i => ?_⟩,
    by decide, by decide, by decide, by decide, fun out hout => ?_⟩
  · have hi := hext_enc i
    by_cases h : i.val < 2
    · exact encryptsLimb_mono (by decide : 2 ≤ _) (by simpa only [h, ↓reduceIte] using hi)
    · simpa only [h, OfNat.ofNat_ne_zero, ↓reduceIte] using hi
  · have hb := signedOfDigits_bounds (by decide : 1 ≤ 1) (by decide : 2 ∣ 4) out hout
    omega

end Cslib.Crypto.RLWE.TFHE
