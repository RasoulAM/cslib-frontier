/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TFHE Public Functional Key-Switching and Direct LWE Packing

Formalizes function-independent public functional key-switching (`PubFuncKS`) from multiple scalar
LWE ciphertexts to one RLWE ciphertext over `Negacyclic (ZMod q) d`, together with horizontal
coefficient packing and direct CRT-slot packing (background:
[ChillottiGamaGeorgievaIzabachene2017], [ChillottiGamaGeorgievaIzabachene2016],
[GentrySahaiWaters2013]):

1. **Function-independent key bundle** (`PubFuncKSKey`, `IsPubFuncKSK`, `pubFuncKSKeyEncrypt`,
   `isPubFuncKSK_pubFuncKSKeyEncrypt`): stores `n` base-`2 ^ b` RLWE key-switching keys encrypting
   `s_in i • 1` under `S`, reusable across arbitrary public `ZMod q`-linear maps and arities `p`.
2. **Materialized public functional key-switching** (`pubFuncKeySwitch`,
   `pubFuncKeySwitch_phase_and_noise_le`, `pubFuncKeySwitchLinear`): pre-aggregates
   `∑ k, (cts k).mask i • f k` and `∑ k, (cts k).body • f k` via `materializePoly` and folds
   `keySwitch` with `materializeCiphertext` into an RLWE ciphertext of phase
   `(∑ k, (cts k).phase s_in • f k) + castPoly e_out`, with key-switching noise bound
   `n * ℓ * d * (2 ^ b - 1) * B_ks` independent of `p`.
3. **Horizontal coefficient packing** (`lwePackPubFuncKS`, `lwePackPubFuncKS_phase_and_noise_le`,
   `lwePackPubFuncKS_decode_correct`): specializes `f k = X^k` for `p ≤ d`, packing `p` LWE
   ciphertexts into coefficients `0, ..., p - 1` of one RLWE ciphertext with zero automorphism keys
   and zero tree depth, plus coefficientwise `ZMod.modulusSwitch` recovery.
4. **Direct LWE-to-CRT-slot packing** (`slotBasisPoly`, `lwePackSlotsPubFuncKS`,
   `bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS`): specializes `f` to centered-lifted
   `SlotBatching.batchEquiv` basis polynomials, directly producing a BFV ciphertext whose
   `SlotBatching.batchEquiv` decryption recovers `u row col` in every SIMD slot for `t ∣ q`.

## Scope

All results are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
`Negacyclic (ZMod q) d`, with zero `noncomputable` definitions, no sampling laws, no security
reductions, no circular-security assumptions, and no runtime claims. Compared with
`CslibFrontier/Crypto/Computational/RLWE/TFHE/CircuitBootstrap.lean` (whose `PrivFuncKSKey` commits
to a fixed secret target polynomial using `n + 1` keys), `PubFuncKSKey` uses `n` keys independent
of the public map `f`; compared with automorphism-based tree packing (which uses `m` automorphism
keys, tree depth `m`, and message gain `2 ^ m`), `lwePackPubFuncKS` uses zero automorphism keys
and unit message gain, while `n * ℓ * d * (2 ^ b - 1) * B_ks` tracks only the key-switching error
(any input ciphertext noise propagates linearly through `∑ k, e_in k • f k`).
`pubFuncKeySwitch_phase_and_noise_le`, `pubFuncKeySwitchLinear`, and
`lwePackPubFuncKS_phase_and_noise_le` guard `hq_pos`, `hq_decomp`, `hpksk`, and `he` on
`n ≠ 0 → p ≠ 0 →` (no unguarded `[NeZero q]`), and `lwePackPubFuncKS_decode_correct` guards
`hq_decomp`, `hpksk`, and `he` on `n ≠ 0 → p ≠ 0 →` while deriving `0 < q` from `hdec`.
`bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS`
requires `1 ≤ m`, prime `t`, a primitive `2 * 2 ^ m`-th root `ζ : ZMod t`, and `t ∣ q` (so
`q % t = 0`), guarding `hq_decomp`, `hpksk`, and `he` on `n ≠ 0 →` and deriving `0 < q` from the
decryption budget.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.PubFuncKSKey`, `Cslib.Crypto.RLWE.TFHE.IsPubFuncKSK`,
  `Cslib.Crypto.RLWE.TFHE.pubFuncKSKeyEncrypt`: function-independent `n`-key bundle, validity
  predicate, and constructor built on `Cslib.Crypto.RLWE.kskEncrypt`.
* `Cslib.Crypto.RLWE.TFHE.pubFuncKeySwitch`: materialized multi-input public functional
  key-switching operator with `p`-independent key-switching `ℓ_∞` noise bound
  `n * ℓ * d * (2 ^ b - 1) * B_ks`.
* `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKS`: horizontal `LWE → RLWE` coefficient packing using
  `negacyclicMonomial`.
* `Cslib.Crypto.RLWE.TFHE.slotBasisPoly`, `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKS`:
  centered-lifted `SlotBatching.batchEquiv` basis polynomials and direct `LWE → CRT-slot` packing.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isPubFuncKSK_pubFuncKSKeyEncrypt`: validity of `pubFuncKSKeyEncrypt`.
* `Cslib.Crypto.RLWE.TFHE.pubFuncKeySwitch_phase_and_noise_le`: phase identity and `p`-independent
  `ℓ_∞` noise bound for `pubFuncKeySwitch`, guarded on `n ≠ 0 → p ≠ 0 →`.
* `Cslib.Crypto.RLWE.TFHE.pubFuncKeySwitchLinear`: specialization to any `ZMod q`-linear map
  `L : (Fin p → ZMod q) →ₗ[ZMod q] Negacyclic (ZMod q) d` (inherits joint satisfiability from
  `pubFuncKeySwitch_phase_and_noise_le`).
* `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKS_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKS_decode_correct`: phase identity, noise bound, and
  coefficientwise `ZMod.modulusSwitch` recovery for horizontal coefficient packing (handles
  general `q % t`).
* `Cslib.Crypto.RLWE.TFHE.bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS`: end-to-end BFV
  `SlotBatching.batchEquiv` SIMD decryption correctness for `lwePackSlotsPubFuncKS`, restricted to
  `t ∣ q` (unlike `lwePackPubFuncKS_decode_correct`).

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open scoped BigOperators _root_.Matrix

/-! ### 1. Function-Independent Public Functional Key-Switching Key -/

/-- A function-independent base-`2 ^ b` public functional key-switching key storing `n` RLWE
key-switching keys encrypting `s_in i • 1` under `S`, reusable across arbitrary public linear maps
and input arities `p`. -/
@[ext]
structure PubFuncKSKey (n d q ℓ : ℕ) where
  /-- Key-switching key encrypting `s_in i • 1` under `S` for each coordinate `i : Fin n`. -/
  keys : Fin n → KeySwitchKey d q ℓ

/-- Validity predicate for `PubFuncKSKey`: each `pksk.keys i` is a base-`2 ^ b` RLWE key-switching
key from `s_in i • 1` to `S` with integer error polynomials `e i`. -/
@[expose] def IsPubFuncKSK {n d q ℓ : ℕ} (b : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin n → ZMod q) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ i : Fin n, IsKSK b S (s_in i • 1) (pksk.keys i) (e i)

/-- Construct a `PubFuncKSKey` from masks `a` and integer error polynomials `e` via
`Cslib.Crypto.RLWE.kskEncrypt`. -/
@[expose] def pubFuncKSKeyEncrypt {n d q ℓ : ℕ} (b : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin n → ZMod q) (a : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d) : PubFuncKSKey n d q ℓ :=
  ⟨fun i => kskEncrypt b S (s_in i • 1) (a i) (e i)⟩

/-- `pubFuncKSKeyEncrypt` satisfies `IsPubFuncKSK` unconditionally. -/
theorem isPubFuncKSK_pubFuncKSKeyEncrypt {n d q ℓ : ℕ} (b : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin n → ZMod q) (a : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d) :
    IsPubFuncKSK b S s_in (pubFuncKSKeyEncrypt b S s_in a e) e :=
  fun i => isKSK_kskEncrypt b S (s_in i • 1) (a i) (e i)

/-! ### 2. Materialized Public Functional Key-Switching -/

/-- Multi-input public functional key-switching (`PubFuncKS`): pre-aggregates
`b̃ = ∑ k, (cts k).body • f k` and `ã_i = ∑ k, (cts k).mask i • f k` using `materializePoly` and
accumulates `keySwitch b ℓ (pksk.keys i) ⟨ã_i, 0⟩` with `materializeCiphertext` into an RLWE
ciphertext encrypting `∑ k, (cts k).phase s_in • f k` under `S`. -/
@[expose] def pubFuncKeySwitch {n d q ℓ p : ℕ} (b : ℕ) (pksk : PubFuncKSKey n d q ℓ)
    (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) :
    Ciphertext d q :=
  let ctsVec := Vector.ofFn fun k => materializeLWECt (cts k)
  let fVec := Vector.ofFn fun k => materializePoly (f k)
  let bAgg := materializePoly (∑ k : Fin p, (ctsVec.get k).body • fVec.get k)
  Fin.foldl n
    (fun acc i =>
      let aAgg := materializePoly (∑ k : Fin p, (ctsVec.get k).mask i • fVec.get k)
      materializeCiphertext (acc + keySwitch b ℓ (pksk.keys i) ⟨aAgg, 0⟩))
    ⟨0, bAgg⟩

private theorem phase_foldl_pubFuncKS {n d q ℓ p B_ks : ℕ} [NeZero q] (b : ℕ)
    (hq_decomp : q ≤ 2 ^ (ℓ * b)) (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q)
    (pksk : PubFuncKSKey n d q ℓ) (e : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpksk : IsPubFuncKSK b S s_in pksk e) (he : ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) (t : ℕ) (ht : t ≤ n) :
    let step : Ciphertext d q → Fin n → Ciphertext d q := fun acc i =>
      let aAgg := materializePoly (∑ k : Fin p, (cts k).mask i • f k)
      materializeCiphertext (acc + keySwitch b ℓ (pksk.keys i) ⟨aAgg, 0⟩)
    let init : Ciphertext d q := ⟨0, materializePoly (∑ k : Fin p, (cts k).body • f k)⟩
    ∃ e_acc : Negacyclic ℤ d,
      (Fin.foldl t (fun acc (i : Fin t) => step acc ⟨i.val, i.isLt.trans_le ht⟩) init).phase S =
        (∑ k : Fin p, (cts k).body • f k) -
          (∑ i : Fin t, s_in ⟨i.val, i.isLt.trans_le ht⟩ •
            ∑ k : Fin p, (cts k).mask ⟨i.val, i.isLt.trans_le ht⟩ • f k) + castPoly e_acc ∧
      ∀ r : Fin d, |e_acc.coeffs r| ≤ (t * (ℓ * d * (2 ^ b - 1) * B_ks) : ℕ) := by
  induction t with
  | zero =>
    refine ⟨0, ?_, fun _ => by simp⟩
    simp [Ciphertext.phase, materializePoly_eq]
  | succ t ih =>
    obtain ⟨e_prev, hph_prev, hbd_prev⟩ := ih (Nat.le_of_succ_le ht)
    let idx : Fin n := ⟨t, ht⟩
    let aAgg := ∑ k : Fin p, (cts k).mask idx • f k
    have hks := phase_keySwitch_noise_le b ℓ B_ks hq_decomp S (s_in idx • 1)
      (pksk.keys idx) (e idx) (hpksk idx) (he idx) ⟨aAgg, 0⟩
    let e_step := polyDecomp b ℓ aAgg ⬝ᵥ e idx
    refine ⟨e_prev - e_step, ?_, fun r => ?_⟩
    · rw [Fin.foldl_succ_last]
      change (materializeCiphertext
          (Fin.foldl t (fun acc (i : Fin t) =>
            let aAgg' := materializePoly (∑ k : Fin p,
              (cts k).mask ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩ • f k)
            materializeCiphertext (acc + keySwitch b ℓ
              (pksk.keys ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩) ⟨aAgg', 0⟩))
            ⟨0, materializePoly (∑ k : Fin p, (cts k).body • f k)⟩ +
          keySwitch b ℓ (pksk.keys idx) ⟨materializePoly aAgg, 0⟩)).phase S = _
      rw [materializeCiphertext_eq, Ciphertext.phase_add, hph_prev, materializePoly_eq, hks.1,
        Ciphertext.phase, zero_sub, mul_smul_comm, mul_one, Fin.sum_univ_castSucc, map_sub]
      simp only [Fin.val_castSucc, Fin.val_last]
      abel
    · rw [Negacyclic.coeffs_sub, Pi.sub_apply]
      have hcast : ((t + 1) * (ℓ * d * (2 ^ b - 1) * B_ks) : ℕ) =
          (t * (ℓ * d * (2 ^ b - 1) * B_ks) : ℕ) + (ℓ * d * (2 ^ b - 1) * B_ks : ℕ) := by
        ring
      rw [hcast, Nat.cast_add]
      exact (abs_sub _ _).trans (add_le_add (hbd_prev r) (hks.2 r))

/-- **Phase identity and `p`-independent noise bound for `pubFuncKeySwitch`**: guards `hq_pos`,
`hq_decomp`, `hpksk`, and `he` on `n ≠ 0 → p ≠ 0 →` (at `n = 0` no key-switching steps run, and at
`p = 0` every aggregated mask is `0` so `keySwitch` returns `0` for every `q`, including
`q = 0`). -/
theorem pubFuncKeySwitch_phase_and_noise_le {n d q ℓ p B_ks : ℕ} (b : ℕ)
    (hq_pos : n ≠ 0 → p ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → p ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpksk : n ≠ 0 → p ≠ 0 → IsPubFuncKSK b S s_in pksk e)
    (he : n ≠ 0 → p ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) :
    ∃ e_out : Negacyclic ℤ d,
      (pubFuncKeySwitch b pksk cts f).phase S =
        (∑ k : Fin p, (cts k).phase s_in • f k) + castPoly e_out ∧
      ∀ r : Fin d, |e_out.coeffs r| ≤ ((n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
  have hcts_vec : (Vector.ofFn fun k => materializeLWECt (cts k)).get = cts :=
    funext fun k => (Vector.getElem_ofFn k.isLt).trans (materializeLWECt_eq (cts k))
  have hf_vec : (Vector.ofFn fun k => materializePoly (f k)).get = f :=
    funext fun k => (Vector.getElem_ofFn k.isLt).trans (materializePoly_eq (f k))
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_, fun _ => by simp⟩
    simp only [pubFuncKeySwitch, hcts_vec, Fin.foldl_zero, Ciphertext.phase, LWECiphertext.phase,
      materializePoly_eq, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, zero_mul,
      map_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun p : Negacyclic (ZMod q) d => (cts k).body • p) (Vector.getElem_ofFn k.isLt)
  by_cases hp : p = 0
  · subst hp
    have hzero : ∀ k (hk : k ≤ n),
        Fin.foldl k (fun acc (i : Fin k) =>
          materializeCiphertext (acc + keySwitch b ℓ (pksk.keys ⟨i.val, i.isLt.trans_le hk⟩)
            (0 : Ciphertext d q))) 0 = 0 := fun k hk => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hk),
          show keySwitch b ℓ (pksk.keys ⟨k, hk⟩) (0 : Ciphertext d q) = 0 by
            ext <;> simp [keySwitch, keySwitchWith], materializeCiphertext_eq]
        ext <;> simp
    refine ⟨0, ?_, fun _ => by
      simpa only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero] using Int.natCast_nonneg _⟩
    have hz : pubFuncKeySwitch b pksk cts f = 0 := by
      unfold pubFuncKeySwitch
      simp only [Finset.univ_eq_empty, Finset.sum_empty, materializePoly_eq]
      exact hzero n le_rfl
    simp [hz]
  have : NeZero q := ⟨(hq_pos hn hp).ne'⟩
  obtain ⟨e_out, hph, hbd⟩ := phase_foldl_pubFuncKS b (hq_decomp hn hp) S s_in pksk e
    (hpksk hn hp) (he hn hp) cts f n le_rfl
  refine ⟨e_out, ?_, fun r => (hbd r).trans_eq (congrArg Nat.cast (by ring))⟩
  have hlin : (∑ k : Fin p, (cts k).body • f k) -
      (∑ i : Fin n, s_in i • ∑ k : Fin p, (cts k).mask i • f k) =
      ∑ k : Fin p, (cts k).phase s_in • f k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [LWECiphertext.phase, dotProduct, sub_smul, Finset.sum_smul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [mul_comm])
  rw [show (pubFuncKeySwitch b pksk cts f).phase S = _ by
    simpa only [pubFuncKeySwitch, hcts_vec, hf_vec] using hph, hlin]

/-- Specialization of `pubFuncKeySwitch_phase_and_noise_le` to an arbitrary `ZMod q`-linear map
`L : (Fin p → ZMod q) →ₗ[ZMod q] Negacyclic (ZMod q) d`, setting `f k := L (Pi.single k 1)`. -/
theorem pubFuncKeySwitchLinear {n d q ℓ p B_ks : ℕ} (b : ℕ)
    (hq_pos : n ≠ 0 → p ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → p ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpksk : n ≠ 0 → p ≠ 0 → IsPubFuncKSK b S s_in pksk e)
    (he : n ≠ 0 → p ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin p → LWECiphertext n q)
    (L : (Fin p → ZMod q) →ₗ[ZMod q] Negacyclic (ZMod q) d) :
    ∃ e_out : Negacyclic ℤ d,
      (pubFuncKeySwitch b pksk cts (fun k => L (Pi.single k 1))).phase S =
        L (fun k => (cts k).phase s_in) + castPoly e_out ∧
      ∀ r : Fin d, |e_out.coeffs r| ≤ ((n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
  obtain ⟨e_out, hph, hbd⟩ := pubFuncKeySwitch_phase_and_noise_le b hq_pos hq_decomp S s_in
    pksk e hpksk he cts (fun k => L (Pi.single k 1))
  refine ⟨e_out, ?_, hbd⟩
  have hsum : (∑ k : Fin p, (cts k).phase s_in • L (Pi.single k 1)) =
      L (fun k => (cts k).phase s_in) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    exact (pi_eq_sum_univ' (fun k => (cts k).phase s_in)).symm
  rwa [hsum] at hph

/-! ### 3. Application 1: Horizontal LWE-to-RLWE Coefficient Packing -/

/-- Horizontal `LWE → RLWE` coefficient packing via `pubFuncKeySwitch`: packs `p` scalar LWE
ciphertexts into coefficients `0, ..., p - 1` of one RLWE ciphertext (zero automorphism keys, zero
tree depth). -/
@[expose] def lwePackPubFuncKS {n d q ℓ p : ℕ} (b : ℕ) (pksk : PubFuncKSKey n d q ℓ)
    (cts : Fin p → LWECiphertext n q) : Ciphertext d q :=
  pubFuncKeySwitch b pksk cts fun k => negacyclicMonomial k.val

/-- Coefficientwise phase identity and `p`-independent `ℓ_∞` noise bound for `lwePackPubFuncKS`
when `p ≤ d` (guards `hq_pos`, `hq_decomp`, `hpksk`, and `he` on `n ≠ 0 → p ≠ 0 →`). -/
theorem lwePackPubFuncKS_phase_and_noise_le {n d q ℓ p B_ks : ℕ} (b : ℕ) (hp : p ≤ d)
    (hq_pos : n ≠ 0 → p ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → p ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpksk : n ≠ 0 → p ≠ 0 → IsPubFuncKSK b S s_in pksk e)
    (he : n ≠ 0 → p ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin p → LWECiphertext n q) :
    ∃ e_out : Negacyclic ℤ d,
      (∀ r : Fin d,
        ((lwePackPubFuncKS b pksk cts).phase S).coeffs r =
          (if hr : r.val < p then (cts ⟨r.val, hr⟩).phase s_in else 0) +
            (castPoly e_out).coeffs r) ∧
      ∀ r : Fin d, |e_out.coeffs r| ≤ ((n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
  obtain ⟨e_out, hph, hbd⟩ := pubFuncKeySwitch_phase_and_noise_le b hq_pos hq_decomp S s_in
    pksk e hpksk he cts (fun k => negacyclicMonomial k.val)
  refine ⟨e_out, fun r => ?_, hbd⟩
  have hr_eq := congrArg (fun x => x.coeffs r) hph
  simp only [lwePackPubFuncKS, hr_eq, Negacyclic.coeffs_add, Negacyclic.coeffs_sum,
    Negacyclic.coeffs_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coeffs_negacyclicMonomial]
  congr 1
  by_cases hlt : r.val < p
  · rw [dite_eq_left hlt, Finset.sum_eq_single ⟨r.val, hlt⟩]
    · have hk : r.val < d := lt_of_lt_of_le hlt hp
      simp [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
    · intro k _ hk
      have hkd : k.val < d := lt_of_lt_of_le k.isLt hp
      have hne : k.val ≠ r.val := fun h => hk (Fin.ext h)
      simp [Nat.mod_eq_of_lt hkd, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hlt]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hkd : k.val < d := lt_of_lt_of_le k.isLt hp
    have hne : k.val ≠ r.val := by omega
    simp [Nat.mod_eq_of_lt hkd, hne]

/-- Coefficientwise `ZMod.modulusSwitch` recovery for `lwePackPubFuncKS`: if `cts k` encrypts
`⌊q / t⌋ * (μ k).val + e_in k` with `|e_in k| ≤ B_in` and `p ≤ d`, then switching every packed
coefficient modulo `t` recovers `μ r` for `r < p` and `0` for `r ≥ p` (deriving `0 < q` from
`hdec`). -/
theorem lwePackPubFuncKS_decode_correct {n d q ℓ p t B_ks B_in : ℕ} [NeZero t] (b : ℕ)
    (hp : p ≤ d) (hq_decomp : n ≠ 0 → p ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hpksk : n ≠ 0 → p ≠ 0 → IsPubFuncKSK b S s_in pksk e)
    (he : n ≠ 0 → p ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin p → LWECiphertext n q) (μ : Fin p → ZMod t) (e_in : Fin p → ℤ)
    (hphase_in : ∀ k : Fin p,
      (cts k).phase s_in = ((((q / t : ℕ) : ℤ) * ((μ k).val : ℤ) + e_in k : ℤ) : ZMod q))
    (he_in : ∀ k : Fin p, |e_in k| ≤ B_in)
    (hdec : 2 * (t * (B_in + n * ℓ * d * (2 ^ b - 1) * B_ks) + (q % t) * (t - 1)) < q)
    (r : Fin d) :
    ZMod.modulusSwitch t (((lwePackPubFuncKS b pksk cts).phase S).coeffs r) =
      if hr : r.val < p then μ ⟨r.val, hr⟩ else 0 := by
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hdec
  obtain ⟨e_out, hph, hbd⟩ := lwePackPubFuncKS_phase_and_noise_le b hp (fun _ _ => hq_pos)
    hq_decomp S s_in pksk e hpksk he cts
  rw [hph r, coeffs_mapPoly, Int.coe_castRingHom]
  by_cases hlt : r.val < p
  · rw [dite_eq_left hlt, dite_eq_left hlt, hphase_in ⟨r.val, hlt⟩]
    have hE : |e_in ⟨r.val, hlt⟩ + e_out.coeffs r| ≤
        ((B_in + n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
      push_cast
      exact (abs_add_le _ _).trans (add_le_add (he_in ⟨r.val, hlt⟩) (hbd r))
    have hsum : ((((q / t : ℕ) : ℤ) * ((μ ⟨r.val, hlt⟩).val : ℤ) + e_in ⟨r.val, hlt⟩ : ℤ) :
          ZMod q) + (e_out.coeffs r : ZMod q) =
        ((((q / t : ℕ) : ℤ) * ((μ ⟨r.val, hlt⟩).val : ℤ) +
          (e_in ⟨r.val, hlt⟩ + e_out.coeffs r) : ℤ) : ZMod q) := by
      push_cast
      ring
    rw [hsum]
    exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hE (by linarith [hdec])
  · rw [dite_eq_right hlt, dite_eq_right hlt, zero_add]
    have hE : |e_out.coeffs r| ≤ ((B_in + n * ℓ * d * (2 ^ b - 1) * B_ks : ℕ) : ℤ) :=
      (hbd r).trans (Int.ofNat_le.mpr (Nat.le_add_left _ _))
    have h0 : (e_out.coeffs r : ZMod q) =
        ((((q / t : ℕ) : ℤ) * (0 : ℤ) + e_out.coeffs r : ℤ) : ZMod q) := by simp
    rw [h0, ZMod.modulusSwitch_scale_add_eq (by simp : |(0 : ℤ)| ≤ (t - 1 : ℕ)) hE hdec,
      Int.cast_zero]

/-! ### 4. Application 2: Direct LWE-to-CRT-Slot Packing -/

/-- Centered integer lift of the `SlotBatching.batchEquiv` indicator polynomial for slot
`(row, col)` (for `t ≠ 0`, every coefficient has magnitude at most `t / 2`). Public so that
`lwePackSlotsPubFuncKS`'s `@[expose]` body elaborates downstream. -/
@[expose] def slotBasisPoly {m t : ℕ} (ζ : ZMod t) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    Negacyclic ℤ (2 ^ m) :=
  let target := slotIndex m row col
  materializePoly (centerLiftPoly (negacyclicInvEval ζ fun j => if j = target then 1 else 0))

private theorem slotBasisPoly_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    slotBasisPoly ζ row col =
      centerLiftPoly ((batchEquiv hm ζ hprim).symm
        fun r c => if r = row ∧ c = col then 1 else 0) := by
  simp only [slotBasisPoly, materializePoly_eq, batchEquiv_symm_apply]
  congr 2
  funext j
  have hiff : (((slotIndexEquiv hm).symm j).1 = row ∧ ((slotIndexEquiv hm).symm j).2 = col) ↔
      j = slotIndex m row col := by
    constructor
    · rintro ⟨hr, hc⟩
      have h := congrArg (slotIndexEquiv hm)
        (show (slotIndexEquiv hm).symm j = (row, col) from Prod.ext hr hc)
      simpa only [Equiv.apply_symm_apply, slotIndexEquiv_apply] using h
    · rintro rfl
      have h : (slotIndexEquiv hm).symm (slotIndex m row col) = (row, col) := by
        rw [← slotIndexEquiv_apply hm (row, col)]
        exact (slotIndexEquiv hm).symm_apply_apply (row, col)
      simp only [h, and_self]
  exact if_congr hiff.symm rfl rfl

/-- Direct `LWE → CRT-slot` packing via a single `pubFuncKeySwitch` call using
`slotBasisPoly` images over `SlotBatching.slotIndexEquiv hm`. -/
@[expose] def lwePackSlotsPubFuncKS {m n t q ℓ : ℕ} (hm : 1 ≤ m) (ζ : ZMod t) (b : ℕ)
    (pksk : PubFuncKSKey n (2 ^ m) q ℓ)
    (cts : Fin 2 → Fin (2 ^ m / 2) → LWECiphertext n q) : Ciphertext (2 ^ m) q :=
  pubFuncKeySwitch b pksk
    (fun idx =>
      let rc := (slotIndexEquiv hm).symm idx
      cts rc.1 rc.2)
    (fun idx =>
      let rc := (slotIndexEquiv hm).symm idx
      castPoly (slotBasisPoly ζ rc.1 rc.2))

private theorem castPoly_sum_slotBasisPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    castPoly (q := t)
        (∑ idx : Fin (2 ^ m),
          let rc := (slotIndexEquiv hm).symm idx
          ((u rc.1 rc.2).val : ℤ) • slotBasisPoly ζ rc.1 rc.2) =
      (batchEquiv hm ζ hprim).symm u := by
  apply (batchEquiv hm ζ hprim).injective
  rw [RingEquiv.apply_symm_apply]
  funext r c
  simp only [map_sum, Finset.sum_apply, slotBasisPoly_eq hm ζ hprim, map_zsmul,
    castPoly_centerLiftPoly, Pi.smul_apply, RingEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single (slotIndexEquiv hm (r, c))]
  · rw [show (slotIndexEquiv hm).symm (slotIndexEquiv hm (r, c)) = (r, c) from
      (slotIndexEquiv hm).symm_apply_apply (r, c)]
    simp only [and_self, ↓reduceIte, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
  · intro idx _ hne
    have hrc : ¬ (r = ((slotIndexEquiv hm).symm idx).1 ∧
        c = ((slotIndexEquiv hm).symm idx).2) := fun ⟨hr, hc⟩ =>
      hne (by
        have h := congrArg (slotIndexEquiv hm)
          (show (slotIndexEquiv hm).symm idx = (r, c) from Prod.ext hr.symm hc.symm)
        simpa only [Equiv.apply_symm_apply] using h)
    rw [ite_eq_right hrc, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Direct `LWE → CRT-slot` BFV decryption correctness**: for `1 ≤ m`, prime `t`, primitive
`2 * 2 ^ m`-th root `ζ : ZMod t`, and `t ∣ q` (so `q % t = 0`), one `lwePackSlotsPubFuncKS` call
directly produces a BFV ciphertext whose `SlotBatching.batchEquiv` decryption recovers `u` across
every SIMD slot (guarding `hq_decomp`, `hpksk`, and `he` on `n ≠ 0 →` and deriving `0 < q` from
`hdec`). -/
theorem bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS {m n t q ℓ B_ks B_in : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hdvd : t ∣ q) (b : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ZMod q)
    (pksk : PubFuncKSKey n (2 ^ m) q ℓ) (e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hpksk : n ≠ 0 → IsPubFuncKSK b S s_in pksk e)
    (he : n ≠ 0 → ∀ i j r, |(e i j).coeffs r| ≤ B_ks)
    (cts : Fin 2 → Fin (2 ^ m / 2) → LWECiphertext n q)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_in : Fin 2 → Fin (2 ^ m / 2) → ℤ)
    (hphase_in : ∀ row col,
      (cts row col).phase s_in =
        (((BFV.delta q t : ℤ) * ((u row col).val : ℤ) + e_in row col : ℤ) : ZMod q))
    (he_in : ∀ row col, |e_in row col| ≤ B_in)
    (hdec : 2 * (t * (2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks)) < q) :
    batchEquiv hm ζ hprim
        (BFV.decrypt t S (lwePackSlotsPubFuncKS hm ζ b pksk cts)) = u := by
  have hq_pos : 0 < q := Nat.zero_lt_of_lt hdec
  obtain ⟨e_ks, hph, hbd_ks⟩ := pubFuncKeySwitch_phase_and_noise_le b (fun _ _ => hq_pos)
    (fun hn _ => hq_decomp hn) S s_in pksk e (fun hn _ => hpksk hn) (fun hn _ => he hn)
    (fun idx =>
      let rc := (slotIndexEquiv hm).symm idx
      cts rc.1 rc.2)
    (fun idx =>
      let rc := (slotIndexEquiv hm).symm idx
      castPoly (slotBasisPoly ζ rc.1 rc.2))
  let m_int : Negacyclic ℤ (2 ^ m) :=
    ∑ idx : Fin (2 ^ m),
      let rc := (slotIndexEquiv hm).symm idx
      ((u rc.1 rc.2).val : ℤ) • slotBasisPoly ζ rc.1 rc.2
  let v_tot : Negacyclic ℤ (2 ^ m) :=
    (∑ idx : Fin (2 ^ m),
      let rc := (slotIndexEquiv hm).symm idx
      e_in rc.1 rc.2 • slotBasisPoly ζ rc.1 rc.2) + e_ks
  have hph_bfv : (lwePackSlotsPubFuncKS hm ζ b pksk cts).phase S =
      castPoly ((BFV.delta q t : ℤ) • m_int + v_tot) := by
    rw [show (lwePackSlotsPubFuncKS hm ζ b pksk cts).phase S = _ from hph]
    simp only [m_int, v_tot, hphase_in, map_add, map_sum, Finset.smul_sum,
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    ext r
    simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, coeffs_mapPoly,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.coe_castRingHom]
    ring
  have hmod : q % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hdec_int : BFV.decrypt t S (lwePackSlotsPubFuncKS hm ζ b pksk cts) =
      castPoly (q := t) m_int := by
    refine BFV.decrypt_correct_int S _ m_int v_tot hph_bfv fun r => ?_
    have hv_in : |(∑ idx : Fin (2 ^ m),
        let rc := (slotIndexEquiv hm).symm idx
        e_in rc.1 rc.2 • slotBasisPoly ζ rc.1 rc.2).coeffs r| ≤
        (2 ^ m * (t / 2) * B_in : ℕ) := by
      refine (Negacyclic.abs_sum_coeffs_le Finset.univ _ r
        (B := fun _ => ((t / 2 : ℕ) : ℤ) * (B_in : ℤ)) fun idx _ => ?_).trans_eq ?_
      · rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
        rw [slotBasisPoly_eq hm ζ hprim]
        exact mul_le_mul (abs_centerLiftPoly_le _ r) (he_in _ _) (abs_nonneg _)
          (Int.natCast_nonneg _)
      · simp [Nat.cast_mul, mul_assoc]
    have hv_tot : |v_tot.coeffs r| ≤
        ((2 ^ m * (t / 2) * B_in + n * ℓ * 2 ^ m * (2 ^ b - 1) * B_ks : ℕ) : ℤ) := by
      rw [show v_tot = _ from rfl, Negacyclic.coeffs_add, Pi.add_apply]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add hv_in (hbd_ks r))
    rw [hmod, Nat.cast_zero, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_tot (Int.natCast_nonneg t))
      (by decide : (0 : ℤ) ≤ 2)).trans_lt (by exact_mod_cast hdec)
  rw [hdec_int, castPoly_sum_slotBasisPoly hm ζ hprim u, RingEquiv.apply_symm_apply]

/-! ### 5. Non-Vacuous Active and Boundary Witnesses -/

-- Witness W1: active `n = 2, p = 4, m = 2, d = 4, t = 17, q = 17 * 2 ^ 16, b = 5, ℓ = 5`,
-- distinct nonzero `s_in`, `S`, non-constant `u`, nonzero `e_in` (`B_in = 3`) and `e_ks`
-- (`B_ks = 2`), exercising `lwePackPubFuncKS_decode_correct` and
-- `bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS`.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 17 * 2 ^ 16
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let s_in : Fin 2 → ZMod q := ![3, -2]
    let S : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 2, 0]
    let a : Fin 2 → Fin 5 → Negacyclic (ZMod q) (2 ^ 2) :=
      fun i j => Negacyclic.ofCoeffs fun r => ((i.val + 3 * j.val + r.val + 1 : ℕ) : ZMod q)
    let e : Fin 2 → Fin 5 → Negacyclic ℤ (2 ^ 2) :=
      fun i j => Negacyclic.ofCoeffs fun r => if (i.val + j.val + r.val) % 2 = 0 then 2 else -1
    let pksk := pubFuncKSKeyEncrypt 5 S s_in a e
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 :=
      fun row col => ((2 * row.val + col.val + 1 : ℕ) : ZMod 17)
    let e_in : Fin 2 → Fin (2 ^ 2 / 2) → ℤ :=
      fun row col => if (row.val + col.val) % 2 = 0 then 3 else -2
    let cts : Fin 2 → Fin (2 ^ 2 / 2) → LWECiphertext 2 q :=
      fun row col =>
        let mask : Fin 2 → ZMod q := ![((row.val + col.val + 1 : ℕ) : ZMod q), 2]
        ⟨mask, mask ⬝ᵥ s_in +
          (((BFV.delta q 17 : ℤ) * ((u row col).val : ℤ) + e_in row col : ℤ) : ZMod q)⟩
    let ctsLin : Fin 4 → LWECiphertext 2 q := fun k =>
      let rc := (slotIndexEquiv (m := 2) (by decide)).symm k
      cts rc.1 rc.2
    let μLin : Fin 4 → ZMod 17 := fun k =>
      let rc := (slotIndexEquiv (m := 2) (by decide)).symm k
      u rc.1 rc.2
    (∀ r : Fin (2 ^ 2),
      ZMod.modulusSwitch 17 (((lwePackPubFuncKS 5 pksk ctsLin).phase S).coeffs r) = μLin r) ∧
    batchEquiv (m := 2) (by decide) 2 hprim
      (BFV.decrypt 17 S (lwePackSlotsPubFuncKS (by decide) (2 : ZMod 17) 5 pksk cts)) = u := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  let q := 17 * 2 ^ 16
  let s_in : Fin 2 → ZMod q := ![3, -2]
  let S : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 2, 0]
  let a : Fin 2 → Fin 5 → Negacyclic (ZMod q) (2 ^ 2) :=
    fun i j => Negacyclic.ofCoeffs fun r => ((i.val + 3 * j.val + r.val + 1 : ℕ) : ZMod q)
  let e : Fin 2 → Fin 5 → Negacyclic ℤ (2 ^ 2) :=
    fun i j => Negacyclic.ofCoeffs fun r => if (i.val + j.val + r.val) % 2 = 0 then 2 else -1
  let pksk := pubFuncKSKeyEncrypt 5 S s_in a e
  have hpksk : IsPubFuncKSK 5 S s_in pksk e := isPubFuncKSK_pubFuncKSKeyEncrypt 5 S s_in a e
  have he : ∀ i j r, |(e i j).coeffs r| ≤ (2 : ℕ) := fun i j r => by
    dsimp only [e, Negacyclic.ofCoeffs_coeffs]
    split_ifs <;> norm_num
  have hph_in : ∀ (row : Fin 2) (col : Fin (2 ^ 2 / 2)),
      ((⟨![((row.val + col.val + 1 : ℕ) : ZMod q), 2],
        (![((row.val + col.val + 1 : ℕ) : ZMod q), 2] : Fin 2 → ZMod q) ⬝ᵥ s_in +
          (((BFV.delta q 17 : ℤ) * (((2 * row.val + col.val + 1 : ℕ) : ZMod 17).val : ℤ) +
            (if (row.val + col.val) % 2 = 0 then 3 else -2) : ℤ) : ZMod q)⟩ :
          LWECiphertext 2 q).phase s_in) =
        (((BFV.delta q 17 : ℤ) * (((2 * row.val + col.val + 1 : ℕ) : ZMod 17).val : ℤ) +
          (if (row.val + col.val) % 2 = 0 then 3 else -2) : ℤ) : ZMod q) := fun _ _ => by
    simp [LWECiphertext.phase]
  have he_in : ∀ (row : Fin 2) (col : Fin (2 ^ 2 / 2)),
      |if (row.val + col.val) % 2 = 0 then (3 : ℤ) else -2| ≤ (3 : ℕ) := fun _ _ => by
    split_ifs <;> norm_num
  constructor
  · intro r
    refine (lwePackPubFuncKS_decode_correct (B_ks := 2) (B_in := 3) (t := 17) 5 le_rfl
      (fun _ _ => by decide) S s_in pksk e (fun _ _ => hpksk) (fun _ _ => he)
      _ _ (fun k => let rc := (slotIndexEquiv (m := 2) (by decide)).symm k
        if (rc.1.val + rc.2.val) % 2 = 0 then 3 else -2)
      (fun _ => hph_in _ _) (fun _ => he_in _ _) (by decide) r).trans ?_
    simp
  · exact bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS (B_ks := 2) (B_in := 3) (by decide) 2
      hprim (dvd_mul_right 17 _) 5 (fun _ => by decide) S s_in pksk e (fun _ => hpksk) (fun _ => he)
      _ _ _ hph_in he_in (by decide)

-- Witness W2: degenerate boundaries (`n = 0, p = 1, q = 0`, `n = 1, p = 0, q = 0`, and `n = 0` /
-- `p = 0` with `q = 2 ^ 16, b = 0, ℓ = 0`), counterexamples at `n = 1, p = 1, b = 0, ℓ = 0`
-- showing `hq_pos` (`q = 0`) and `hq_decomp` (`q = 2 ^ 16`) are necessary when `n ≠ 0 ∧ p ≠ 0`,
-- and `lwePackSlotsPubFuncKS` at `n = 0, m = 1, t = 5, q = 5 * 2 ^ 4, b = 0, ℓ = 0`.
private example (pksk₀ : PubFuncKSKey 0 1 0 0) (pksk₁ : PubFuncKSKey 1 1 0 0)
    (pksk₀' : PubFuncKSKey 0 1 (2 ^ 16) 0) (pksk₁' : PubFuncKSKey 1 1 (2 ^ 16) 0)
    (pkskS : PubFuncKSKey 0 (2 ^ 1) (5 * 2 ^ 4) 0)
    (cts₁ : Fin 1 → LWECiphertext 0 0) (cts₀ : Fin 0 → LWECiphertext 1 0)
    (cts₁' : Fin 1 → LWECiphertext 0 (2 ^ 16)) (cts₀' : Fin 0 → LWECiphertext 1 (2 ^ 16))
    (f₁ : Fin 1 → Negacyclic (ZMod 0) 1) (f₀ : Fin 0 → Negacyclic (ZMod 0) 1)
    (f₁' : Fin 1 → Negacyclic (ZMod (2 ^ 16)) 1) (f₀' : Fin 0 → Negacyclic (ZMod (2 ^ 16)) 1) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    (∃ e_out, (pubFuncKeySwitch 0 pksk₀ cts₁ f₁).phase 0 =
        (∑ k, (cts₁ k).phase Fin.elim0 • f₁ k) + castPoly e_out) ∧
    (∃ e_out, (pubFuncKeySwitch 0 pksk₁ cts₀ f₀).phase 0 =
        (∑ k, (cts₀ k).phase 0 • f₀ k) + castPoly e_out) ∧
    (∃ e_out, (pubFuncKeySwitch 0 pksk₀' cts₁' f₁').phase 0 =
        (∑ k, (cts₁' k).phase Fin.elim0 • f₁' k) + castPoly e_out) ∧
    (∃ e_out, (pubFuncKeySwitch 0 pksk₁' cts₀' f₀').phase 0 =
        (∑ k, (cts₀' k).phase 0 • f₀' k) + castPoly e_out) ∧
    ¬ (∃ e_out : Negacyclic ℤ 1,
        (pubFuncKeySwitch (p := 1) 0 pksk₁ (fun _ => ⟨![1], 0⟩) (fun _ => 1)).phase 1 =
          (∑ k : Fin 1, (⟨![1], 0⟩ : LWECiphertext 1 0).phase ![1] • (1 : Negacyclic _ 1)) +
            castPoly e_out ∧
        ∀ r : Fin 1, |e_out.coeffs r| ≤ ((1 * 0 * 1 * (2 ^ 0 - 1) * 0 : ℕ) : ℤ)) ∧
    ¬ (∃ e_out : Negacyclic ℤ 1,
        (pubFuncKeySwitch (p := 1) 0 pksk₁' (fun _ => ⟨![1], 0⟩) (fun _ => 1)).phase 1 =
          (∑ k : Fin 1, (⟨![1], 0⟩ : LWECiphertext 1 (2 ^ 16)).phase ![1] • (1 : Negacyclic _ 1)) +
            castPoly e_out ∧
        ∀ r : Fin 1, |e_out.coeffs r| ≤ ((1 * 0 * 1 * (2 ^ 0 - 1) * 0 : ℕ) : ℤ)) ∧
    batchEquiv (m := 1) le_rfl 2 hprim
      (BFV.decrypt 5 0
        (lwePackSlotsPubFuncKS le_rfl (2 : ZMod 5) 0 pkskS
          (fun _ _ => ⟨Fin.elim0, ((BFV.delta (5 * 2 ^ 4) 5 : ℤ) * 2 : ZMod (5 * 2 ^ 4))⟩))) =
      fun _ _ => (2 : ZMod 5) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hce (q : ℕ) (hne : (0 : ZMod q) ≠ -1) (pk : PubFuncKSKey 1 1 q 0) :
      ¬ (∃ e_out : Negacyclic ℤ 1,
        (pubFuncKeySwitch (p := 1) 0 pk (fun _ => ⟨![1], 0⟩) (fun _ => 1)).phase 1 =
          (∑ k : Fin 1, (⟨![1], 0⟩ : LWECiphertext 1 q).phase ![1] • (1 : Negacyclic _ 1)) +
            castPoly e_out ∧
        ∀ r : Fin 1, |e_out.coeffs r| ≤ ((1 * 0 * 1 * (2 ^ 0 - 1) * 0 : ℕ) : ℤ)) := by
    rintro ⟨e_out, hph, hbd⟩
    have he0 : e_out.coeffs 0 = 0 := abs_nonpos_iff.mp (by simpa using hbd 0)
    have h0 := congrArg (fun p => p.coeffs 0) hph
    have hks0 : keySwitch 0 0 (pk.keys 0) ⟨1, 0⟩ = 0 := by ext <;> simp [keySwitch, keySwitchWith]
    have hg : ∀ {α : Type} (g : Fin 1 → α), (Vector.ofFn g).get 0 = g 0 := fun _ =>
      Vector.getElem_ofFn (by decide)
    have hlhs : (pubFuncKeySwitch (p := 1) 0 pk (fun _ => ⟨![1], 0⟩) (fun _ => 1)).phase 1 = 0 := by
      simp [pubFuncKeySwitch, Fin.foldl_succ, hg, hks0, materializeLWECt_eq, materializePoly_eq,
        materializeCiphertext_eq, Ciphertext.phase]
    rw [hlhs] at h0
    simp only [Fin.sum_univ_one, LWECiphertext.phase, dotProduct, Matrix.cons_val_zero, mul_one,
      zero_sub, neg_smul, one_smul, Negacyclic.coeffs_zero, Negacyclic.coeffs_add,
      Negacyclic.coeffs_neg, Negacyclic.coeffs_one, Pi.add_apply, Pi.neg_apply, coeffs_mapPoly,
      Int.coe_castRingHom, he0, Int.cast_zero, add_zero, ↓reduceIte, Fin.val_zero] at h0
    exact hne h0
  refine ⟨?_, ?_, ?_, ?_, hce 0 (by decide) pksk₁, hce (2 ^ 16) (by decide) pksk₁', ?_⟩
  · obtain ⟨e, h, _⟩ := pubFuncKeySwitch_phase_and_noise_le (B_ks := 0) 0
      (fun hn _ => absurd rfl hn) (fun hn _ => absurd rfl hn) 0 Fin.elim0 pksk₀
      (fun _ => Fin.elim0) (fun hn _ => absurd rfl hn) (fun hn _ => absurd rfl hn) cts₁ f₁
    exact ⟨e, h⟩
  · obtain ⟨e, h, _⟩ := pubFuncKeySwitch_phase_and_noise_le (B_ks := 0) 0
      (fun _ hp => absurd rfl hp) (fun _ hp => absurd rfl hp) 0 0 pksk₁
      (fun _ => Fin.elim0) (fun _ hp => absurd rfl hp) (fun _ hp => absurd rfl hp) cts₀ f₀
    exact ⟨e, h⟩
  · obtain ⟨e, h, _⟩ := pubFuncKeySwitch_phase_and_noise_le (B_ks := 0) 0
      (fun hn _ => absurd rfl hn) (fun hn _ => absurd rfl hn) 0 Fin.elim0 pksk₀'
      (fun _ => Fin.elim0) (fun hn _ => absurd rfl hn) (fun hn _ => absurd rfl hn) cts₁' f₁'
    exact ⟨e, h⟩
  · obtain ⟨e, h, _⟩ := pubFuncKeySwitch_phase_and_noise_le (B_ks := 0) 0
      (fun _ hp => absurd rfl hp) (fun _ hp => absurd rfl hp) 0 0 pksk₁'
      (fun _ => Fin.elim0) (fun _ hp => absurd rfl hp) (fun _ hp => absurd rfl hp) cts₀' f₀'
    exact ⟨e, h⟩
  · exact bfv_batchEquiv_decrypt_lwePackSlotsPubFuncKS (B_ks := 0) (B_in := 0) le_rfl 2 hprim
      (dvd_mul_right 5 _) 0 (fun hn => absurd rfl hn) 0 Fin.elim0 pkskS (fun _ => Fin.elim0)
      (fun hn => absurd rfl hn) (fun hn => absurd rfl hn) _ (fun _ _ => 2) (fun _ _ => 0)
      (fun _ _ => by
        simp only [LWECiphertext.phase, dotProduct, Finset.univ_eq_empty, Finset.sum_empty,
          sub_zero, (by decide : (2 : ZMod 5).val = 2)]
        norm_num [BFV.delta])
      (fun _ _ => by simp) (by decide)

end Cslib.Crypto.RLWE.TFHE
