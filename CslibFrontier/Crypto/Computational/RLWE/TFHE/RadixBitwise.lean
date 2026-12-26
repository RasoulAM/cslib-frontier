/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Radix.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Homomorphic Radix-`2 ^ w` Bitwise Logic and Shifts for TFHE

Formalizes deterministic multi-limb radix-`2 ^ w` unsigned bitwise logic (`NOT`, `AND`, `OR`,
`XOR`) and constant-amount logical shifts (`SHL`, `SHR`) over `LWECiphertext n q` using
`fullDomainPBS` and the carry-buffer encoding `EncryptsLimb` from
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]), expressing limb values via
`Nat.ofDigits (2 ^ w) (List.ofFn ·)`:

1. **Bitwise complement (`tfheRadixBitNot`, `tfheRadixBitNot_correct`)**: applies noise-free
   `negateLimb (2 ^ w) q` limbwise with zero bootstrapping calls and zero noise growth, proving
   both the exact sum identity `res + a + 1 = 2 ^ (w * k)` and per-bit complement for all
   `j < w * k` (with `false` for `j ≥ w * k`).
2. **Unified binary bitwise evaluator (`tfheRadixBitOp`, `tfheRadixBitAnd`, `tfheRadixBitOr`,
   `tfheRadixBitXor`)**: extracts bits `j < w` from each limb via `fullDomainPBS`, evaluates a
   shared `bitLUT : ℕ → ℕ` on the sum of the two extracted bits (`u = 2` for `AND`, `1 ≤ u` for
   `OR`, `u = 1` for `XOR`), and refreshes the running accumulator at every bit position. The noise
   bound (`max B_in (2 * B_fd)` and output `B_fd`) is independent of `k`, `w`, and `s`; for a fixed
   limb width `w`, the flat-bucket margin `hflat_margin` is independent of `k` and `s` (depending
   on `w` via `2 * 2 ^ w - 1`, `d / 2 ^ w`, and `q % (2 * 2 ^ w)`).
3. **Constant-amount logical shifts (`tfheRadixShl`, `tfheRadixShr`)**: returns `lweConst 0` with
   zero bootstrapping calls whenever `w * k ≤ s` (covering both `w = 0` and full-width shifts);
   otherwise splits `s = (s / w) * w + s % w` and combines at most two shifted limb contributions
   via `fullDomainPBS` under the same `max B_in (2 * B_fd)` noise bound and fixed-`w` margin
   (guarded sharply by `s < w * k →`).

## Scope

* All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
  bounds over `LWECiphertext n q` and `Negacyclic (ZMod q) d`, built directly on
  `TFHE.fullDomainPBS` (requiring `Odd q` and `[NeZero d]`).
* Every `tfheRadixBitOp` and `tfheRadixShl`/`tfheRadixShr` theorem establishes
  `EncryptsLimb (2 * 2 ^ w) s_in B_fd` on every output limb. The noise bound
  (`max B_in (2 * B_fd)` and output `B_fd`) is independent of `k`, `w`, and `s`, while
  `hflat_margin` is independent of `k` and `s` for a fixed limb width `w` (depending on `w` via
  `2 * 2 ^ w - 1`, `d / 2 ^ w`, and `q % (2 * 2 ^ w)`).
* For decoding output ciphertexts to `ZMod (2 * 2 ^ w)`, combine `EncryptsLimb` directly with
  `TFHE.encryptsLimb_decode`.
* `k = 0` is guarded via `k ≠ 0 →` for bitwise binary operations; shifts guard `w * k ≤ s` at the
  top of both definitions (so `w = 0` performs zero PBS calls and requires no `1 ≤ w` premise)
  and guard their correctness hypotheses sharply via `s < w * k →`.
* `tfheRadixShl_correct` and `tfheRadixShr_correct` share the uniform `max B_in (2 * B_fd)`
  margin even when `s % w = 0` or `s + w ≥ w * k` (no `lo + hi` addition is performed).
* `tfheRadixBitNot_correct` requires zero bootstrapping keys, zero divisibility conditions, and
  zero noise margins.
* Runtime cost certificates, probabilistic/sub-Gaussian noise bounds, arithmetic right shift,
  variable (encrypted) shift amounts, and computational/circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitNot`: noise-free `k`-limb bitwise complement.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOp`, `Cslib.Crypto.RLWE.TFHE.tfheRadixBitAnd`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOr`, `Cslib.Crypto.RLWE.TFHE.tfheRadixBitXor`: unified
  bit-by-bit binary bitwise evaluators.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixShl`, `Cslib.Crypto.RLWE.TFHE.tfheRadixShr`: constant-amount
  logical left and right shifts on `k`-limb radix-`2 ^ w` ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitNot_correct`: exact sum and per-bit complement theorem.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOp_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitAnd_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOr_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitXor_correct`: exact `Nat.land`/`Nat.lor`/`Nat.xor`
  correctness with `(k, w)`-independent noise bound and fixed-`w` `k`-independent margin.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixShl_correct`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixShr_correct`: exact `(a * 2 ^ s) % 2 ^ (w * k)` and
  `a / 2 ^ s` shift correctness with `s < w * k →` guards.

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

/-! ### 1. Noise-Free Bitwise Complement -/

/-- Noise-free homomorphic `k`-limb bitwise complement in radix `2 ^ w`: applies
`negateLimb (2 ^ w) q` to each limb with zero bootstrapping calls and zero noise growth,
returning a materialized `Vector (LWECiphertext n q) k`. -/
@[expose] def tfheRadixBitNot {n q k : ℕ} (w : ℕ)
    (A : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  Vector.ofFn fun i => negateLimb (2 ^ w) q (A i)

/-- Correctness of `tfheRadixBitNot`: requires zero bootstrapping keys, zero divisibility
conditions, and zero noise margins. Preserves exact noise bound `B_in` on every limb and proves
both the sum identity `res + a + 1 = 2 ^ (w * k)` and per-bit complement for all `j : ℕ`. -/
theorem tfheRadixBitNot_correct {n q k : ℕ} (w B_in : ℕ) (s_in : Fin n → Bool)
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i)) :
    let res : Fin k → ℕ := fun i => 2 ^ w - 1 - a i
    (∀ i, res i < 2 ^ w) ∧
    (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in ((tfheRadixBitNot w A).get i) (res i)) ∧
    Nat.ofDigits (2 ^ w) (List.ofFn res) + Nat.ofDigits (2 ^ w) (List.ofFn a) + 1 = 2 ^ (w * k) ∧
    (∀ j < w * k,
      (Nat.ofDigits (2 ^ w) (List.ofFn res)).testBit j =
        !(Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j) ∧
    (∀ j, w * k ≤ j →
      (Nat.ofDigits (2 ^ w) (List.ofFn res)).testBit j = false) := by
  have hres_lt : ∀ i, 2 ^ w - 1 - a i < 2 ^ w := fun i => by
    have := Nat.one_le_pow w 2 two_pos
    omega
  refine ⟨hres_lt, fun i => by
      dsimp only [tfheRadixBitNot]
      rw [show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
      exact encryptsLimb_negateLimb (ha_lt i) (hA i),
    by simpa only [← pow_mul] using Cslib.ForMathlib.Nat.ofDigits_compl_add (2 ^ w) a ha_lt,
    ?_, ?_⟩
  · intro j hj
    have hw : 1 ≤ w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      omega
    have hdiv : j / w < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
    rw [Cslib.ForMathlib.Nat.testBit_ofDigits_two_pow hw (fun i => 2 ^ w - 1 - a i) hres_lt,
      Cslib.ForMathlib.Nat.testBit_ofDigits_two_pow hw a ha_lt]
    simp only [hdiv, ↓reduceDIte]
    rw [Cslib.ForMathlib.Nat.testBit_sub_pow_two_sub_one (ha_lt ⟨j / w, hdiv⟩)]
    simp [Nat.mod_lt j (by omega : 0 < w)]
  · intro j hj
    apply Nat.testBit_lt_two_pow
    have hlt : Nat.ofDigits (2 ^ w) (List.ofFn fun i => 2 ^ w - 1 - a i) < 2 ^ (w * k) := by
      rw [pow_mul]
      exact Nat.ofDigits_ofFn_lt _ hres_lt
    exact hlt.trans_le (Nat.pow_le_pow_right two_pos hj)

/-! ### 2. Unified Bit-by-Bit Binary Bitwise Operations -/

/-- Unified homomorphic `k`-limb radix-`2 ^ w` binary bitwise evaluator parameterized by
`bitLUT : ℕ → ℕ` on `{0, 1, 2}` (representing the sum of two operand bits). On each limb, binds
`A i` and `B_ct i` once, folds over bit positions `j : Fin w` with `fullDomainPBS`, materializes
all intermediate PBS outputs via `materializeLWECt`, and returns a materialized
`Vector (LWECiphertext n q) k`. -/
@[expose] def tfheRadixBitOp {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w : ℕ) (bitLUT : ℕ → ℕ)
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  Vector.ofFn fun i =>
    let ctA := A i
    let ctB := B_ct i
    Fin.foldl w (fun acc j =>
      let bitA := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j.val) % 2)) ctA)
      let bitB := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j.val) % 2)) ctB)
      let term := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => bitLUT u * 2 ^ j.val))
        (materializeLWECt (bitA + bitB)))
      materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (acc + term))))
      (lweConst (2 * 2 ^ w) q 0)

private theorem foldl_bitOp_correct {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hw : 1 ≤ w) (hBd : 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (bitLUT : ℕ → ℕ) (hLUT : ∀ u ≤ 2, bitLUT u ≤ 1)
    (ctA ctB : LWECiphertext n q) (a b : ℕ)
    (hA : EncryptsLimb (2 * 2 ^ w) s_in B_in ctA a)
    (hB : EncryptsLimb (2 * 2 ^ w) s_in B_in ctB b)
    (m : ℕ) (hm : m ≤ w) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let step (acc : LWECiphertext n q) (j : ℕ) : LWECiphertext n q :=
      let bitA := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j) % 2)) ctA)
      let bitB := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j) % 2)) ctB)
      let term := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q (fun u => bitLUT u * 2 ^ j)) (materializeLWECt (bitA + bitB)))
      materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (acc + term)))
    ∃ r : ℕ, r < 2 ^ m ∧
      EncryptsLimb (2 * 2 ^ w) s_in B_fd
        (Fin.foldl m (fun acc j => step acc j.val) (lweConst (2 * 2 ^ w) q 0)) r ∧
      (∀ t : ℕ, t < m → r.testBit t = (bitLUT (((a / 2 ^ t) % 2) + ((b / 2 ^ t) % 2)) == 1)) := by
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set B_max := max B_in (2 * B_fd)
  have h2w : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
  have hfd := encryptsLimb_fullDomainPBS (2 ^ w) B_max
    b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    simpa only [Fin.foldl_zero] using
      encryptsLimb_mono (Nat.zero_le B_fd) (encryptsLimb_lweConst s_in (by omega))
  | succ j ih =>
    obtain ⟨r, hr_lt, hr_enc, hr_bit⟩ := ih (Nat.le_of_succ_le hm)
    have hpow_lt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right one_lt_two hm
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hm
    have hbitA := hfd (fun u => (u / 2 ^ j) % 2) ctA a
      (encryptsLimb_mono (le_max_left _ _) hA) (by omega)
    have hbitB := hfd (fun u => (u / 2 ^ j) % 2) ctB b
      (encryptsLimb_mono (le_max_left _ _) hB) (by omega)
    set bA := (a / 2 ^ j) % 2
    set bB := (b / 2 ^ j) % 2
    have hval_le : bitLUT (bA + bB) ≤ 1 := hLUT _ (by omega)
    have hsumAB := encryptsLimb_mono (by omega : B_fd + B_fd ≤ B_max)
      (encryptsLimb_add (by omega : bA + bB < 2 * 2 ^ w)
        (by simpa only [materializeLWECt_eq] using hbitA)
        (by simpa only [materializeLWECt_eq] using hbitB))
    have hterm := hfd (fun u => bitLUT u * 2 ^ j) _ (bA + bB)
      (by simpa only [materializeLWECt_eq] using hsumAB) (by nlinarith)
    have hacc_lt : r + bitLUT (bA + bB) * 2 ^ j < 2 ^ (j + 1) := by
      rw [pow_succ']
      nlinarith
    have hacc := encryptsLimb_mono (by omega : B_fd + B_fd ≤ B_max)
      (encryptsLimb_add (by omega : r + bitLUT (bA + bB) * 2 ^ j < 2 * 2 ^ w) hr_enc
        (by simpa only [materializeLWECt_eq] using hterm))
    have hout := hfd id _ (r + bitLUT (bA + bB) * 2 ^ j)
      (by simpa only [materializeLWECt_eq] using hacc)
      (by
        dsimp only [id]
        linarith [hacc_lt.trans_le hpow_le, Nat.two_pow_pos w])
    refine ⟨r + bitLUT (bA + bB) * 2 ^ j, hacc_lt, ?_, fun t ht => ?_⟩
    · rw [Fin.foldl_succ_last]
      simpa only [Fin.val_castSucc, Fin.val_last, materializeLWECt_eq, id_eq] using hout
    · rw [mul_comm (bitLUT _), Nat.testBit_add_two_pow_mul hr_lt]
      by_cases htj : t < j
      · simpa only [htj, ↓reduceIte] using hr_bit t htj
      · obtain rfl : t = j := by omega
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        rcases (by omega : bitLUT (bA + bB) = 0 ∨ bitLUT (bA + bB) = 1) with h | h <;>
          simp [h, bA, bB]

/-- Correctness of `tfheRadixBitOp`: noise bound (`max B_in (2 * B_fd)` and output `B_fd`) is
independent of `k` and `w`, and flat-bucket margin `hflat_margin` is `k`-independent for fixed `w`
(guarded by `k ≠ 0 → 1 ≤ w →`). Produces limbs `res i < 2 ^ w` evaluating `bitLUT` bit-for-bit. -/
theorem tfheRadixBitOp_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (bitLUT : ℕ → ℕ) (hLUT : ∀ u ≤ 2, bitLUT u ≤ 1)
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) (res i)) ∧
      (∀ (i : Fin k) (t : ℕ), t < w →
        (res i).testBit t = (bitLUT (((a i / 2 ^ t) % 2) + ((b i / 2 ^ t) % 2)) == 1)) := by
  by_cases hw : 1 ≤ w
  · have hex : ∀ i : Fin k, ∃ r : ℕ, r < 2 ^ w ∧
        EncryptsLimb (2 * 2 ^ w) s_in
          (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out)
          ((tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) r ∧
        (∀ t : ℕ, t < w →
          r.testBit t = (bitLUT (((a i / 2 ^ t) % 2) + ((b i / 2 ^ t) % 2)) == 1)) := fun i => by
      have hk : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
      dsimp only [tfheRadixBitOp]
      rw [show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
      exact foldl_bitOp_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hw
        (hBd hk hw) s_in cbk ksk (hkeys hk hw) (hflat_margin hk hw) bitLUT hLUT
        (A i) (B_ct i) (a i) (b i) (hA i) (hB_ct i) w le_rfl
    choose res hres_lt hres_enc hres_bit using hex
    exact ⟨res, hres_lt, hres_enc, hres_bit⟩
  · have hw0 : w = 0 := by omega
    subst hw0
    exact ⟨fun _ => 0, fun _ => by simp, fun i => by
        simpa only [tfheRadixBitOp, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn,
          Fin.foldl_zero] using
          encryptsLimb_mono (Nat.zero_le _)
            (encryptsLimb_lweConst (M := 2 * 2 ^ 0) (q := q) (v := 0) s_in (by decide)),
      fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- Homomorphic `k`-limb radix-`2 ^ w` bitwise AND (`u = 2`). -/
@[expose] def tfheRadixBitAnd {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  tfheRadixBitOp w (fun u => if u = 2 then 1 else 0) b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct

/-- Homomorphic `k`-limb radix-`2 ^ w` bitwise OR (`1 ≤ u`). -/
@[expose] def tfheRadixBitOr {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  tfheRadixBitOp w (fun u => if 1 ≤ u then 1 else 0) b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct

/-- Homomorphic `k`-limb radix-`2 ^ w` bitwise XOR (`u = 1`). -/
@[expose] def tfheRadixBitXor {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  tfheRadixBitOp w (fun u => if u = 1 then 1 else 0) b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct

private theorem tfheRadixBitOp_nat_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (bitLUT : ℕ → ℕ) (hLUT : ∀ u ≤ 2, bitLUT u ≤ 1)
    (f : Bool → Bool → Bool) (hf0 : f false false = false)
    (hmatch : ∀ x y : ℕ,
      (bitLUT (x % 2 + y % 2) == 1) = f (decide (x % 2 = 1)) (decide (y % 2 = 1)))
    (natOp : ℕ → ℕ → ℕ)
    (hnat : ∀ x y j, (natOp x y).testBit j = f (x.testBit j) (y.testBit j))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        natOp (Nat.ofDigits (2 ^ w) (List.ofFn a)) (Nat.ofDigits (2 ^ w) (List.ofFn b)) := by
  obtain ⟨res, hres_lt, hres_enc, hres_bit⟩ :=
    tfheRadixBitOp_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
      cbk ksk hkeys hflat_margin bitLUT hLUT A B_ct a b hA hB_ct
  refine ⟨res, hres_lt, hres_enc, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [hnat]
  by_cases hw : 1 ≤ w
  · refine Cslib.ForMathlib.Nat.ofDigits_bitOp_eq hw a b res ha_lt hb_lt hres_lt f hf0
      (fun i t ht => ?_) j
    rw [hres_bit i t ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    exact hmatch (a i / 2 ^ t) (b i / 2 ^ t)
  · have hw0 : w = 0 := by omega
    subst hw0
    have hz : ∀ g : Fin k → ℕ, (∀ i, g i < 1) → Nat.ofDigits 1 (List.ofFn g) = 0 := fun g hg => by
      rw [Nat.ofDigits_ofFn_eq_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [Nat.lt_one_iff.mp (hg i)]
    simp [hz res (by simpa using hres_lt), hz a (by simpa using ha_lt),
      hz b (by simpa using hb_lt), hf0]

/-- Correctness of `tfheRadixBitAnd`: evaluates exact `Nat.land` (`a &&& b`) on `k`-limb
radix-`2 ^ w` unsigned integers with `(k, w)`-independent noise bound and fixed-`w` `k`-independent
margin. -/
theorem tfheRadixBitAnd_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixBitAnd w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        Nat.ofDigits (2 ^ w) (List.ofFn a) &&& Nat.ofDigits (2 ^ w) (List.ofFn b) :=
  tfheRadixBitOp_nat_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
    cbk ksk hkeys hflat_margin (fun u => if u = 2 then 1 else 0) (fun _ _ => by split_ifs <;> omega)
    and rfl (fun x y => by
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy])
    (· &&& ·) Nat.testBit_and A B_ct a b ha_lt hb_lt hA hB_ct

/-- Correctness of `tfheRadixBitOr`: evaluates exact `Nat.lor` (`a ||| b`) on `k`-limb
radix-`2 ^ w` unsigned integers with `(k, w)`-independent noise bound and fixed-`w` `k`-independent
margin. -/
theorem tfheRadixBitOr_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixBitOr w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        Nat.ofDigits (2 ^ w) (List.ofFn a) ||| Nat.ofDigits (2 ^ w) (List.ofFn b) :=
  tfheRadixBitOp_nat_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
    cbk ksk hkeys hflat_margin (fun u => if 1 ≤ u then 1 else 0) (fun _ _ => by split_ifs <;> omega)
    or rfl (fun x y => by
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy])
    (· ||| ·) Nat.testBit_or A B_ct a b ha_lt hb_lt hA hB_ct

/-- Correctness of `tfheRadixBitXor`: evaluates exact `Nat.xor` (`a ^^^ b`) on `k`-limb
radix-`2 ^ w` unsigned integers with `(k, w)`-independent noise bound and fixed-`w` `k`-independent
margin. -/
theorem tfheRadixBitXor_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixBitXor w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        Nat.ofDigits (2 ^ w) (List.ofFn a) ^^^ Nat.ofDigits (2 ^ w) (List.ofFn b) :=
  tfheRadixBitOp_nat_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
    cbk ksk hkeys hflat_margin (fun u => if u = 1 then 1 else 0) (fun _ _ => by split_ifs <;> omega)
    xor rfl (fun x y => by
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy])
    (· ^^^ ·) Nat.testBit_xor A B_ct a b ha_lt hb_lt hA hB_ct

/-! ### 3. Constant-Amount Logical Left and Right Shifts -/

/-- Homomorphic constant-amount logical left shift on `k`-limb radix-`2 ^ w` ciphertexts: returns
`lweConst (2 * 2 ^ w) q 0` with zero bootstrapping calls whenever `w * k ≤ s` (covering `w = 0`
and full-width shifts); otherwise splits `s = q_s * w + r_s` (`q_s = s / w`, `r_s = s % w`) and
combines at most two shifted limb contributions via materialized `fullDomainPBS` calls. -/
@[expose] def tfheRadixShl {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  if w * k ≤ s then Vector.ofFn fun _ => lweConst (2 * 2 ^ w) q 0
  else
    let q_s := s / w
    let r_s := s % w
    Vector.ofFn fun i =>
      let lo :=
        if q_s ≤ i.val then
          materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
            (radixLUT (2 * 2 ^ w) d q (fun u => (u * 2 ^ r_s) % 2 ^ w))
            (A ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩))
        else lweConst (2 * 2 ^ w) q 0
      let hi :=
        if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
          materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
            (radixLUT (2 * 2 ^ w) d q (fun u => u / 2 ^ (w - r_s)))
            (A ⟨i.val - q_s - 1,
              Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩))
        else lweConst (2 * 2 ^ w) q 0
      if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (lo + hi)))
      else lo

private theorem encryptsLimb_shift_limb {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] (himp : c₂ → c₁)
    (g₁ g₂ : ℕ → ℕ)
    (ct₁ : c₁ → LWECiphertext n q) (v₁ : c₁ → ℕ)
    (ct₂ : c₂ → LWECiphertext n q) (v₂ : c₂ → ℕ)
    (hin₁ : ∀ h, EncryptsLimb (2 * 2 ^ w) s_in B_in (ct₁ h) (v₁ h))
    (hin₂ : ∀ h, EncryptsLimb (2 * 2 ^ w) s_in B_in (ct₂ h) (v₂ h))
    (hlt₁ : ∀ h, g₁ (v₁ h) < 2 * 2 ^ w) (hlt₂ : ∀ h, g₂ (v₂ h) < 2 * 2 ^ w)
    (hsum_lt : (if h : c₁ then g₁ (v₁ h) else 0) + (if h : c₂ then g₂ (v₂ h) else 0) < 2 ^ w) :
    let lo := if h : c₁ then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * 2 ^ w) d q g₁) (ct₁ h))
      else lweConst (2 * 2 ^ w) q 0
    let hi := if h : c₂ then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * 2 ^ w) d q g₂) (ct₂ h))
      else lweConst (2 * 2 ^ w) q 0
    EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out)
      (if c₂ then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (lo + hi)))
      else lo)
      ((if h : c₁ then g₁ (v₁ h) else 0) + (if h : c₂ then g₂ (v₂ h) else 0)) := by
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set B_max := max B_in (2 * B_fd)
  have hfd := encryptsLimb_fullDomainPBS (2 ^ w) B_max
    b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
  dsimp only
  by_cases h1 : c₁
  · have hlo := hfd g₁ (ct₁ h1) (v₁ h1) (encryptsLimb_mono (le_max_left _ _) (hin₁ h1)) (hlt₁ h1)
    by_cases h2 : c₂
    · have hhi := hfd g₂ (ct₂ h2) (v₂ h2) (encryptsLimb_mono (le_max_left _ _) (hin₂ h2)) (hlt₂ h2)
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hsum_lt ⊢
      have hsum_enc := encryptsLimb_mono (by omega : B_fd + B_fd ≤ B_max)
        (encryptsLimb_add (by omega) hlo hhi)
      simpa only [materializeLWECt_eq, id_eq] using
        hfd id _ _ (by simpa only [materializeLWECt_eq] using hsum_enc)
          (by
            dsimp only [id]
            linarith [Nat.two_pow_pos w])
    · simpa only [h1, h2, ↓reduceDIte, ↓reduceIte, add_zero, materializeLWECt_eq] using hlo
  · have h2 : ¬ c₂ := fun h => h1 (himp h)
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, add_zero]
    exact encryptsLimb_mono (Nat.zero_le B_fd)
      (encryptsLimb_lweConst s_in (by linarith [Nat.two_pow_pos w]))

private theorem encryptsLimb_zero_vec {n q k : ℕ} (w B_fd : ℕ) (s_in : Fin n → Bool) (i : Fin k) :
    EncryptsLimb (2 * 2 ^ w) s_in B_fd
      ((Vector.ofFn fun _ : Fin k => lweConst (2 * 2 ^ w) q 0).get i) 0 := by
  simpa only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn] using
    encryptsLimb_mono (Nat.zero_le B_fd)
      (encryptsLimb_lweConst (M := 2 * 2 ^ w) (q := q) (v := 0) s_in
        (by linarith [Nat.two_pow_pos w]))

/-- Correctness of `tfheRadixShl`: computes exact `(a * 2 ^ s) % 2 ^ (w * k)` with `(k, w, s)`-
independent noise bound `B_fd` and fixed-`w` margin guarded sharply by `s < w * k →`. -/
theorem tfheRadixShl_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : s < w * k → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : s < w * k →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : s < w * k →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixShl w s b_br b_ks b_pf b_out ℓ_out cbk ksk A).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        (Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k) := by
  by_cases hswk : w * k ≤ s
  · refine ⟨fun _ => 0, fun _ => Nat.two_pow_pos w, fun i => ?_, ?_⟩
    · simpa only [tfheRadixShl, hswk, ↓reduceIte] using encryptsLimb_zero_vec w _ s_in i
    · have ha_lt_all : Nat.ofDigits (2 ^ w) (List.ofFn a) < 2 ^ (w * k) := by
        rw [pow_mul]
        exact Nat.ofDigits_ofFn_lt a ha_lt
      have hdvd : 2 ^ (w * k) ∣ Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 hswk) _
      simp [Nat.mod_eq_zero_of_dvd hdvd]
  · have hlt : s < w * k := Nat.lt_of_not_ge hswk
    have hw : 1 ≤ w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      omega
    have hqr : s % w < w := Nat.mod_lt s (by omega)
    obtain ⟨hres_lt, hval⟩ := Cslib.ForMathlib.Nat.ofDigits_two_pow_shl (s := s) hw a ha_lt
    refine ⟨_, hres_lt, fun i => ?_, hval⟩
    simp only [tfheRadixShl, hswk, ↓reduceIte]
    rw [show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
    simpa only [dite_eq_ite] using
      encryptsLimb_shift_limb w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (hBd hlt) s_in cbk ksk (hkeys hlt) (hflat_margin hlt)
        (c₁ := s / w ≤ i.val) (c₂ := s % w ≠ 0 ∧ s / w + 1 ≤ i.val) (fun h => by omega)
        (fun u => (u * 2 ^ (s % w)) % 2 ^ w) (fun u => u / 2 ^ (w - s % w))
        (fun _ => A ⟨i.val - s / w, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        (fun _ => a ⟨i.val - s / w, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        (fun _ => A ⟨i.val - s / w - 1,
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩)
        (fun _ => a ⟨i.val - s / w - 1,
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩)
        (fun _ => hA _) (fun _ => hA _)
        (fun _ => by
          have := Nat.mod_lt (a ⟨i.val - s / w, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ *
            2 ^ (s % w)) (Nat.two_pow_pos w)
          omega)
        (fun _ => by
          have hq : a ⟨i.val - s / w - 1,
              Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩ /
              2 ^ (w - s % w) < 2 ^ (s % w) :=
            Nat.div_lt_of_lt_mul (by
              rw [← pow_add, Nat.sub_add_cancel hqr.le]
              exact ha_lt _)
          have hle := Nat.pow_le_pow_right two_pos hqr.le
          omega)
        (by simpa only [dite_eq_ite] using hres_lt i)

/-- Homomorphic constant-amount logical right shift on `k`-limb radix-`2 ^ w` ciphertexts: returns
`lweConst (2 * 2 ^ w) q 0` with zero bootstrapping calls whenever `w * k ≤ s` (covering `w = 0`
and full-width shifts); otherwise splits `s = q_s * w + r_s` (`q_s = s / w`, `r_s = s % w`) and
combines at most two shifted limb contributions via materialized `fullDomainPBS` calls. -/
@[expose] def tfheRadixShr {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  if w * k ≤ s then Vector.ofFn fun _ => lweConst (2 * 2 ^ w) q 0
  else
    let q_s := s / w
    let r_s := s % w
    Vector.ofFn fun i =>
      let lo :=
        if h : i.val + q_s < k then
          materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
            (radixLUT (2 * 2 ^ w) d q (fun u => u / 2 ^ r_s))
            (A ⟨i.val + q_s, h⟩))
        else lweConst (2 * 2 ^ w) q 0
      let hi :=
        if h : r_s ≠ 0 ∧ i.val + q_s + 1 < k then
          materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
            (radixLUT (2 * 2 ^ w) d q (fun u => (u * 2 ^ (w - r_s)) % 2 ^ w))
            (A ⟨i.val + q_s + 1, h.2⟩))
        else lweConst (2 * 2 ^ w) q 0
      if r_s ≠ 0 ∧ i.val + q_s + 1 < k then
        materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
          (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (lo + hi)))
      else lo

/-- Correctness of `tfheRadixShr`: computes exact `a / 2 ^ s` with `(k, w, s)`-independent noise
bound `B_fd` and fixed-`w` margin guarded sharply by `s < w * k →`. -/
theorem tfheRadixShr_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : s < w * k → 2 ^ w ∣ d)
    (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : s < w * k →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : s < w * k →
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A : Fin k → LWECiphertext n q) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i)) :
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    ∃ res : Fin k → ℕ,
      (∀ i, res i < 2 ^ w) ∧
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_fd
        ((tfheRadixShr w s b_br b_ks b_pf b_out ℓ_out cbk ksk A).get i) (res i)) ∧
      Nat.ofDigits (2 ^ w) (List.ofFn res) =
        Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s := by
  by_cases hswk : w * k ≤ s
  · refine ⟨fun _ => 0, fun _ => Nat.two_pow_pos w, fun i => ?_, ?_⟩
    · simpa only [tfheRadixShr, hswk, ↓reduceIte] using encryptsLimb_zero_vec w _ s_in i
    · have ha_lt_all : Nat.ofDigits (2 ^ w) (List.ofFn a) < 2 ^ s := by
        calc Nat.ofDigits (2 ^ w) (List.ofFn a) < (2 ^ w) ^ k := Nat.ofDigits_ofFn_lt a ha_lt
          _ = 2 ^ (w * k) := (pow_mul 2 w k).symm
          _ ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hswk
      simp [Nat.div_eq_of_lt ha_lt_all]
  · have hlt : s < w * k := Nat.lt_of_not_ge hswk
    have hw : 1 ≤ w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      omega
    have hqr : s % w < w := Nat.mod_lt s (by omega)
    obtain ⟨hres_lt, hval⟩ := Cslib.ForMathlib.Nat.ofDigits_two_pow_shr (s := s) hw a ha_lt
    refine ⟨_, hres_lt, fun i => ?_, hval⟩
    simp only [tfheRadixShr, hswk, ↓reduceIte]
    rw [show (Vector.ofFn _).get i = _ from Vector.getElem_ofFn i.isLt]
    exact
      encryptsLimb_shift_limb w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (hBd hlt) s_in cbk ksk (hkeys hlt) (hflat_margin hlt)
        (c₁ := i.val + s / w < k) (c₂ := s % w ≠ 0 ∧ i.val + s / w + 1 < k) (fun h => by omega)
        (fun u => u / 2 ^ (s % w)) (fun u => (u * 2 ^ (w - s % w)) % 2 ^ w)
        (fun h => A ⟨i.val + s / w, h⟩) (fun h => a ⟨i.val + s / w, h⟩)
        (fun h => A ⟨i.val + s / w + 1, h.2⟩) (fun h => a ⟨i.val + s / w + 1, h.2⟩)
        (fun _ => hA _) (fun _ => hA _)
        (fun h => by
          have hq : a ⟨i.val + s / w, h⟩ / 2 ^ (s % w) < 2 ^ (w - s % w) :=
            Nat.div_lt_of_lt_mul (by
              rw [← pow_add, Nat.add_sub_cancel' hqr.le]
              exact ha_lt _)
          have hle := Nat.pow_le_pow_right two_pos (Nat.sub_le w (s % w))
          omega)
        (fun h => by
          have := Nat.mod_lt (a ⟨i.val + s / w + 1, h.2⟩ * 2 ^ (w - s % w)) (Nat.two_pow_pos w)
          omega)
        (hres_lt i)

/-! ### 5. Concrete Non-Degenerate Witnesses (`w = 2`, `B = 4`, `k = 4`, `d = 16`) -/

private def witBW_S : Negacyclic ℤ 16 :=
  Negacyclic.ofCoeffs fun i => if i.val ≤ 1 then 1 else 0

private def witBW_CBK : CircuitBootKey 1 16 268435455 28 28 :=
  let S : Negacyclic (ZMod 268435455) 16 := castPoly witBW_S
  let e : Negacyclic ℤ 16 := 1
  let mkPFKS (out : Negacyclic (ZMod 268435455) 16) : PrivFuncKSKey 16 16 268435455 28 :=
    { maskKeys := fun i => kskEncrypt 1 S (S.coeffs i • out) (fun _ => 1) (fun _ => e)
      bodyKey := kskEncrypt 1 S out (fun _ => 2) (fun _ => e) }
  { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2
      (fun _ => e) (fun _ => e)
    pfksMask := mkPFKS (-S)
    pfksBody := mkPFKS 1 }

private def witBW_KSK : LWEKeySwitchKey 16 1 268435455 28 :=
  ⟨fun j r =>
    let a : Fin 1 → ZMod 268435455 := ![1]
    ⟨a, a ⬝ᵥ binarySecret 268435455 ![true] +
      (2 ^ (r.val * 1) : ZMod 268435455) * (castPoly witBW_S).coeffs j + (1 : ZMod 268435455)⟩⟩

private theorem witBW_validKeys :
    ValidFDPBSKeys (n := 1) (d := 16) (q := 268435455) (ℓ_br := 28) (ℓ_ks := 28) (ℓ_pf := 28)
      1 1 1 1 28 1 1 1 1 ![true] witBW_CBK witBW_KSK where
  hq_odd := ⟨134217727, by decide⟩
  hq_br := by decide
  hq_ks := by decide
  hq_pf := by decide
  hq_out := by decide
  valid :=
    let h1 : ∀ r : Fin 16, |(1 : Negacyclic ℤ 16).coeffs r| ≤ (1 : ℕ) := fun r => by
      rw [Negacyclic.coeffs_one]
      split_ifs <;> decide
    ⟨witBW_S, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
      fun _ => 1, fun _ => 1, fun _ _ => 1,
      fun r => by fin_cases r <;> decide,
      ⟨fun i => isRGSW_rgswEncrypt 1 (castPoly witBW_S)
          (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 2 (fun _ => 1) (fun _ => 1),
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩⟩,
      fun _ _ => h1, fun _ _ => h1, fun _ _ => h1, fun _ => h1,
      fun _ _ => h1, fun _ => h1,
      fun _ _ => by
        simp only [witBW_KSK, LWECiphertext.phase]
        ring,
      fun _ _ => by simp⟩
  hmargin := by decide

private def witBW_Ct (a : Fin 1 → ZMod 268435455) (e : ℤ) (v : ℕ) : LWECiphertext 1 268435455 :=
  ⟨a, a ⬝ᵥ binarySecret 268435455 ![true] + (((v * (268435455 / 8) : ℕ) : ℤ) + e : ZMod 268435455)⟩

private theorem witBW_enc (a : Fin 1 → ZMod 268435455) (e : ℤ) (he : |e| ≤ (2 : ℤ))
    (v : ℕ) (hv : v < 8) :
    EncryptsLimb 8 ![true]
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
      (witBW_Ct a e v) v := by
  refine ⟨hv, e, ?_,
    he.trans (by decide : (2 : ℤ) ≤ fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)⟩
  simp only [witBW_Ct, LWECiphertext.phase]
  ring

-- W1: 8-bit (`w = 2`, `B = 4`, `k = 4`) bitwise `AND`, `OR`, `XOR`, `NOT` on
-- `a = 0b11010110 = 214 = ![2, 1, 1, 3]` and `b = 0b10110011 = 179 = ![3, 0, 3, 2]`,
-- with distinct nonzero masks and non-cancelling errors.
private example :
    let a : Fin 4 → ℕ := ![2, 1, 1, 3]
    let b : Fin 4 → ℕ := ![3, 0, 3, 2]
    let A : Fin 4 → LWECiphertext 1 268435455 := fun i => witBW_Ct ![1] 1 (a i)
    let B_ct : Fin 4 → LWECiphertext 1 268435455 := fun i => witBW_Ct ![2] 2 (b i)
    let B_fd := fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28
    (∃ r_and : Fin 4 → ℕ, (∀ i, r_and i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd
        ((tfheRadixBitAnd 2 1 1 1 1 28 witBW_CBK witBW_KSK A B_ct).get i) (r_and i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_and) = 146) ∧
    (∃ r_or : Fin 4 → ℕ, (∀ i, r_or i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd
        ((tfheRadixBitOr 2 1 1 1 1 28 witBW_CBK witBW_KSK A B_ct).get i) (r_or i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_or) = 247) ∧
    (∃ r_xor : Fin 4 → ℕ, (∀ i, r_xor i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd
        ((tfheRadixBitXor 2 1 1 1 1 28 witBW_CBK witBW_KSK A B_ct).get i) (r_xor i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_xor) = 101) ∧
    (∃ r_not : Fin 4 → ℕ, (∀ i, r_not i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd ((tfheRadixBitNot 2 A).get i) (r_not i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_not) = 41) := by
  have ha_lt : ∀ i : Fin 4, (![2, 1, 1, 3] : Fin 4 → ℕ) i < 2 ^ 2 := by decide
  have hb_lt : ∀ i : Fin 4, (![3, 0, 3, 2] : Fin 4 → ℕ) i < 2 ^ 2 := by decide
  have hA : ∀ i : Fin 4, EncryptsLimb (2 * 2 ^ 2) ![true]
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
      (witBW_Ct ![1] 1 ((![2, 1, 1, 3] : Fin 4 → ℕ) i)) ((![2, 1, 1, 3] : Fin 4 → ℕ) i) :=
    fun i => witBW_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide)
  have hB : ∀ i : Fin 4, EncryptsLimb (2 * 2 ^ 2) ![true]
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
      (witBW_Ct ![2] 2 ((![3, 0, 3, 2] : Fin 4 → ℕ) i)) ((![3, 0, 3, 2] : Fin 4 → ℕ) i) :=
    fun i => witBW_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide)
  obtain ⟨r_and, h_and_lt, h_and_enc, h_and_val⟩ :=
    tfheRadixBitAnd_correct (k := 4) 2
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ _ => witBW_validKeys) (fun _ _ => by decide) _ _ _ _ ha_lt hb_lt hA hB
  obtain ⟨r_or, h_or_lt, h_or_enc, h_or_val⟩ :=
    tfheRadixBitOr_correct (k := 4) 2
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ _ => witBW_validKeys) (fun _ _ => by decide) _ _ _ _ ha_lt hb_lt hA hB
  obtain ⟨r_xor, h_xor_lt, h_xor_enc, h_xor_val⟩ :=
    tfheRadixBitXor_correct (k := 4) 2
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ _ => witBW_validKeys) (fun _ _ => by decide) _ _ _ _ ha_lt hb_lt hA hB
  obtain ⟨hnot_lt, hnot_enc, hnot_sum, _⟩ := tfheRadixBitNot_correct (k := 4) 2
    (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) ![true] _ _ ha_lt hA
  exact ⟨⟨r_and, h_and_lt, h_and_enc, by
      rw [h_and_val]
      decide⟩,
    ⟨r_or, h_or_lt, h_or_enc, by
      rw [h_or_val]
      decide⟩,
    ⟨r_xor, h_xor_lt, h_xor_enc, by
      rw [h_xor_val]
      decide⟩,
    ⟨_, hnot_lt, hnot_enc, by
      have ha_eq : Nat.ofDigits (2 ^ 2) (List.ofFn (![2, 1, 1, 3] : Fin 4 → ℕ)) = 214 := by decide
      rw [ha_eq] at hnot_sum
      omega⟩⟩

-- W2: 8-bit (`w = 2`, `B = 4`, `k = 4`) logical shifts `SHL 3` and `SHR 3` crossing limb
-- boundaries (`q_s = 1`, `r_s = 1`) on `a = 0b11010110 = 214 = ![2, 1, 1, 3]`:
-- `(214 * 8) % 256 = 176`, `214 / 8 = 26`.
private example :
    let a : Fin 4 → ℕ := ![2, 1, 1, 3]
    let A : Fin 4 → LWECiphertext 1 268435455 := fun i => witBW_Ct ![1] 1 (a i)
    let B_fd := fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28
    (∃ r_shl : Fin 4 → ℕ, (∀ i, r_shl i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd
        ((tfheRadixShl 2 3 1 1 1 1 28 witBW_CBK witBW_KSK A).get i) (r_shl i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_shl) = 176) ∧
    (∃ r_shr : Fin 4 → ℕ, (∀ i, r_shr i < 4) ∧
      (∀ i, EncryptsLimb 8 ![true] B_fd
        ((tfheRadixShr 2 3 1 1 1 1 28 witBW_CBK witBW_KSK A).get i) (r_shr i)) ∧
      Nat.ofDigits (2 ^ 2) (List.ofFn r_shr) = 26) := by
  have ha_lt : ∀ i : Fin 4, (![2, 1, 1, 3] : Fin 4 → ℕ) i < 2 ^ 2 := by decide
  have hA : ∀ i : Fin 4, EncryptsLimb (2 * 2 ^ 2) ![true]
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28)
      (witBW_Ct ![1] 1 ((![2, 1, 1, 3] : Fin 4 → ℕ) i)) ((![2, 1, 1, 3] : Fin 4 → ℕ) i) :=
    fun i => witBW_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide)
  obtain ⟨r_shl, h_shl_lt, h_shl_enc, h_shl_val⟩ :=
    tfheRadixShl_correct (k := 4) 2 3
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ => witBW_validKeys) (fun _ => by decide) _ _ ha_lt hA
  obtain ⟨r_shr, h_shr_lt, h_shr_enc, h_shr_val⟩ :=
    tfheRadixShr_correct (k := 4) 2 3
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ => witBW_validKeys) (fun _ => by decide) _ _ ha_lt hA
  exact ⟨⟨r_shl, h_shl_lt, h_shl_enc, by
      rw [h_shl_val]
      decide⟩,
    ⟨r_shr, h_shr_lt, h_shr_enc, by
      rw [h_shr_val]
      decide⟩⟩

-- W3: Boundary witness for `k = 0`, `w = 0, k = 4` (bitwise AND), `w = 0, k = 2` (shifts at
-- arbitrary `s : ℕ`, zero PBS calls and no `hw` premise), `k = 0, w = 0` (SHL), and `s = 8 = w * k`
-- (shifts) at non-divisible `d = 3`, even modulus `q = 4`, and invalid keys.
private example :
    let B_fd := fullDomainPBSNoiseBound 1 3 1 1 0 0 1 1 0 1 1 0 1 1
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1),
      ∃ r : Fin 0 → ℕ,
        (∀ i, EncryptsLimb 8 ![false] B_fd
          ((tfheRadixBitAnd 2 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).get i) (r i)) ∧
        Nat.ofDigits 4 (List.ofFn r) =
          Nat.ofDigits 4 (List.ofFn (Fin.elim0 : Fin 0 → ℕ)) &&&
          Nat.ofDigits 4 (List.ofFn (Fin.elim0 : Fin 0 → ℕ))) ∧
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1)
        (A B_ct : Fin 4 → LWECiphertext 1 4) (a b : Fin 4 → ℕ),
      (∀ i, a i < 1) → (∀ i, b i < 1) →
      (∀ i, EncryptsLimb 2 ![false] 0 (A i) (a i)) →
      (∀ i, EncryptsLimb 2 ![false] 0 (B_ct i) (b i)) →
      ∃ r : Fin 4 → ℕ,
        (∀ i, EncryptsLimb 2 ![false] B_fd
          ((tfheRadixBitAnd 0 1 1 1 1 1 cbk ksk A B_ct).get i) (r i)) ∧
        Nat.ofDigits 1 (List.ofFn r) =
          Nat.ofDigits 1 (List.ofFn a) &&& Nat.ofDigits 1 (List.ofFn b)) ∧
    (∀ (s : ℕ) (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1)
        (A : Fin 2 → LWECiphertext 1 4) (a : Fin 2 → ℕ),
      (∀ i, a i < 1) → (∀ i, EncryptsLimb 2 ![false] 0 (A i) (a i)) →
      (∃ r_shl : Fin 2 → ℕ,
        (∀ i, EncryptsLimb 2 ![false] B_fd
          ((tfheRadixShl 0 s 1 1 1 1 1 cbk ksk A).get i) (r_shl i)) ∧
        Nat.ofDigits 1 (List.ofFn r_shl) =
          (Nat.ofDigits 1 (List.ofFn a) * 2 ^ s) % 2 ^ 0) ∧
      (∃ r_shr : Fin 2 → ℕ,
        (∀ i, EncryptsLimb 2 ![false] B_fd
          ((tfheRadixShr 0 s 1 1 1 1 1 cbk ksk A).get i) (r_shr i)) ∧
        Nat.ofDigits 1 (List.ofFn r_shr) = Nat.ofDigits 1 (List.ofFn a) / 2 ^ s)) ∧
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1),
      ∃ r : Fin 0 → ℕ,
        (∀ i, EncryptsLimb 2 ![false] B_fd
          ((tfheRadixShl 0 5 1 1 1 1 1 cbk ksk Fin.elim0).get i) (r i)) ∧
        Nat.ofDigits 1 (List.ofFn r) =
          (Nat.ofDigits 1 (List.ofFn (Fin.elim0 : Fin 0 → ℕ)) * 2 ^ 5) % 2 ^ 0) ∧
    (∀ (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1)
        (A : Fin 4 → LWECiphertext 1 4) (a : Fin 4 → ℕ),
      (∀ i, a i < 4) → (∀ i, EncryptsLimb 8 ![false] 0 (A i) (a i)) →
      (∃ r_shl : Fin 4 → ℕ,
        (∀ i, EncryptsLimb 8 ![false] B_fd
          ((tfheRadixShl 2 8 1 1 1 1 1 cbk ksk A).get i) (r_shl i)) ∧
        Nat.ofDigits 4 (List.ofFn r_shl) =
          (Nat.ofDigits 4 (List.ofFn a) * 2 ^ 8) % 2 ^ 8) ∧
      (∃ r_shr : Fin 4 → ℕ,
        (∀ i, EncryptsLimb 8 ![false] B_fd
          ((tfheRadixShr 2 8 1 1 1 1 1 cbk ksk A).get i) (r_shr i)) ∧
        Nat.ofDigits 4 (List.ofFn r_shr) =
          Nat.ofDigits 4 (List.ofFn a) / 2 ^ 8)) := by
  refine ⟨fun cbk ksk => ?_, fun cbk ksk A B_ct a b ha hb hA hB => ?_,
    fun s cbk ksk A a ha hA => ?_, fun cbk ksk => ?_, fun cbk ksk A a ha hA => ?_⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixBitAnd_correct (k := 0) (d := 3) (q := 4)
      2 0 1 1 1 1 1 0 0 0 0 (fun h _ => absurd rfl h) ![false] cbk ksk
      (fun h _ => absurd rfl h) (fun h _ => absurd rfl h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨r, he, hv⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixBitAnd_correct (k := 4) (d := 3) (q := 4)
      0 0 1 1 1 1 1 0 0 0 0 (fun _ h => absurd h (by decide)) ![false] cbk ksk
      (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)) A B_ct a b ha hb hA hB
    exact ⟨r, he, hv⟩
  · obtain ⟨r_shl, _, he_shl, hshl⟩ := tfheRadixShl_correct (k := 2) (d := 3) (q := 4)
      0 s 0 1 1 1 1 1 0 0 0 0 (fun h => by simp at h) ![false] cbk ksk
      (fun h => by simp at h) (fun h => by simp at h) A a ha hA
    obtain ⟨r_shr, _, he_shr, hshr⟩ := tfheRadixShr_correct (k := 2) (d := 3) (q := 4)
      0 s 0 1 1 1 1 1 0 0 0 0 (fun h => by simp at h) ![false] cbk ksk
      (fun h => by simp at h) (fun h => by simp at h) A a ha hA
    exact ⟨⟨r_shl, he_shl, hshl⟩, ⟨r_shr, he_shr, hshr⟩⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixShl_correct (k := 0) (d := 3) (q := 4)
      0 5 0 1 1 1 1 1 0 0 0 0 (fun h => absurd h (by decide))
      ![false] cbk ksk (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨r, he, hv⟩
  · obtain ⟨r_shl, _, he_shl, hshl⟩ := tfheRadixShl_correct (k := 4) (d := 3) (q := 4)
      2 8 0 1 1 1 1 1 0 0 0 0 (fun h => absurd h (by decide)) ![false] cbk ksk
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) A a ha hA
    obtain ⟨r_shr, _, he_shr, hshr⟩ := tfheRadixShr_correct (k := 4) (d := 3) (q := 4)
      2 8 0 1 1 1 1 1 0 0 0 0 (fun h => absurd h (by decide)) ![false] cbk ksk
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) A a ha hA
    exact ⟨⟨r_shl, he_shl, hshl⟩, ⟨r_shr, he_shr, hshr⟩⟩

end Cslib.Crypto.RLWE.TFHE
