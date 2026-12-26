/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArith
public import CslibFrontier.Init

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
   `OR`, `u = 1` for `XOR`), and refreshes the running accumulator at every bit position. The
   resulting flat-bucket margin depends only on `max B_in (2 * B_fd)`, independent of both `k` and
   `w`.
3. **Constant-amount logical shifts (`tfheRadixShl`, `tfheRadixShr`)**: splits any shift amount
   `s : ℕ` into limb offset `q_s = s / w` and intra-limb bit shift `r_s = s % w`, combining at
   most two shifted limb contributions via `fullDomainPBS` under the same `max B_in (2 * B_fd)`
   margin (guarded by `s < w * k →`, since for `s ≥ w * k` every output limb is `lweConst 0`).

## Scope

* All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
  bounds over `LWECiphertext n q` and `Negacyclic (ZMod q) d`, built directly on
  `TFHE.fullDomainPBS` (requiring `Odd q` and `[NeZero d]`).
* Every `tfheRadixBitOp` and `tfheRadixShl`/`tfheRadixShr` theorem establishes
  `EncryptsLimb (2 * 2 ^ w) s_in B_fd` on every output limb with a flat-bucket margin on
  `max B_in (2 * B_fd)` that is independent of `k`, `w`, and `s`.
* For decoding output ciphertexts to `ZMod (2 * 2 ^ w)`, combine `EncryptsLimb` directly with
  `TFHE.encryptsLimb_decode`.
* `k = 0` is guarded via `k ≠ 0 →` for bitwise binary operations; shifts are guarded even more
  sharply via `s < w * k →` (which subsumes `k ≠ 0` and handles `s ≥ w * k` with zero keys).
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
  correctness with `(k, w)`-independent margin.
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

/-! ### 1. Pure Radix-`2 ^ w` Bitwise Helpers -/

private theorem mul_mod_mul_add_lt {x y p q : ℕ} (hp : 0 < p) (hy : y < q) :
    x % p * q + y < p * q := by
  have hx1 : x % p + 1 ≤ p := Nat.succ_le_of_lt (Nat.mod_lt x hp)
  calc x % p * q + y < x % p * q + q := Nat.add_lt_add_left hy _
    _ = (x % p + 1) * q := by rw [add_mul, one_mul]
    _ ≤ p * q := Nat.mul_le_mul_right q hx1

private theorem ofDigits_two_pow_snoc (w : ℕ) {m : ℕ} (a : Fin (m + 1) → ℕ) :
    Nat.ofDigits (2 ^ w) (List.ofFn a) =
      Nat.ofDigits (2 ^ w) (List.ofFn (Fin.init a)) + a (Fin.last m) * 2 ^ (w * m) := by
  rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_castSucc, pow_mul]
  simp [Fin.init]

private theorem testBit_add_mul_pow_two {lo hi t j : ℕ} (hlo : lo < 2 ^ t) :
    (lo + hi * 2 ^ t).testBit j = if j < t then lo.testBit j else hi.testBit (j - t) := by
  by_cases hj : j < t
  · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : lo + hi * 2 ^ t = lo + (hi * 2 ^ (t - j)) * 2 ^ j := by
      rw [show 2 ^ t = 2 ^ (t - j) * 2 ^ j by rw [← pow_add, Nat.sub_add_cancel hj.le]]
      ring
    rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
    have h2 : 2 ∣ hi * 2 ^ (t - j) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) hi
    obtain ⟨m, hm⟩ := h2
    rw [hm, Nat.add_mul_mod_self_left]
  · simp only [hj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hj_eq : 2 ^ j = 2 ^ t * 2 ^ (j - t) := by
      rw [← pow_add, Nat.add_sub_cancel' (not_lt.mp hj)]
    rw [hj_eq, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
      Nat.div_eq_of_lt hlo, zero_add]

private theorem testBit_ofDigits_two_pow {w k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (j : ℕ) :
    (Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j =
      if h : j / w < k then (a ⟨j / w, h⟩).testBit (j % w) else false := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hlo : Nat.ofDigits (2 ^ w) (List.ofFn (Fin.init a)) < 2 ^ (w * m) := by
      rw [pow_mul]
      exact Nat.ofDigits_ofFn_lt (Fin.init a) (fun i => ha i.castSucc)
    rw [ofDigits_two_pow_snoc w a, testBit_add_mul_pow_two hlo]
    by_cases hj : j < w * m
    · have hdiv : j / w < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
      have hdiv' : j / w < m + 1 := Nat.lt_succ_of_lt hdiv
      simp only [hj, hdiv', ↓reduceIte, ↓reduceDIte]
      rw [ih (Fin.init a) (fun i => ha i.castSucc)]
      simp only [hdiv, ↓reduceDIte, Fin.init]
      congr 1
    · simp only [hj, ↓reduceIte]
      by_cases hjm : j < w * (m + 1)
      · have hdiv_eq : j / w = m := by
          apply Nat.le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm]))
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        have hlt : j / w < m + 1 := by omega
        have hsub : j - w * m = j % w := by
          have := Nat.div_add_mod j w
          rw [hdiv_eq] at this
          omega
        simp only [hlt, ↓reduceDIte, hsub]
        have hfin : (⟨j / w, hlt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hdiv_eq
        rw [hfin]
      · have hge : ¬ j / w < m + 1 := fun hlt => by
          have hmul := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
          rw [mul_comm] at hmul
          exact hjm hmul
        simp only [hge, ↓reduceDIte]
        exact Nat.testBit_lt_two_pow
          ((ha (Fin.last m)).trans_le (Nat.pow_le_pow_right two_pos (by
            have : w * (m + 1) = w * m + w := by rw [mul_add, mul_one]
            omega)))

private theorem ofDigits_compl_add_two_pow (w : ℕ) {k : ℕ} (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) :
    Nat.ofDigits (2 ^ w) (List.ofFn fun i => 2 ^ w - 1 - a i) +
      Nat.ofDigits (2 ^ w) (List.ofFn a) + 1 = 2 ^ (w * k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hlo := ih (Fin.init a) (fun i => ha i.castSucc)
    have h1 := ofDigits_two_pow_snoc w (fun i => 2 ^ w - 1 - a i)
    have h2 := ofDigits_two_pow_snoc w a
    change Nat.ofDigits (2 ^ w) (List.ofFn fun i => 2 ^ w - 1 - a i) =
      Nat.ofDigits (2 ^ w) (List.ofFn fun i => 2 ^ w - 1 - Fin.init a i) +
        (2 ^ w - 1 - a (Fin.last m)) * 2 ^ (w * m) at h1
    have hB : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 two_pos
    have hadd : (2 ^ w - 1 - a (Fin.last m)) * 2 ^ (w * m) + a (Fin.last m) * 2 ^ (w * m) =
        (2 ^ w - 1) * 2 ^ (w * m) := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (ha (Fin.last m)))]
    have hmul_eq : 2 ^ (w * m) + (2 ^ w - 1) * 2 ^ (w * m) = 2 ^ (w * (m + 1)) := by
      rw [add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel hB, ← pow_add, mul_add, mul_one, add_comm]
    omega

private theorem testBit_sub_pow_two_sub_one {w v j : ℕ} (hv : v < 2 ^ w) :
    (2 ^ w - 1 - v).testBit j = if j < w then !v.testBit j else false := by
  induction w generalizing v j with
  | zero =>
    have hv0 : v = 0 := by omega
    simp [hv0]
  | succ m ih =>
    have hv_hi : v / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hv)
    have hpow : 2 ^ (m + 1) - 1 - v = (1 - v % 2) + 2 * (2 ^ m - 1 - v / 2) := by
      have := Nat.div_add_mod v 2
      have := Nat.one_le_pow m 2 two_pos
      rw [pow_succ']
      omega
    cases j with
    | zero =>
      rw [hpow]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      have : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ j' =>
      rw [hpow, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : ((1 - v % 2) + 2 * (2 ^ m - 1 - v / 2)) / 2 = 2 ^ m - 1 - v / 2 := by
        rw [Nat.add_mul_div_left _ _ two_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv, ih hv_hi]
      simp

private theorem ofDigits_bitOp_eq {w k : ℕ} (hw : 1 ≤ w)
    (a b res : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ w) (hb : ∀ i, b i < 2 ^ w)
    (hres : ∀ i, res i < 2 ^ w) (f : Bool → Bool → Bool) (hf0 : f false false = false)
    (hbit : ∀ (i : Fin k) (j : ℕ), j < w →
      (res i).testBit j = f ((a i).testBit j) ((b i).testBit j)) (j : ℕ) :
    (Nat.ofDigits (2 ^ w) (List.ofFn res)).testBit j =
      f ((Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j)
        ((Nat.ofDigits (2 ^ w) (List.ofFn b)).testBit j) := by
  rw [testBit_ofDigits_two_pow hw res hres, testBit_ofDigits_two_pow hw a ha,
    testBit_ofDigits_two_pow hw b hb]
  split_ifs with h
  · exact hbit ⟨j / w, h⟩ (j % w) (Nat.mod_lt j (by omega))
  · exact hf0.symm

/-! ### 2. Noise-Free Bitwise Complement -/

private theorem vector_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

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
      simpa only [tfheRadixBitNot, vector_get_ofFn] using
        encryptsLimb_negateLimb (ha_lt i) (hA i),
    ofDigits_compl_add_two_pow w a ha_lt, ?_, ?_⟩
  · intro j hj
    have hw : 1 ≤ w := by
      by_contra h0
      have : w = 0 := by omega
      subst this
      omega
    have hdiv : j / w < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
    rw [testBit_ofDigits_two_pow hw (fun i => 2 ^ w - 1 - a i) hres_lt,
      testBit_ofDigits_two_pow hw a ha_lt]
    simp only [hdiv, ↓reduceDIte]
    rw [testBit_sub_pow_two_sub_one (ha_lt ⟨j / w, hdiv⟩)]
    simp [Nat.mod_lt j (by omega : 0 < w)]
  · intro j hj
    apply Nat.testBit_lt_two_pow
    have hlt : Nat.ofDigits (2 ^ w) (List.ofFn fun i => 2 ^ w - 1 - a i) < 2 ^ (w * k) := by
      rw [pow_mul]
      exact Nat.ofDigits_ofFn_lt _ hres_lt
    exact hlt.trans_le (Nat.pow_le_pow_right two_pos hj)

/-! ### 3. Unified Bit-by-Bit Binary Bitwise Operations -/

/-- Unified homomorphic `k`-limb radix-`2 ^ w` binary bitwise evaluator parameterized by
`bitLUT : ℕ → ℕ` on `{0, 1, 2}` (representing the sum of two operand bits). On each limb, folds
over bit positions `j : Fin w` with `fullDomainPBS`, materializes all intermediate PBS outputs via
`materializeLWECt`, and returns a materialized `Vector (LWECiphertext n q) k`. -/
@[expose] def tfheRadixBitOp {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w : ℕ) (bitLUT : ℕ → ℕ)
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
  Vector.ofFn fun i => Fin.foldl w (fun acc j =>
    let bitA := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j.val) % 2)) (A i))
    let bitB := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * 2 ^ w) d q (fun u => (u / 2 ^ j.val) % 2)) (B_ct i))
    let term := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
      (radixLUT (2 * 2 ^ w) d q (fun u => bitLUT u * 2 ^ j.val)) (materializeLWECt (bitA + bitB)))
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
  have h2w : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    simpa only [Fin.foldl_zero] using
      encryptsLimb_mono (Nat.zero_le B_fd) (encryptsLimb_lweConst s_in (by omega))
  | succ j ih =>
    obtain ⟨r, hr_lt, hr_enc, hr_bit⟩ := ih (Nat.le_of_succ_le hm)
    have hpow_lt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right one_lt_two hm
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hm
    have hbitA := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
      (fun u => (u / 2 ^ j) % 2) ctA a (encryptsLimb_mono (le_max_left _ _) hA) (by omega)
    have hbitB := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
      (fun u => (u / 2 ^ j) % 2) ctB b (encryptsLimb_mono (le_max_left _ _) hB) (by omega)
    set bA := (a / 2 ^ j) % 2
    set bB := (b / 2 ^ j) % 2
    have hval_le : bitLUT (bA + bB) ≤ 1 := hLUT _ (by omega)
    have hsumAB_enc := encryptsLimb_mono (by omega : B_fd + B_fd ≤ B_max)
      (encryptsLimb_add (by omega : bA + bB < 2 * 2 ^ w)
        (by simpa only [materializeLWECt_eq] using hbitA)
        (by simpa only [materializeLWECt_eq] using hbitB))
    have hterm_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
      (fun u => bitLUT u * 2 ^ j) _ (bA + bB)
      (by simpa only [materializeLWECt_eq] using hsumAB_enc) (by nlinarith)
    have hacc_lt : r + bitLUT (bA + bB) * 2 ^ j < 2 ^ (j + 1) := by
      rw [pow_succ']
      nlinarith
    have hacc_enc := encryptsLimb_mono (by omega : B_fd + B_fd ≤ B_max)
      (encryptsLimb_add (by omega : r + bitLUT (bA + bB) * 2 ^ j < 2 * 2 ^ w) hr_enc
        (by simpa only [materializeLWECt_eq] using hterm_enc))
    have hout_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys hflat_margin
      id _ (r + bitLUT (bA + bB) * 2 ^ j)
      (by simpa only [materializeLWECt_eq] using hacc_enc)
      (by
        dsimp only [id]
        have hlt := hacc_lt.trans_le hpow_le
        have := Nat.two_pow_pos w
        omega)
    refine ⟨r + bitLUT (bA + bB) * 2 ^ j, hacc_lt, ?_, fun t ht => ?_⟩
    · rw [Fin.foldl_succ_last]
      simpa only [Fin.val_castSucc, Fin.val_last, materializeLWECt_eq, id_eq] using hout_enc
    · rw [testBit_add_mul_pow_two hr_lt]
      by_cases htj : t < j
      · simp only [htj, ↓reduceIte]
        exact hr_bit t htj
      · have heq : t = j := by omega
        subst heq
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        have : bitLUT (bA + bB) = 0 ∨ bitLUT (bA + bB) = 1 := by omega
        rcases this with h0 | h1
        · simp [h0, bA, bB]
        · simp [h1, bA, bB]

/-- Correctness of `tfheRadixBitOp`: under a `(k, w)`-independent flat-bucket margin on
`max B_in (2 * B_fd)` (guarded by `k ≠ 0 → 1 ≤ w →`), produces limbs `res i < 2 ^ w` with
noise `≤ B_fd` satisfying bit-for-bit evaluation of `bitLUT` on the summed operand bits. -/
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
      simpa only [tfheRadixBitOp, vector_get_ofFn] using
        foldl_bitOp_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hw
          (hBd hk hw) s_in cbk ksk (hkeys hk hw) (hflat_margin hk hw) bitLUT hLUT
          (A i) (B_ct i) (a i) (b i) (hA i) (hB_ct i) w le_rfl
    choose res hres_lt hres_enc hres_bit using hex
    exact ⟨res, hres_lt, hres_enc, hres_bit⟩
  · have hw0 : w = 0 := by omega
    subst hw0
    exact ⟨fun _ => 0, fun _ => by simp, fun i => by
        simpa only [tfheRadixBitOp, vector_get_ofFn, Fin.foldl_zero] using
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
  · refine ofDigits_bitOp_eq hw a b res ha_lt hb_lt hres_lt f hf0 (fun i t ht => ?_) j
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
radix-`2 ^ w` unsigned integers with `(k, w)`-independent flat-bucket margin. -/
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
radix-`2 ^ w` unsigned integers with `(k, w)`-independent flat-bucket margin. -/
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
radix-`2 ^ w` unsigned integers with `(k, w)`-independent flat-bucket margin. -/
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

/-! ### 4. Constant-Amount Logical Left and Right Shifts -/

/-- Homomorphic constant-amount logical left shift on `k`-limb radix-`2 ^ w` ciphertexts: splits
`s = q_s * w + r_s` (`q_s = s / w`, `r_s = s % w`), combines at most two shifted limb
contributions via materialized `fullDomainPBS` calls, and returns a materialized
`Vector (LWECiphertext n q) k`. -/
@[expose] def tfheRadixShl {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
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

private theorem encryptsLimb_shift_combine {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      2 * (2 * d * max B_in
          (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
            b_out ℓ_out) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    {lo_val hi_val : ℕ} (hsum_lt : lo_val + hi_val < 2 ^ w)
    {lo_ct hi_ct : LWECiphertext n q}
    (hlo : EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out) lo_ct lo_val)
    (hhi : EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out) hi_ct hi_val) :
    EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out)
      (materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
        (radixLUT (2 * 2 ^ w) d q id) (materializeLWECt (lo_ct + hi_ct)))) (lo_val + hi_val) := by
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  have hsum_enc := encryptsLimb_mono (by omega : B_fd + B_fd ≤ max B_in (2 * B_fd))
    (encryptsLimb_add (by omega) hlo hhi)
  simpa only [materializeLWECt_eq, id_eq] using
    encryptsLimb_fullDomainPBS (2 ^ w) (max B_in (2 * B_fd))
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk
      hkeys hflat_margin id _ _
      (by simpa only [materializeLWECt_eq] using hsum_enc)
      (by
        dsimp only [id]
        have := Nat.two_pow_pos w
        omega)

private theorem div_pow_lt_of_lt_pow {a w r : ℕ} (hr : r ≤ w) (ha : a < 2 ^ w) :
    a / 2 ^ (w - r) < 2 ^ r :=
  Nat.div_lt_of_lt_mul (by
    rw [← pow_add, Nat.sub_add_cancel hr]
    exact ha)

private theorem shl_limb_lt {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (i : Fin k) :
    let q_s := s / w
    let r_s := s % w
    (if q_s ≤ i.val then
      (a ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ * 2 ^ r_s) % 2 ^ w
     else 0) +
    (if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
      a ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩ /
        2 ^ (w - r_s)
     else 0) < 2 ^ w := by
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hpow_split : 2 ^ w = 2 ^ (w - r_s) * 2 ^ r_s := by
    rw [← pow_add, Nat.sub_add_cancel hqr.le]
  by_cases h1 : q_s ≤ i.val
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r_s ≠ 0 ∧ q_s + 1 ≤ i.val
    · simp only [h2.1, h2.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hpow_split, Nat.mul_mod_mul_right]
      exact mul_mod_mul_add_lt (Nat.two_pow_pos _)
        (div_pow_lt_of_lt_pow hqr.le (ha _))
    · simp only [h2, ↓reduceIte, add_zero]
      exact Nat.mod_lt _ (Nat.two_pow_pos w)
  · have h2 : ¬ (r_s ≠ 0 ∧ q_s + 1 ≤ i.val) := by omega
    simp only [h1, h2, ↓reduceIte, add_zero]
    exact Nat.two_pow_pos w

private theorem mul_add_div_mod_eq {w q r x : ℕ} (hw : 0 < w) (hr : r < w) (hx : x = w * q + r) :
    x / w = q ∧ x % w = r :=
  ⟨by rw [hx, Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero],
   by rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem mod_two_pow_lt_two_mul (x w : ℕ) : x % 2 ^ w < 2 * 2 ^ w := by
  have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
  omega

private theorem shl_testBit_of_lt {w s k j : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (hj_eq : j = w * (j / w) + j % w) (hdiv : j / w < k) (hjs : j < s) :
    let q_s := s / w
    let r_s := s % w
    ((if q_s ≤ j / w then
        (a ⟨j / w - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv⟩ * 2 ^ r_s) % 2 ^ w
      else 0) +
     (if r_s ≠ 0 ∧ q_s + 1 ≤ j / w then
        a ⟨j / w - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hdiv⟩ /
          2 ^ (w - r_s)
      else 0)).testBit (j % w) = false := by
  have hs_eq : s = w * (s / w) + s % w := (Nat.div_add_mod s w).symm
  have hqr : s % w < w := Nat.mod_lt s (by omega)
  have h2 : ¬ (s % w ≠ 0 ∧ s / w + 1 ≤ j / w) := fun h => by
    have := Nat.mul_le_mul_left w h.2
    rw [mul_add, mul_one] at this
    omega
  simp only [h2, ↓reduceIte, add_zero]
  by_cases h1 : s / w ≤ j / w
  · have hrt : j % w < s % w := by nlinarith
    simp only [h1, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
      decide_eq_false (not_le.mpr hrt), Bool.false_and, Bool.and_false]
  · simp only [h1, ↓reduceIte, Nat.zero_testBit]

private theorem shl_testBit_eq {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) :
    let q_s := s / w
    let r_s := s % w
    let res : Fin k → ℕ := fun i =>
      (if q_s ≤ i.val then
        (a ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ * 2 ^ r_s) % 2 ^ w
       else 0) +
      (if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
        a ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩ /
          2 ^ (w - r_s)
       else 0)
    (∀ i, res i < 2 ^ w) ∧
    Nat.ofDigits (2 ^ w) (List.ofFn res) =
      (Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k) := by
  intro q_s r_s res
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  have hpow_split : 2 ^ w = 2 ^ (w - r_s) * 2 ^ r_s := by
    rw [← pow_add, Nat.sub_add_cancel hqr.le]
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => shl_limb_lt (s := s) hw a ha i
  refine ⟨hres_lt, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits_two_pow hw res hres_lt, Nat.testBit_mod_two_pow]
  by_cases hjk : j < w * k
  · have hdiv : j / w < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
    have hj_eq : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
    have hjm_lt : j % w < w := Nat.mod_lt j (by omega)
    simp only [hjk, hdiv, ↓reduceDIte, Bool.true_and, decide_true]
    by_cases hjs : j < s
    · rw [Nat.testBit_mul_two_pow, decide_eq_false (not_le.mpr hjs), Bool.false_and]
      exact shl_testBit_of_lt hw a hj_eq hdiv hjs
    · rw [Nat.testBit_mul_two_pow, decide_eq_true (not_lt.mp hjs), Bool.true_and,
        testBit_ofDigits_two_pow hw a ha]
      have hq_le : q_s ≤ j / w :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm]
          omega)
      simp only [res, hq_le, ↓reduceIte]
      have hhi_lt : ∀ h : j / w - q_s - 1 < k,
          a ⟨j / w - q_s - 1, h⟩ / 2 ^ (w - r_s) < 2 ^ r_s := fun _ =>
        div_pow_lt_of_lt_pow hqr.le (ha _)
      by_cases hrm : r_s ≤ j % w
      · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s) + (j % w - r_s) by
            have := Nat.mul_le_mul_left w hq_le
            rw [Nat.mul_sub_left_distrib]
            omega)
        by_cases h2 : r_s ≠ 0 ∧ q_s + 1 ≤ j / w
        · simp only [h2.1, h2.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
          rw [add_comm, hpow_split, Nat.mul_mod_mul_right, testBit_add_mul_pow_two (hhi_lt _)]
          simp only [not_lt.mpr hrm, ↓reduceIte, Nat.testBit_mod_two_pow,
            show j % w - r_s < w - r_s by omega, decide_true, Bool.true_and, hd,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv, ↓reduceDIte, hm]
        · simp only [h2, ↓reduceIte, add_zero, Nat.testBit_mod_two_pow, hjm_lt, decide_true,
            Bool.true_and, Nat.testBit_mul_two_pow, decide_eq_true hrm, hd,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv, ↓reduceDIte, hm]
      · have hq1 : q_s + 1 ≤ j / w := by nlinarith
        obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s - 1) + (j % w + (w - r_s)) by
            have := Nat.mul_le_mul_left w hq1
            rw [mul_add, mul_one] at this
            rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
            omega)
        simp only [show r_s ≠ 0 by omega, hq1, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [add_comm, hpow_split, Nat.mul_mod_mul_right, testBit_add_mul_pow_two (hhi_lt _)]
        simp only [not_le.mp hrm, ↓reduceIte, Nat.testBit_div_two_pow, hd,
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hdiv, ↓reduceDIte, hm]
  · have hnot : ¬ j / w < k := fun hlt => by
      have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      nlinarith
    simp only [hjk, hnot, ↓reduceDIte, decide_false, Bool.false_and]

/-- Correctness of `tfheRadixShl`: computes exact `(a * 2 ^ s) % 2 ^ (w * k)` with noise `≤ B_fd`
on every limb and flat-bucket margin on `max B_in (2 * B_fd)` guarded sharply by `s < w * k →`. -/
theorem tfheRadixShl_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hw : k ≠ 0 → 1 ≤ w) (hBd : s < w * k → 2 ^ w ∣ d)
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
  by_cases hk : k = 0
  · subst hk
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  have hw' : 1 ≤ w := hw hk
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set B_max := max B_in (2 * B_fd)
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  obtain ⟨hres_lt, hval⟩ := shl_testBit_eq (s := s) hw' a ha_lt
  refine ⟨_, hres_lt, fun i => ?_, hval⟩
  simp only [tfheRadixShl, vector_get_ofFn, materializeLWECt_eq]
  by_cases hlo_c : q_s ≤ i.val
  · have hswk : s < w * k := by
      have := i.isLt
      nlinarith
    have hlo_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (hBd hswk) s_in cbk ksk
      (hkeys hswk) (hflat_margin hswk) (fun u => (u * 2 ^ r_s) % 2 ^ w)
      (A ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      (a ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      (encryptsLimb_mono (le_max_left _ _) (hA _)) (mod_two_pow_lt_two_mul _ w)
    simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c, ↓reduceIte]
    by_cases hhi_c : r_s ≠ 0 ∧ q_s + 1 ≤ i.val
    · simp only [hhi_c.1, hhi_c.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      have hhi_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
        b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (hBd hswk) s_in cbk ksk
        (hkeys hswk) (hflat_margin hswk) (fun u => u / 2 ^ (w - r_s))
        (A ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩)
        (a ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩)
        (encryptsLimb_mono (le_max_left _ _) (hA _))
        (lt_of_lt_of_le (div_pow_lt_of_lt_pow hqr.le (ha_lt _))
          (le_trans (Nat.pow_le_pow_right two_pos hqr.le) (by omega)))
      have hlt_sum := hres_lt i
      dsimp only at hlt_sum
      simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c, hhi_c.1, hhi_c.2,
        and_self, ↓reduceIte, ne_eq, not_false_eq_true] at hlt_sum
      simpa only [materializeLWECt_eq] using
        encryptsLimb_shift_combine w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          (hBd hswk) s_in cbk ksk (hkeys hswk) (hflat_margin hswk) hlt_sum hlo_enc hhi_enc
    · simp only [hhi_c, ↓reduceIte, add_zero]
      exact hlo_enc
  · simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c,
      show ¬ (r_s ≠ 0 ∧ q_s + 1 ≤ i.val) by omega, ↓reduceIte, add_zero]
    exact encryptsLimb_mono (Nat.zero_le B_fd)
      (encryptsLimb_lweConst (M := 2 * 2 ^ w) (q := q) (v := 0) s_in (by
        have := Nat.two_pow_pos w
        omega))

/-- Homomorphic constant-amount logical right shift on `k`-limb radix-`2 ^ w` ciphertexts: splits
`s = q_s * w + r_s` (`q_s = s / w`, `r_s = s % w`), combines at most two shifted limb
contributions via materialized `fullDomainPBS` calls, and returns a materialized
`Vector (LWECiphertext n q) k`. -/
@[expose] def tfheRadixShr {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A : Fin k → LWECiphertext n q) : Vector (LWECiphertext n q) k :=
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

private theorem shr_limb_lt {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (i : Fin k) :
    let q_s := s / w
    let r_s := s % w
    (if h : i.val + q_s < k then a ⟨i.val + q_s, h⟩ / 2 ^ r_s else 0) +
    (if h : r_s ≠ 0 ∧ i.val + q_s + 1 < k then
      (a ⟨i.val + q_s + 1, h.2⟩ * 2 ^ (w - r_s)) % 2 ^ w else 0) < 2 ^ w := by
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hpow_split : 2 ^ w = 2 ^ r_s * 2 ^ (w - r_s) := by
    rw [← pow_add, Nat.add_sub_cancel' hqr.le]
  by_cases h1 : i.val + q_s < k
  · simp only [h1, ↓reduceDIte]
    have hlo_lt : a ⟨i.val + q_s, h1⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
      simpa only [Nat.sub_sub_self hqr.le] using
        div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha _)
    by_cases h2 : r_s ≠ 0 ∧ i.val + q_s + 1 < k
    · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
      rw [hpow_split, Nat.mul_mod_mul_right, add_comm]
      exact mul_mod_mul_add_lt (Nat.two_pow_pos _) hlo_lt
    · simp only [h2, ↓reduceDIte, add_zero]
      exact hlo_lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le w r_s))
  · have h2 : ¬ (r_s ≠ 0 ∧ i.val + q_s + 1 < k) := by omega
    simp only [h1, h2, ↓reduceDIte, add_zero]
    exact Nat.two_pow_pos w

private theorem shr_testBit_eq {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) :
    let q_s := s / w
    let r_s := s % w
    let res : Fin k → ℕ := fun i =>
      (if h : i.val + q_s < k then a ⟨i.val + q_s, h⟩ / 2 ^ r_s else 0) +
      (if h : r_s ≠ 0 ∧ i.val + q_s + 1 < k then
        (a ⟨i.val + q_s + 1, h.2⟩ * 2 ^ (w - r_s)) % 2 ^ w else 0)
    (∀ i, res i < 2 ^ w) ∧
    Nat.ofDigits (2 ^ w) (List.ofFn res) = Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s := by
  intro q_s r_s res
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  have hpow_split : 2 ^ w = 2 ^ r_s * 2 ^ (w - r_s) := by
    rw [← pow_add, Nat.add_sub_cancel' hqr.le]
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => shr_limb_lt (s := s) hw a ha i
  refine ⟨hres_lt, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits_two_pow hw res hres_lt, Nat.testBit_div_two_pow,
    testBit_ofDigits_two_pow hw a ha, add_comm j s]
  have hj_eq : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
  have hjm_lt : j % w < w := Nat.mod_lt j (by omega)
  by_cases h1 : j / w + q_s < k
  · have hdiv_lt : j / w < k := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
    dsimp only [res]
    simp only [hdiv_lt, h1, ↓reduceDIte]
    have hlo_lt : a ⟨j / w + q_s, h1⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
      simpa only [Nat.sub_sub_self hqr.le] using
        div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha _)
    by_cases hrm : j % w < w - r_s
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s) + (j % w + r_s) by
          rw [Nat.mul_add]
          omega)
      by_cases h2 : r_s ≠ 0 ∧ j / w + q_s + 1 < k
      · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [hpow_split, Nat.mul_mod_mul_right, testBit_add_mul_pow_two hlo_lt]
        simp only [hrm, ↓reduceIte, Nat.testBit_div_two_pow, hd, h1, ↓reduceDIte, hm]
      · simp only [h2, ↓reduceDIte, add_zero, Nat.testBit_div_two_pow, hd, h1, hm]
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s + 1) + (j % w - (w - r_s)) by
          rw [Nat.mul_add, Nat.mul_add, mul_one]
          omega)
      by_cases h2 : j / w + q_s + 1 < k
      · simp only [show r_s ≠ 0 by omega, h2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [hpow_split, Nat.mul_mod_mul_right, testBit_add_mul_pow_two hlo_lt]
        simp only [hrm, ↓reduceIte, Nat.testBit_mod_two_pow,
          show j % w - (w - r_s) < r_s by omega, decide_true, Bool.true_and, hd, h2,
          ↓reduceDIte, hm]
      · have hnot_hd : ¬ (s + j) / w < k := by
          rw [hd]
          exact h2
        simp only [show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) from fun h => h2 h.2,
          hnot_hd, ↓reduceDIte, add_zero]
        exact Nat.testBit_lt_two_pow
          (hlo_lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hrm)))
  · have hge : ¬ (s + j) / w < k := fun hlt => by
      have hmul := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      rw [mul_comm] at hmul
      have hmk := Nat.mul_le_mul_left w (not_lt.mp h1)
      rw [Nat.mul_add] at hmk
      omega
    simp only [hge, ↓reduceDIte]
    by_cases hdiv_lt : j / w < k
    · dsimp only [res]
      simp only [hdiv_lt, h1, show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) by omega,
        ↓reduceDIte, add_zero]
      exact Nat.zero_testBit (j % w)
    · simp only [hdiv_lt, ↓reduceDIte]

/-- Correctness of `tfheRadixShr`: computes exact `a / 2 ^ s` with noise `≤ B_fd` on every limb
and flat-bucket margin on `max B_in (2 * B_fd)` guarded sharply by `s < w * k →`. -/
theorem tfheRadixShr_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hw : k ≠ 0 → 1 ≤ w) (hBd : s < w * k → 2 ^ w ∣ d)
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
  by_cases hk : k = 0
  · subst hk
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  have hw' : 1 ≤ w := hw hk
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set B_max := max B_in (2 * B_fd)
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  obtain ⟨hres_lt, hval⟩ := shr_testBit_eq (s := s) hw' a ha_lt
  refine ⟨_, hres_lt, fun i => ?_, hval⟩
  simp only [tfheRadixShr, vector_get_ofFn, materializeLWECt_eq]
  by_cases hlo_c : i.val + q_s < k
  · have hswk : s < w * k := by nlinarith
    have hlo_lt : a ⟨i.val + q_s, hlo_c⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
      simpa only [Nat.sub_sub_self hqr.le] using
        div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha_lt _)
    have hlo_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (hBd hswk) s_in cbk ksk
      (hkeys hswk) (hflat_margin hswk) (fun u => u / 2 ^ r_s)
      (A ⟨i.val + q_s, hlo_c⟩) (a ⟨i.val + q_s, hlo_c⟩)
      (encryptsLimb_mono (le_max_left _ _) (hA _))
      (lt_of_lt_of_le hlo_lt
        (le_trans (Nat.pow_le_pow_right two_pos (Nat.sub_le w r_s)) (by omega)))
    simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c, ↓reduceDIte]
    by_cases hhi_c : r_s ≠ 0 ∧ i.val + q_s + 1 < k
    · simp only [hhi_c.1, hhi_c.2, and_self, ↓reduceDIte, ↓reduceIte, ne_eq, not_false_eq_true]
      have hhi_enc := encryptsLimb_fullDomainPBS (2 ^ w) B_max
        b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (hBd hswk) s_in cbk ksk
        (hkeys hswk) (hflat_margin hswk) (fun u => (u * 2 ^ (w - r_s)) % 2 ^ w)
        (A ⟨i.val + q_s + 1, hhi_c.2⟩) (a ⟨i.val + q_s + 1, hhi_c.2⟩)
        (encryptsLimb_mono (le_max_left _ _) (hA _)) (mod_two_pow_lt_two_mul _ w)
      have hlt_sum := hres_lt i
      dsimp only at hlt_sum
      simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c, hhi_c.1, hhi_c.2,
        and_self, ↓reduceDIte, ne_eq, not_false_eq_true] at hlt_sum
      simpa only [materializeLWECt_eq] using
        encryptsLimb_shift_combine w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          (hBd hswk) s_in cbk ksk (hkeys hswk) (hflat_margin hswk) hlt_sum hlo_enc hhi_enc
    · simp only [hhi_c, ↓reduceDIte, add_zero]
      exact hlo_enc
  · simp only [show s / w = q_s from rfl, show s % w = r_s from rfl, hlo_c,
      show ¬ (r_s ≠ 0 ∧ i.val + q_s + 1 < k) by omega, ↓reduceDIte, add_zero]
    exact encryptsLimb_mono (Nat.zero_le B_fd)
      (encryptsLimb_lweConst (M := 2 * 2 ^ w) (q := q) (v := 0) s_in (by
        have := Nat.two_pow_pos w
        omega))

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
      (fun _ => by decide) (fun _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ => witBW_validKeys) (fun _ => by decide) _ _ ha_lt hA
  obtain ⟨r_shr, h_shr_lt, h_shr_enc, h_shr_val⟩ :=
    tfheRadixShr_correct (k := 4) 2 3
      (fullDomainPBSNoiseBound 1 16 1 28 1 1 1 28 1 1 28 1 1 28) 1 1 1 1 28 1 1 1 1
      (fun _ => by decide) (fun _ => by decide) ![true] witBW_CBK witBW_KSK
      (fun _ => witBW_validKeys) (fun _ => by decide) _ _ ha_lt hA
  exact ⟨⟨r_shl, h_shl_lt, h_shl_enc, by
      rw [h_shl_val]
      decide⟩,
    ⟨r_shr, h_shr_lt, h_shr_enc, by
      rw [h_shr_val]
      decide⟩⟩

-- W3: Boundary witness for `k = 0`, `w = 0, k = 4` (bitwise AND), `k = 0, w = 0` (SHL), and
-- `s = 8 = w * k` (shifts) at non-divisible `d = 3`, even modulus `q = 4`, and invalid keys.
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
    fun cbk ksk => ?_, fun cbk ksk A a ha hA => ?_⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixBitAnd_correct (k := 0) (d := 3) (q := 4)
      2 0 1 1 1 1 1 0 0 0 0 (fun h _ => absurd rfl h) ![false] cbk ksk
      (fun h _ => absurd rfl h) (fun h _ => absurd rfl h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨r, he, hv⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixBitAnd_correct (k := 4) (d := 3) (q := 4)
      0 0 1 1 1 1 1 0 0 0 0 (fun _ h => absurd h (by decide)) ![false] cbk ksk
      (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)) A B_ct a b ha hb hA hB
    exact ⟨r, he, hv⟩
  · obtain ⟨r, _, he, hv⟩ := tfheRadixShl_correct (k := 0) (d := 3) (q := 4)
      0 5 0 1 1 1 1 1 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd h (by decide))
      ![false] cbk ksk (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨r, he, hv⟩
  · obtain ⟨r_shl, _, he_shl, hshl⟩ := tfheRadixShl_correct (k := 4) (d := 3) (q := 4)
      2 8 0 1 1 1 1 1 0 0 0 0 (fun _ => by decide) (fun h => absurd h (by decide)) ![false] cbk ksk
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) A a ha hA
    obtain ⟨r_shr, _, he_shr, hshr⟩ := tfheRadixShr_correct (k := 4) (d := 3) (q := 4)
      2 8 0 1 1 1 1 1 0 0 0 0 (fun _ => by decide) (fun h => absurd h (by decide)) ![false] cbk ksk
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) A a ha hA
    exact ⟨⟨r_shl, he_shl, hshl⟩, ⟨r_shr, he_shr, hshr⟩⟩

end Cslib.Crypto.RLWE.TFHE
