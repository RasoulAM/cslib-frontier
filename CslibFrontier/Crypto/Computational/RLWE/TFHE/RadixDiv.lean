/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMul
public import CslibFrontier.Init

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.Nat.OfDigits
import Mathlib.Tactic.Linarith

/-!
# Homomorphic Arbitrary-Width Restoring Radix-`2 ^ w` Division for TFHE

Formalizes deterministic unsigned restoring integer division and remainder over `k` radix-`2 ^ w`
limbs (`w * k` bits) on `LWECiphertext n q` using `fullDomainPBS` and the carry-buffer
`EncryptsLimb (2 * 2 ^ w)` encoding from `TFHE.RadixArith` and `TFHE.RadixMul` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]), expressing integer values via
`Nat.ofDigits (2 ^ w) (List.ofFn ·)` from `CslibFrontier.Foundations.Data.Nat.Radix`:

1. **Restoring binary-step division (`tfheRadixDivModRem`, `tfheRadixDivModStep`,
   `tfheRadixDivMod`)**: guards `w * k = 0` immediately by returning
   `Vector.replicate k (lweConst 2 q 0)` with zero bootstraps and without evaluating `2 ^ w`;
   otherwise materializes `aVec` and `bExt` once before folding `w * k` MSB-first calls to
   `tfheRadixDivModStep`. Each step delegates to `tfheRadixDivModRem` (extracts the dividend bit
   via `fullDomainPBS`, shifts and adds into a `(k + 1)`-limb remainder via `tfheRadixAdd`,
   trial-subtracts the zero-extended divisor via `tfheRadixSub`, and restores the low `k`
   remainder limbs via `tfheRadixSelect` using the carry-out bit `cout` directly, `cout = 1` iff
   divisor `≤` shifted remainder, avoiding an extra negation bootstrap) and shifts `cout` into the
   quotient via `tfheRadixAdd`.
2. **`k`-independent correctness for a fixed limb width `w` (`tfheRadixDivModRem_correct`,
   `tfheRadixDivModStep_correct`, `tfheRadixDivMod_correct`,
   `tfheRadixDivMod_decode_correct`)**: preserves a single unified
   invariant `b_val * q_s + r_s = a_val / 2 ^ (w * k - s)` (with `r_s < b_val` when `b_val ≠ 0` and
   `q_s = 2 ^ s - 1` when `b_val = 0`) under a single flat-bucket margin on
   `max B_in B_fd + 2 * B_fd` (`k`-independent for a fixed limb width `w`, routing `tfheRadixSub`
   through `tfheRadixSub_correct_asym`). For `b_val ≠ 0`, outputs equal `a_val / b_val` and
   `a_val % b_val`; for `b_val = 0`, outputs equal `(2 ^ w) ^ k - 1` and `a_val` (matching
   restoring hardware division when `w * k ≠ 0`, and `0, 0` when `w * k = 0`).

## Scope

* All results are deterministic algebraic phase identities and worst-case `ℓ_∞` bounds over
  `LWECiphertext n q` built directly on `TFHE.RadixArith` (`EncryptsLimb`, `lweConst`, `radixLUT`,
  `ValidFDPBSKeys`, `encryptsLimb_fullDomainPBS`, `budget_of_flat_margin`, `flatMargin_mono`,
  `tfheRadixAdd`, `tfheRadixSub`, `tfheRadixSub_correct_asym`) and `TFHE.RadixMul`
  (`tfheRadixSelect`).
* `B_fd := fullDomainPBSNoiseBound ...` and the flat-bucket margin on `max B_in B_fd + 2 * B_fd`
  depend only on `w`, `d`, `q`, `B_in`, secret weight, and key bounds, never on `k`.
* Degenerate cases (`k = 0` or `w = 0`, where `w * k = 0`) perform zero bootstraps, avoid
  evaluating `2 ^ w`, and return `Vector.replicate k (lweConst 2 q 0)` with zero noise: `hBd`,
  `ValidFDPBSKeys`, `hflat_margin`, `hA`, and `hB_ct` are all guarded on `k ≠ 0 → 1 ≤ w →`, and
  `tfheRadixDivMod_decode_correct` requires no separate decoding budget hypothesis (deriving the
  `w * k ≠ 0` budget via `RadixArith.budget_of_flat_margin`).
* Both accumulator vectors and outputs are materialized as `Vector (LWECiphertext n q) k` (and
  single-ciphertext intermediates via `materializeLWECt`). Runtime cost certificates, probabilistic
  noise bounds, signed division, and computational/circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModRem`: single-bit dividend extract, shift-add,
  trial-subtract, and restore step returning `(cout, rem_next)`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModStep`: single MSB-first restoring division step over
  materialized `aVec` and `bExt` vectors.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivMod`: `k`-limb restoring radix-`2 ^ w` integer division
  returning `(quot, rem)` as a pair of materialized `Vector (LWECiphertext n q) k` values.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModRem_correct`: single-step remainder/carry correctness
  under the tightened asymmetric flat-bucket margin `max B_in B_fd + 2 * B_fd`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivModStep_correct`: single-step invariant preservation with
  tightened asymmetric flat-bucket margin `max B_in B_fd + 2 * B_fd`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivMod_correct`: exact quotient/remainder invariant (including
  the totalized `b_val = 0` case and sharp `k ≠ 0 → 1 ≤ w →` guards).
* `Cslib.Crypto.RLWE.TFHE.tfheRadixDivMod_decode_correct`: `ZMod.modulusSwitch (2 * 2 ^ w)`
  decoding corollary with no extra budget hypothesis.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### 1. Restoring Radix-`2 ^ w` Division Algorithm -/

/-- Single-bit remainder trial-subtract-and-restore subroutine: extracts dividend bit `idx`,
shifts `rem` left via `tfheRadixAdd`, trial-subtracts `bExt` via `tfheRadixSub`, and restores the
low `k` remainder limbs via `tfheRadixSelect` using `cout` directly. -/
@[expose] def tfheRadixDivModRem {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k)
    (bExt : Vector (LWECiphertext n q) (k + 1))
    (rem : Vector (LWECiphertext n q) k)
    (step : Fin (w * k)) :
    LWECiphertext n q × Vector (LWECiphertext n q) k :=
  let B := 2 ^ w
  let zeroCt := lweConst (n := n) (2 * B) q 0
  let idx := w * k - 1 - step.val
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    have := step.isLt
    simp [h0] at this
  have hi : idx / w < k := Nat.div_lt_of_lt_mul (by omega)
  let bit_a := materializeLWECt (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk
    (radixLUT (2 * B) d q (fun u => (u / 2 ^ (idx % w)) % 2)) (aVec.get ⟨idx / w, hi⟩))
  let rem_ext := Fin.snoc rem.get zeroCt
  let rem2 := Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
    rem_ext rem_ext bit_a).1
  let sub := tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk rem2.get bExt.get
  let cout := materializeLWECt sub.2
  let diff_k := Vector.ofFn (fun i : Fin k => sub.1 i.castSucc)
  let rem_next := tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk cout
    diff_k.get (fun i => rem2.get i.castSucc)
  (cout, rem_next)

/-- Single MSB-first binary restoring division step over materialized dividend and zero-extended
divisor vectors `aVec` and `bExt`, composing `tfheRadixDivModRem` with a quotient shift-add. -/
@[expose] def tfheRadixDivModStep {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (aVec : Vector (LWECiphertext n q) k)
    (bExt : Vector (LWECiphertext n q) (k + 1))
    (quot rem : Vector (LWECiphertext n q) k)
    (step : Fin (w * k)) :
    Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k :=
  let B := 2 ^ w
  let (cout, rem_next) :=
    tfheRadixDivModRem w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt rem step
  let quot_next := Vector.ofFn (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk
    quot.get quot.get cout).1
  (quot_next, rem_next)

/-- Homomorphic `k`-limb unsigned restoring integer division and remainder in radix `2 ^ w`:
returns `Vector.replicate k (lweConst 2 q 0)` immediately when `w * k = 0` (avoiding `2 ^ w`
evaluation), and otherwise materializes `aVec` and `bExt` once before folding `w * k` calls to
`tfheRadixDivModStep`. -/
@[expose] def tfheRadixDivMod {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) :
    Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k :=
  if w * k = 0 then
    let zeroCt := lweConst (n := n) 2 q 0
    (Vector.replicate k zeroCt, Vector.replicate k zeroCt)
  else
    let B := 2 ^ w
    let zeroCt := lweConst (n := n) (2 * B) q 0
    let init : Vector (LWECiphertext n q) k := Vector.replicate k zeroCt
    let aVec := Vector.ofFn A
    let bExt := Vector.ofFn (Fin.snoc B_ct zeroCt)
    Fin.foldl (w * k) (fun (quot, rem) step =>
      tfheRadixDivModStep w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt quot rem step)
      (init, init)

/-! ### 2. Pure Arithmetic and Single-Step Correctness -/

private theorem ofDigits_eq_zero_of_mul_eq_zero {w k : ℕ} (hwk : w * k = 0)
    (x : Fin k → ℕ) (hx : ∀ i, x i < 2 ^ w) :
    Nat.ofDigits (2 ^ w) (List.ofFn x) = 0 := by
  rw [Nat.ofDigits_ofFn_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases Nat.mul_eq_zero.mp hwk with hw0 | hk0
  · subst hw0
    have hxi := hx i
    simp [show x i = 0 by simpa using hxi]
  · subst hk0
    exact i.elim0

private theorem ofDigits_init_eq_of_lt {B k : ℕ} (x : Fin (k + 1) → ℕ)
    (hx : Nat.ofDigits B (List.ofFn x) < B ^ k) :
    Nat.ofDigits B (List.ofFn (Fin.init x)) = Nat.ofDigits B (List.ofFn x) := by
  have hs := Cslib.ForMathlib.Nat.ofDigits_ofFn_split_last B x
  have h0 : x (Fin.last k) = 0 := Nat.eq_zero_of_not_pos fun hp =>
    not_le_of_gt hx ((Nat.le_mul_of_pos_left _ hp).trans (hs ▸ Nat.le_add_left _ _))
  simpa only [h0, zero_mul, add_zero] using hs.symm

private theorem no_carry_of_lt {B m x c : ℕ} {s : Fin m → ℕ}
    (hval : Nat.ofDigits B (List.ofFn s) + c * B ^ m = x) (hlt : x < B ^ m) :
    Nat.ofDigits B (List.ofFn s) = x := by
  have hc0 : c = 0 := by
    by_contra hne
    have hge := Nat.le_mul_of_pos_left (B ^ m) (Nat.pos_of_ne_zero hne)
    omega
  simpa [hc0] using hval

private theorem two_le_pow_of_fin {w k : ℕ} (step : Fin (w * k)) : 2 ≤ 2 ^ w := by
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by have := step.isLt; simp [h0] at this
  simpa using Nat.pow_le_pow_right two_pos hw

private theorem snoc_zero_enc {n q B B_err k : ℕ} {s_in : Fin n → Bool}
    {X : Fin k → LWECiphertext n q} {x : Fin k → ℕ} (hB : 0 < B)
    (hX : ∀ i, EncryptsLimb (2 * B) s_in B_err (X i) (x i)) :
    ∀ i : Fin (k + 1),
      EncryptsLimb (2 * B) s_in B_err
        (Fin.snoc (α := fun _ => LWECiphertext n q) X (lweConst (n := n) (2 * B) q 0) i)
        (Fin.snoc (α := fun _ => ℕ) x 0 i) :=
  Fin.lastCases
    (by
      simpa only [Fin.snoc_last] using
        encryptsLimb_mono (Nat.zero_le B_err) (encryptsLimb_lweConst s_in (by omega)))
    (fun j => by simpa only [Fin.snoc_castSucc] using hX j)

private theorem extractBit_eq {w k idx : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ w)
    (hidx : idx < w * k) :
    (a ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩ / 2 ^ (idx % w)) % 2 =
      (Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ idx) % 2 := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  have hbit : (a ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩).testBit (idx % w) =
      (Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit idx := by
    rw [← Nat.ofDigits_ofFn_div_mod a ha ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩,
      Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt idx hw), Bool.true_and,
      ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.add_comm, Nat.div_add_mod]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at hbit
  omega

private theorem restoring_step_arith {B k s q_s r_s bit_a b_val pref pref' : ℕ}
    (hB2 : 2 ≤ B) (hbit : bit_a < 2) (hb_lt : b_val < B ^ k)
    (hpref' : pref' = 2 * pref + bit_a) (hpref'_lt : pref' < B ^ k)
    (hpow_le : 2 ^ (s + 1) ≤ B ^ k) (heq : b_val * q_s + r_s = pref)
    (hr_bd : b_val ≠ 0 → r_s < b_val) (hq_zero : b_val = 0 → q_s = 2 ^ s - 1) :
    let rem2 := 2 * r_s + bit_a
    let cout := if b_val ≤ rem2 then 1 else 0
    let r_next := if b_val ≤ rem2 then rem2 - b_val else rem2
    let q_next := 2 * q_s + cout
    rem2 < B ^ (k + 1) ∧ r_next < B ^ k ∧ q_next < B ^ k ∧ b_val * q_next + r_next = pref' ∧
      (b_val ≠ 0 → r_next < b_val) ∧ (b_val = 0 → q_next = 2 ^ (s + 1) - 1) := by
  intro rem2 cout r_next q_next
  have hmul : b_val * (2 * q_s) = 2 * (b_val * q_s) := by ring
  have hinv : b_val * q_next + r_next = pref' := by
    dsimp only [q_next, r_next, cout]
    split_ifs <;> simp only [mul_add, mul_one, add_zero] <;> omega
  have hr_next_bd : b_val ≠ 0 → r_next < b_val := fun hb0 => by
    have := hr_bd hb0
    dsimp only [r_next]
    split_ifs <;> omega
  have hq_next_zero : b_val = 0 → q_next = 2 ^ (s + 1) - 1 := fun hb0 => by
    have := hq_zero hb0
    have := Nat.one_le_two_pow (n := s)
    dsimp only [q_next, cout]
    simp only [hb0, Nat.zero_le, ↓reduceIte, pow_succ]
    omega
  refine ⟨?_, ?_, ?_, hinv, hr_next_bd, hq_next_zero⟩
  · rw [pow_succ']
    by_cases hb0 : b_val = 0
    · have := Nat.mul_le_mul_right (B ^ k) (show 1 ≤ B by omega)
      have : r_s = pref := by simpa [hb0] using heq
      omega
    · have := hr_bd hb0
      have := Nat.mul_le_mul_right (B ^ k) hB2
      omega
  · by_cases hb0 : b_val = 0
    · have : r_next = pref' := by simpa [hb0] using hinv
      omega
    · exact (hr_next_bd hb0).trans hb_lt
  · by_cases hb0 : b_val = 0
    · have := hq_next_zero hb0
      have := Nat.one_le_two_pow (n := s + 1)
      omega
    · have := Nat.le_mul_of_pos_left q_next (Nat.pos_of_ne_zero hb0)
      omega

/-- Correctness of `tfheRadixDivModRem`: returns `(cout, rem_next)` encrypting the comparison
bit `c_val` and restored remainder `r'` with noise `≤ B_fd` under the tightened asymmetric
flat-bucket margin `max B_in B_fd + 2 * B_fd`. -/
theorem tfheRadixDivModRem_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hfm :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (aVec.get i) (a i))
    (hB_ext : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (bExt.get i)
      (Fin.snoc (α := fun _ => ℕ) b 0 i))
    (step : Fin (w * k)) (rem : Vector (LWECiphertext n q) k)
    (r_d : Fin k → ℕ) (hr_lt : ∀ i, r_d i < 2 ^ w)
    (hr_enc : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (rem.get i) (r_d i))
    (hrem2_lt : 2 * Nat.ofDigits (2 ^ w) (List.ofFn r_d) +
      (Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ (w * k - 1 - step.val)) % 2 < (2 ^ w) ^ (k + 1))
    (hr_next_lt :
      let r_val := 2 * Nat.ofDigits (2 ^ w) (List.ofFn r_d) +
        (Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ (w * k - 1 - step.val)) % 2
      (if Nat.ofDigits (2 ^ w) (List.ofFn b) ≤ r_val
        then r_val - Nat.ofDigits (2 ^ w) (List.ofFn b) else r_val) < (2 ^ w) ^ k) :
    let B := 2 ^ w
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixDivModRem w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt rem step
    let idx := w * k - 1 - step.val
    let r_val := 2 * Nat.ofDigits B (List.ofFn r_d) + (Nat.ofDigits B (List.ofFn a) / 2 ^ idx) % 2
    let c_val := if Nat.ofDigits B (List.ofFn b) ≤ r_val then 1 else 0
    EncryptsLimb (2 * B) s_in B_fd res.1 c_val ∧
      ∃ r' : Fin k → ℕ, (∀ i, r' i < B) ∧
        (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.2.get i) (r' i)) ∧
        Nat.ofDigits B (List.ofFn r') =
          if Nat.ofDigits B (List.ofFn b) ≤ r_val
          then r_val - Nat.ofDigits B (List.ofFn b) else r_val := by
  dsimp only
  unfold tfheRadixDivModRem
  have hof : ∀ {m : ℕ} (f : Fin m → LWECiphertext n q), (Vector.ofFn f).get = f :=
    fun f => funext (Vector.get_ofFn f)
  simp only [materializeLWECt_eq]
  set B := 2 ^ w
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set idx := w * k - 1 - step.val
  have hB2 : 2 ≤ B := two_le_pow_of_fin step
  have hidx_lt : idx < w * k := by omega
  set bit_v := (Nat.ofDigits B (List.ofFn a) / 2 ^ idx) % 2
  set r_val := 2 * Nat.ofDigits B (List.ofFn r_d) + bit_v
  set c_val := if Nat.ofDigits B (List.ofFn b) ≤ r_val then 1 else 0
  have hfm_m : ∀ {X}, X ≤ max B_in B_fd + 2 * B_fd → 2 * (2 * d * X + (2 * B - 1) * (d / B) *
      (q % (2 * B))) + q * (1 + BitString.weight s_in) < q * (d / B) := (flatMargin_mono · hfm)
  have hbit_enc := by
    have hlt2 := Nat.mod_lt (a ⟨idx / w, Nat.div_lt_of_lt_mul hidx_lt⟩ / 2 ^ (idx % w)) two_pos
    simpa only [extractBit_eq a ha_lt hidx_lt, B, idx] using encryptsLimb_fullDomainPBS B B_in
      b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in cbk ksk hkeys (hfm_m (by omega))
      (fun u => (u / 2 ^ (idx % w)) % 2) (aVec.get ⟨idx / w, Nat.div_lt_of_lt_mul hidx_lt⟩)
      (a _) (hA _) (by omega)
  have hsnoc_lt : ∀ {x : Fin k → ℕ}, (∀ i, x i < B) → ∀ i : Fin (k + 1),
      Fin.snoc (α := fun _ => ℕ) x 0 i < B := fun hx =>
    Fin.lastCases (by simpa only [Fin.snoc_last] using (by omega : 0 < B))
      (fun j => by simpa only [Fin.snoc_castSucc] using hx j)
  obtain ⟨r2, c_r2, hr2_lt, _, hr2_enc, _, hr2_val⟩ := tfheRadixAdd_correct (k := k + 1) B B_fd
    B_fd b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf (fun _ => hBd) s_in cbk ksk (fun _ => hkeys)
    (fun _ => hfm_m (by omega)) _ _ _ (Fin.snoc r_d 0) (Fin.snoc r_d 0) bit_v (hsnoc_lt hr_lt)
    (hsnoc_lt hr_lt) (Nat.mod_lt _ two_pos) (snoc_zero_enc (by omega) hr_enc)
    (snoc_zero_enc (by omega) hr_enc) hbit_enc
  obtain ⟨diff, c_sub, hdiff_lt, hc_sub_lt, hdiff_enc, hc_sub_enc, _, hc_sub_iff, hdiff_eq⟩ :=
    tfheRadixSub_correct_asym (k := k + 1) B B_fd B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks
      B_pf (by omega) (fun _ => hBd) s_in cbk ksk (fun _ => hkeys) (fun _ => hfm_m (by omega))
      _ bExt.get r2 (Fin.snoc b 0) hr2_lt (hsnoc_lt hb_lt) hr2_enc hB_ext
  rw [Cslib.ForMathlib.Nat.ofDigits_ofFn_snoc, zero_mul, add_zero] at hr2_val hc_sub_iff hdiff_eq
  have hr2_eq := no_carry_of_lt (hr2_val.trans (by dsimp only [r_val]; ring)) hrem2_lt
  rw [hr2_eq] at hc_sub_iff hdiff_eq
  have hc_eq : c_sub = c_val := by
    by_cases hle : Nat.ofDigits B (List.ofFn b) ≤ r_val
    · simp [c_val, hle, hc_sub_iff.mpr hle]
    · have := mt hc_sub_iff.mp hle
      exact (show c_sub = 0 by omega).trans (by simp [c_val, hle])
  have hc_enc := by simpa only [hc_eq, Nat.succ_ne_zero k, ↓reduceIte] using hc_sub_enc
  have hsel := tfheRadixSelect_correct B B_fd B_fd b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
    (fun _ => hBd) s_in cbk ksk (fun _ => hkeys) (fun _ => hfm_m (by omega)) _ _ _ c_val
    (Fin.init diff) (Fin.init r2) (fun _ => hc_eq ▸ hc_sub_lt) (fun i => hdiff_lt i.castSucc)
    (fun i => hr2_lt i.castSucc) (fun _ => hc_enc) (fun i => hdiff_enc i.castSucc)
    (fun i => hr2_enc i.castSucc)
  refine ⟨by simpa only [hof] using hc_enc, fun i => if c_val = 1 then Fin.init diff i
    else Fin.init r2 i, fun i => by split_ifs <;> [exact hdiff_lt _; exact hr2_lt _],
    fun i => by simpa only [hof, B] using hsel i, ?_⟩
  by_cases hle : Nat.ofDigits B (List.ofFn b) ≤ r_val
  · simpa only [c_val, hle, ↓reduceIte] using (ofDigits_init_eq_of_lt diff (by
      rw [hdiff_eq hle]; simpa only [B, r_val, ite_eq_left hle] using hr_next_lt)).trans
      (hdiff_eq hle)
  · simpa only [c_val, hle, ↓reduceIte, zero_ne_one] using (ofDigits_init_eq_of_lt r2 (by
      rw [hr2_eq]; simpa only [B, r_val, ite_eq_right hle] using hr_next_lt)).trans hr2_eq

/-- Single-step invariant preservation for `tfheRadixDivModStep` under the tightened asymmetric
flat-bucket margin `max B_in B_fd + 2 * B_fd` (routing `tfheRadixSub` through
`tfheRadixSub_correct_asym`). -/
theorem tfheRadixDivModStep_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (aVec : Vector (LWECiphertext n q) k) (bExt : Vector (LWECiphertext n q) (k + 1))
    (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (aVec.get i) (a i))
    (hB_ext : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (bExt.get i)
      (Fin.snoc (α := fun _ => ℕ) b 0 i))
    (step : Fin (w * k)) (quot rem : Vector (LWECiphertext n q) k)
    (q_d r_d : Fin k → ℕ) (hq_lt : ∀ i, q_d i < 2 ^ w) (hr_lt : ∀ i, r_d i < 2 ^ w)
    (hq_enc : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (quot.get i) (q_d i))
    (hr_enc : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in
      (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out)
      (rem.get i) (r_d i))
    (heq : Nat.ofDigits (2 ^ w) (List.ofFn b) * Nat.ofDigits (2 ^ w) (List.ofFn q_d) +
        Nat.ofDigits (2 ^ w) (List.ofFn r_d) =
      Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ (w * k - step.val))
    (hr_bd : Nat.ofDigits (2 ^ w) (List.ofFn b) ≠ 0 →
      Nat.ofDigits (2 ^ w) (List.ofFn r_d) < Nat.ofDigits (2 ^ w) (List.ofFn b))
    (hq_zero : Nat.ofDigits (2 ^ w) (List.ofFn b) = 0 →
      Nat.ofDigits (2 ^ w) (List.ofFn q_d) = 2 ^ step.val - 1) :
    let B := 2 ^ w
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    let res := tfheRadixDivModStep w b_br b_ks b_pf b_out ℓ_out cbk ksk aVec bExt quot rem step
    ∃ q' r' : Fin k → ℕ, (∀ i, q' i < B) ∧ (∀ i, r' i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.1.get i) (q' i)) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_fd (res.2.get i) (r' i)) ∧
      Nat.ofDigits B (List.ofFn b) * Nat.ofDigits B (List.ofFn q') +
          Nat.ofDigits B (List.ofFn r') =
        Nat.ofDigits B (List.ofFn a) / 2 ^ (w * k - (step.val + 1)) ∧
      (Nat.ofDigits B (List.ofFn b) ≠ 0 →
        Nat.ofDigits B (List.ofFn r') < Nat.ofDigits B (List.ofFn b)) ∧
      (Nat.ofDigits B (List.ofFn b) = 0 →
        Nat.ofDigits B (List.ofFn q') = 2 ^ (step.val + 1) - 1) := by
  dsimp only
  unfold tfheRadixDivModStep
  set B := 2 ^ w
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set idx := w * k - 1 - step.val
  have hB2 : 2 ≤ B := two_le_pow_of_fin step
  have hdiv_step : Nat.ofDigits B (List.ofFn a) / 2 ^ (w * k - (step.val + 1)) =
      2 * (Nat.ofDigits B (List.ofFn a) / 2 ^ (w * k - step.val)) +
        (Nat.ofDigits B (List.ofFn a) / 2 ^ idx) % 2 := by
    rw [show w * k - (step.val + 1) = idx by omega, show w * k - step.val = idx + 1 by omega,
      pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod _ 2).symm
  have hpow_le : 2 ^ (step.val + 1) ≤ B ^ k := by
    rw [show B ^ k = 2 ^ (w * k) from (pow_mul 2 w k).symm]
    exact Nat.pow_le_pow_right two_pos step.isLt
  obtain ⟨hrem2_lt, hr_next_lt, hq_next_lt, hinv, hr_next_bd, hq_next_zero⟩ :=
    restoring_step_arith hB2 (Nat.mod_lt _ two_pos) (Nat.ofDigits_ofFn_lt b hb_lt) hdiv_step
      (lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.ofDigits_ofFn_lt a ha_lt))
      hpow_le heq hr_bd hq_zero
  obtain ⟨hc_enc, r', hr'_lt, hr'_enc, hr'_eq⟩ :=
    tfheRadixDivModRem_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      hBd s_in cbk ksk hkeys hflat_margin aVec bExt a b ha_lt hb_lt hA hB_ext
      step rem r_d hr_lt hr_enc hrem2_lt hr_next_lt
  set c_val := if Nat.ofDigits B (List.ofFn b) ≤
      2 * Nat.ofDigits B (List.ofFn r_d) + (Nat.ofDigits B (List.ofFn a) / 2 ^ idx) % 2
    then 1 else 0
  obtain ⟨q', c_q', hq'_lt, _, hq'_enc, _, hq'_val⟩ :=
    tfheRadixAdd_correct (k := k) B B_fd B_fd b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
      (fun _ => hBd) s_in cbk ksk (fun _ => hkeys)
      (fun _ => flatMargin_mono (by omega) hflat_margin) quot.get quot.get _ q_d q_d c_val
      hq_lt hq_lt (by dsimp only [c_val]; split_ifs <;> decide) hq_enc hq_enc hc_enc
  have hq'_eq := no_carry_of_lt (by linarith [hq'_val]) hq_next_lt
  exact ⟨q', r', hq'_lt, hr'_lt, fun i => by simpa [Vector.get_ofFn] using hq'_enc i, hr'_enc,
    by rw [hq'_eq, hr'_eq]; exact hinv,
    fun hb0 => by rw [hr'_eq]; exact hr_next_bd hb0,
    fun hb0 => by rw [hq'_eq]; exact hq_next_zero hb0⟩

/-! ### 3. Main Correctness and Decoding Theorems -/

/-- Exact correctness of `tfheRadixDivMod`, `k`-independent for a fixed limb width `w`:
returns materialized `k`-limb quotient and remainder vectors encrypting `q_d, r_d` with noise
`≤ if w * k = 0 then 0 else B_fd`. When `b_val ≠ 0`, outputs equal `a_val / b_val` and
`a_val % b_val`; when `b_val = 0`, outputs equal `(2 ^ w) ^ k - 1` and `a_val` (both `0` when
`w * k = 0`). All key, divisibility, margin, and input-encryption hypotheses are guarded on
`k ≠ 0 → 1 ≤ w →`. -/
theorem tfheRadixDivMod_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : k ≠ 0 → 1 ≤ w → ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : k ≠ 0 → 1 ≤ w → ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B := 2 ^ w
    let B_out := if w * k = 0 then 0
      else fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
    let res := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    let a_val := Nat.ofDigits B (List.ofFn a)
    let b_val := Nat.ofDigits B (List.ofFn b)
    ∃ q_d r_d : Fin k → ℕ, (∀ i, q_d i < B) ∧ (∀ i, r_d i < B) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_out (res.1.get i) (q_d i)) ∧
      (∀ i, EncryptsLimb (2 * B) s_in B_out (res.2.get i) (r_d i)) ∧
      (b_val ≠ 0 → Nat.ofDigits B (List.ofFn q_d) = a_val / b_val ∧
        Nat.ofDigits B (List.ofFn r_d) = a_val % b_val) ∧
      (b_val = 0 → Nat.ofDigits B (List.ofFn q_d) = B ^ k - 1 ∧
        Nat.ofDigits B (List.ofFn r_d) = a_val) := by
  dsimp only
  set B := 2 ^ w
  set B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
    b_out ℓ_out
  set a_val := Nat.ofDigits B (List.ofFn a)
  set b_val := Nat.ofDigits B (List.ofFn b)
  have h0M : 0 < 2 * B := Nat.mul_pos two_pos (Nat.two_pow_pos w)
  by_cases hwk : w * k = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w,
      fun i => by simpa [tfheRadixDivMod, hwk, lweConst] using encryptsLimb_lweConst s_in h0M,
      fun i => by simpa [tfheRadixDivMod, hwk, lweConst] using encryptsLimb_lweConst s_in h0M,
      fun hb0 => absurd (ofDigits_eq_zero_of_mul_eq_zero hwk b hb_lt) hb0,
      fun _ => ⟨by rcases Nat.mul_eq_zero.mp hwk with h | h <;> simp [B, h],
        by simpa [a_val] using (ofDigits_eq_zero_of_mul_eq_zero hwk a ha_lt).symm⟩⟩
  · have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => hwk (by simp [h0])
    have hk : k ≠ 0 := fun h0 => hwk (by simp [h0])
    let inv (s : ℕ) (st : Vector (LWECiphertext n q) k × Vector (LWECiphertext n q) k) : Prop :=
      ∃ q_d r_d : Fin k → ℕ, (∀ i, q_d i < B) ∧ (∀ i, r_d i < B) ∧
        (∀ i, EncryptsLimb (2 * B) s_in B_fd (st.1.get i) (q_d i)) ∧
        (∀ i, EncryptsLimb (2 * B) s_in B_fd (st.2.get i) (r_d i)) ∧
        b_val * Nat.ofDigits B (List.ofFn q_d) + Nat.ofDigits B (List.ofFn r_d) =
          a_val / 2 ^ (w * k - s) ∧ (b_val ≠ 0 → Nat.ofDigits B (List.ofFn r_d) < b_val) ∧
        (b_val = 0 → Nat.ofDigits B (List.ofFn q_d) = 2 ^ s - 1)
    have hfold : ∀ (s : ℕ) (g : _ → Fin s → _), (∀ j st, inv j.val st → inv (j.val + 1) (g st j)) →
        inv s (Fin.foldl s g (Vector.replicate k (lweConst (2 * B) q 0),
          Vector.replicate k (lweConst (2 * B) q 0))) := fun s => by
      induction s with
      | zero =>
        intro g _
        have hz := encryptsLimb_mono (Nat.zero_le B_fd) (encryptsLimb_lweConst s_in h0M (q := q))
        have hdiv : a_val / 2 ^ (w * k) = 0 :=
          Nat.div_eq_of_lt (by rw [pow_mul]; exact Nat.ofDigits_ofFn_lt a ha_lt)
        exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w,
          fun _ => by simpa [Fin.foldl_zero, Vector.get_replicate] using hz,
          fun _ => by simpa [Fin.foldl_zero, Vector.get_replicate] using hz,
          by simp [hdiv], fun hb0 => by simpa using Nat.pos_of_ne_zero hb0, fun _ => by simp⟩
      | succ s ih =>
        intro g hg
        rw [Fin.foldl_succ_last]
        exact hg (Fin.last s) _ (ih _ fun j st h => hg j.castSucc st h)
    have hres : inv (w * k) (tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct) := by
      simp only [tfheRadixDivMod, hwk, ↓reduceIte]
      have hB_ext := snoc_zero_enc (by omega : 0 < B) (hB_ct hk hw)
      exact hfold (w * k) _ fun j ⟨_, _⟩ ⟨_, _, hql, hrl, hqe, hre, heq, hrb, hqz⟩ =>
        tfheRadixDivModStep_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          (hBd hk hw) s_in cbk ksk (hkeys hk hw) (hflat_margin hk hw) (Vector.ofFn A)
          (Vector.ofFn (Fin.snoc B_ct (lweConst (2 * B) q 0))) a b ha_lt hb_lt
          (fun i => by simpa [Vector.get_ofFn] using hA hk hw i)
          (fun i => by simpa [Vector.get_ofFn] using hB_ext i)
          j _ _ _ _ hql hrl hqe hre heq hrb hqz
    obtain ⟨q_d, r_d, hq_lt, hr_lt, hq_enc, hr_enc, hinv, hr_bd, hq_zero⟩ := hres
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hinv
    exact ⟨q_d, r_d, hq_lt, hr_lt, fun i => by simpa [hwk] using hq_enc i,
      fun i => by simpa [hwk] using hr_enc i,
      fun hb0 => ⟨by rw [← hinv, Nat.mul_add_div (Nat.pos_of_ne_zero hb0),
        Nat.div_eq_of_lt (hr_bd hb0), add_zero],
        by rw [← hinv, Nat.mul_add_mod, Nat.mod_eq_of_lt (hr_bd hb0)]⟩,
      fun hb0 => ⟨by simpa only [B, pow_mul] using hq_zero hb0, by simpa [hb0] using hinv⟩⟩

/-- Decoding corollary of `tfheRadixDivMod_correct`: requires no separate budget hypothesis,
deriving the `w * k ≠ 0` `ZMod.modulusSwitch (2 * 2 ^ w)` decoding budget via
`RadixArith.budget_of_flat_margin`. -/
theorem tfheRadixDivMod_decode_correct {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf : ℕ)
    (hBd : k ≠ 0 → 1 ≤ w → 2 ^ w ∣ d) (s_in : Fin n → Bool)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (hkeys : k ≠ 0 → 1 ≤ w →
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk)
    (hflat_margin : k ≠ 0 → 1 ≤ w →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * (max B_in B_fd + 2 * B_fd) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w))
    (A B_ct : Fin k → LWECiphertext n q) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (hA : k ≠ 0 → 1 ≤ w → ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (A i) (a i))
    (hB_ct : k ≠ 0 → 1 ≤ w → ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (B_ct i) (b i)) :
    let B := 2 ^ w
    let res := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
    let a_val := Nat.ofDigits B (List.ofFn a)
    let b_val := Nat.ofDigits B (List.ofFn b)
    ∃ q_d r_d : Fin k → ℕ, (∀ i, q_d i < B) ∧ (∀ i, r_d i < B) ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.1.get i).phase (binarySecret q s_in)) =
        (q_d i : ZMod (2 * B))) ∧
      (∀ i, ZMod.modulusSwitch (2 * B) ((res.2.get i).phase (binarySecret q s_in)) =
        (r_d i : ZMod (2 * B))) ∧
      (b_val ≠ 0 → Nat.ofDigits B (List.ofFn q_d) = a_val / b_val ∧
        Nat.ofDigits B (List.ofFn r_d) = a_val % b_val) ∧
      (b_val = 0 → Nat.ofDigits B (List.ofFn q_d) = B ^ k - 1 ∧
        Nat.ofDigits B (List.ofFn r_d) = a_val) := by
  by_cases hwk : w * k = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => Nat.two_pow_pos w, fun _ => Nat.two_pow_pos w,
      fun i => by simp [tfheRadixDivMod, hwk, LWECiphertext.phase, lweConst, ZMod.modulusSwitch],
      fun i => by simp [tfheRadixDivMod, hwk, LWECiphertext.phase, lweConst, ZMod.modulusSwitch],
      fun hb0 => absurd (ofDigits_eq_zero_of_mul_eq_zero hwk b hb_lt) hb0,
      fun _ => ⟨by
        rcases Nat.mul_eq_zero.mp hwk with hw0 | hk0
        · simp [hw0]
        · simp [hk0],
        by simpa using (ofDigits_eq_zero_of_mul_eq_zero hwk a ha_lt).symm⟩⟩
  · have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => hwk (by simp [h0])
    have hk : k ≠ 0 := fun h0 => hwk (by simp [h0])
    obtain ⟨q_d, r_d, hq_lt, hr_lt, hq_enc, hr_enc, hdiv, hzero⟩ :=
      tfheRadixDivMod_correct w B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf hBd s_in
        cbk ksk hkeys hflat_margin A B_ct a b ha_lt hb_lt hA hB_ct
    have hbud := budget_of_flat_margin
      (B_out := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out)
      (le_trans (le_max_right B_in _) (Nat.le_add_right _ _)) (hflat_margin hk hw)
    exact ⟨q_d, r_d, hq_lt, hr_lt,
      fun i => encryptsLimb_decode (by simpa [hwk] using hq_enc i) hbud,
      fun i => encryptsLimb_decode (by simpa [hwk] using hr_enc i) hbud,
      hdiv, hzero⟩

/-! ### 4. Guarded Degenerate Boundary Witness

Non-degenerate `d = 12, q = 2 ^ 28 - 1, w = 2, k = 2` witnesses (`13 / 3 = 4 rem 1`,
`5 / 7 = 0 rem 5`, `12 / 4 = 3 rem 0`, `13 / 0 = 15 rem 13`) live in
`CslibFrontierTests.Crypto.TFHE` (`section RadixWitnesses`). -/

-- W2: Guarded degenerate boundaries at non-divisible `d = 3`, even `q = 4`, universal arbitrary
-- invalid keys, and arbitrary unencrypted inputs (`k = 0, w = 2` and `k = 2, w = 0`).
private example (cbk : CircuitBootKey 1 3 4 1 1) (ksk : LWEKeySwitchKey 3 1 4 1)
    (A B_ct : Fin 2 → LWECiphertext 1 4) :
    (∃ q₀ r₀ : Fin 0 → ℕ, Nat.ofDigits 4 (List.ofFn q₀) = 0 ∧
      Nat.ofDigits 4 (List.ofFn r₀) = 0 ∧
      ∀ i, EncryptsLimb 8 ![false] 0
        ((tfheRadixDivMod 2 1 1 1 1 1 cbk ksk Fin.elim0 Fin.elim0).1.get i) (q₀ i)) ∧
    (∃ q₁ r₁ : Fin 2 → ℕ, (∀ i, q₁ i < 1) ∧ (∀ i, r₁ i < 1) ∧
      (∀ i, ZMod.modulusSwitch 2
        (((tfheRadixDivMod 0 1 1 1 1 1 cbk ksk A B_ct).1.get i).phase (binarySecret 4 ![false])) =
        (q₁ i : ZMod 2)) ∧
      (∀ i, ZMod.modulusSwitch 2
        (((tfheRadixDivMod 0 1 1 1 1 1 cbk ksk A B_ct).2.get i).phase (binarySecret 4 ![false])) =
        (r₁ i : ZMod 2)) ∧
      Nat.ofDigits 1 (List.ofFn q₁) = 0 ∧ Nat.ofDigits 1 (List.ofFn r₁) = 0) := by
  have hk0 : ∀ {P : Prop}, 0 ≠ 0 → P := fun h => absurd rfl h
  have hw0 : ∀ {P : Prop}, 1 ≤ 0 → P := fun h => absurd h (by decide)
  obtain ⟨q₀, r₀, _, _, hq₀_enc, _, -, -⟩ :=
    tfheRadixDivMod_correct (k := 0) (d := 3) 2 0 1 1 1 1 1 0 0 0 0
      (fun h => hk0 h) ![false] cbk ksk (fun h => hk0 h) (fun h => hk0 h)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      (fun h => hk0 h) (fun h => hk0 h)
  obtain ⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, -, -⟩ :=
    tfheRadixDivMod_decode_correct (k := 2) (d := 3) 0 0 1 1 1 1 1 0 0 0 0
      (fun _ h => hw0 h) ![false] cbk ksk (fun _ h => hw0 h) (fun _ h => hw0 h)
      A B_ct (fun _ => 0) (fun _ => 0) (fun _ => by decide) (fun _ => by decide)
      (fun _ h => hw0 h) (fun _ h => hw0 h)
  have hq1_0 : q₁ 0 = 0 := Nat.lt_one_iff.mp (hq₁ 0)
  have hq1_1 : q₁ 1 = 0 := Nat.lt_one_iff.mp (hq₁ 1)
  have hr1_0 : r₁ 0 = 0 := Nat.lt_one_iff.mp (hr₁ 0)
  have hr1_1 : r₁ 1 = 0 := Nat.lt_one_iff.mp (hr₁ 1)
  exact ⟨⟨q₀, r₀, by simp, by simp, fun i => by simpa using hq₀_enc i⟩,
    ⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, by simp [hq1_0, hq1_1], by simp [hr1_0, hr1_1]⟩⟩

end Cslib.Crypto.RLWE.TFHE
