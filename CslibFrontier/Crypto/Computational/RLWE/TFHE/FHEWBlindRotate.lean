/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AP / FHEW Gadget-Decomposed Blind Rotation and Arbitrary-Secret PBS

Formalizes AP/FHEW gadget-decomposed blind rotation and programmable bootstrapping over
`Negacyclic (ZMod q) d` (background: [DucasMicciancio2015, MicciancioPolyakov2021,
ChillottiGamaGeorgievaIzabachene2016, GentrySahaiWaters2013]). Unlike GINX binary-secret CMux blind
rotation (`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean`), ternary GINX
(`CslibFrontier/Crypto/Computational/RLWE/TFHE/TernaryPBS.lean`), and LMKCDEY automorphic blind
rotation (`CslibFrontier/Crypto/Computational/RLWE/TFHE/Automorphic.lean`), this construction works
for:

1. **Arbitrary modular / integer LWE secrets** (`s_in : Fin n → ZMod (2 * d)` for blind rotation
   and `s_in : Fin n → ℤ` for end-to-end PBS), with no binary or ternary restriction.
2. **Arbitrary ring dimension `d`** (no power-of-two restriction; `[NeZero d]` only for PBS via
   `sampleExtract`), arbitrary positive modulus `q` (including even / power-of-two `q`), and
   **zero automorphism keys**.
3. **Zero-digit-skipping base-`B_r` blind rotation** (`APBootKey`, `IsAPBootKey`,
   `apActiveDigits`, `apBlindRotateAcc`, `apBlindRotate`): stores `RGSWCiphertext` encryptions of
   `X^{(u * B_r ^ j * s_in i) % (2 * d)}` only for nonzero digits `u ∈ {1, ..., B_r - 1}` and skips
   every zero digit with a single-step `rgswExternalProduct`, contributing `0` noise for each zero
   digit and total additive noise at most
   `B_init + apActiveDigits B_r r a * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
4. **End-to-end arbitrary-secret AP/FHEW PBS** (`apPBSNoiseBound`, `apPBS`, `apPBS_phase`,
   `apPBS_correct`, `apPBS_decode_correct`): chains `lweModSwitch (2 * d)`, `apBlindRotate`,
   `sampleExtract`, and materialized `lweKeySwitch` with sharp `apActiveDigits ≠ 0 →` guards on all
   bootstrapping-key and key-switching-key premises.

## Scope

* All definitions in this module are computable (`0` `noncomputable` definitions) and all theorems
  are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds. Probabilistic /
  sub-Gaussian noise bounds, computational/circular security, and asymptotic runtime claims are out
  of scope.
* In `phase_apBlindRotateAcc` and `phase_apBlindRotate`, `hpow` is guarded on
  `(∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r` (which implies `2 ≤ B_r` and `1 ≤ r` when `0 < d`),
  `hq_pos` and `hq_g` are guarded on `d ≠ 0 → apActiveDigits B_r r a ≠ 0 →` (so `d = 0` skips both
  even for nonzero `a : Fin n → ZMod 0`), and `hbk`, `he₀`, and `he₁` are guarded on
  `apActiveDigits B_r r a ≠ 0 →` (trivial at `d = 0` by subsingleton/`Fin 0`). When `n = 0`,
  `r = 0`, `B_r ≤ 1`, or `a = 0`, we have `apActiveDigits B_r r a = 0` (which also permits `q = 0`
  and requires no bootstrapping keys or decomposition bounds).
* In `apPBS_phase` and `apPBS_correct`, `[NeZero q]` is required by `lweModSwitch`; `hq_g`, `hbk`,
  `he₀`, `he₁`, `hq_ks`, `hksk`, and `he_ksk` are guarded on
  `apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →` (when all digits are zero,
  `acc.mask = 0` so `lweKeySwitch` reads zero digits and `e_out = 0`). `apPBS_decode_correct` drops
  `[NeZero q]` and derives `0 < q` directly from `hbudget`.
* Concrete witnesses verify `W1` (non-binary, non-ternary secret `s_in = ![2, -1, 1]`,
  non-power-of-two `d = 6`, `B_r = 4, r = 2`, even `q = 2 ^ 18`, `p = 4`, nonzero `S = X`,
  mod-switched mask `![4, 0, 2]` exercising `s_in 0 = 2` and digit `u = 2`,
  `apActiveDigits = 2 < 6`) and `W2` (`n = 0` for `apBlindRotateAcc = ⟨0, 0⟩`, `n = 2` with
  `a = 0` at `q = 0` for `phase_apBlindRotateAcc`, and `n = 2` with zero mod-switched mask at
  `q = 2 ^ 16, b_g = ℓ_br = b_ks = ℓ_ks = 0` for `apPBS_decode_correct`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.APBootKey`: AP/FHEW bootstrapping key indexed by `(i, j, u - 1)` for
  nonzero base-`B_r` digits `u ∈ {1, ..., B_r - 1}`.
* `Cslib.Crypto.RLWE.TFHE.IsAPBootKey`: RGSW validity predicate encrypting
  `X^{(u * B_r ^ j * (s_in i).val) % (2 * d)}` under `S`.
* `Cslib.Crypto.RLWE.TFHE.apActiveDigits`: count of nonzero base-`B_r` digits across
  `a : Fin n → ZMod (2 * d)`.
* `Cslib.Crypto.RLWE.TFHE.apBlindRotateAcc`, `Cslib.Crypto.RLWE.TFHE.apBlindRotate`: computable
  materialized zero-digit-skipping AP/FHEW blind rotation.
* `Cslib.Crypto.RLWE.TFHE.apPBSNoiseBound`: purely additive active-digit `ℓ_∞` noise bound
  (`0` when `k = 0`).
* `Cslib.Crypto.RLWE.TFHE.apPBS`: computable arbitrary-secret AP/FHEW programmable bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.apActiveDigits_le`: `apActiveDigits B_r r a ≤ n * r`.
* `Cslib.Crypto.RLWE.TFHE.phase_apBlindRotateAcc`,
  `Cslib.Crypto.RLWE.TFHE.phase_apBlindRotate`: exact active-digit blind-rotation phase and
  purely additive noise bounds with `apActiveDigits ≠ 0 →` guards.
* `Cslib.Crypto.RLWE.TFHE.apPBS_phase`, `Cslib.Crypto.RLWE.TFHE.apPBS_correct`: end-to-end
  phase, active-digit noise bound, and LUT correctness for arbitrary integer secrets.
* `Cslib.Crypto.RLWE.TFHE.apPBS_decode_correct`: `ZMod.modulusSwitch p` decoding correctness
  deriving `NeZero q` from `hbudget`.

## References

Background references only.

* [DucasMicciancio2015] L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption
  in Less Than a Second*, EUROCRYPT 2015, Part I, LNCS 9056, pp. 617–640.
* [MicciancioPolyakov2021] D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*, WAHC 2021.
* [ChillottiGamaGeorgievaIzabachene2016] I. Chillotti, N. Gama, M. Georgieva, and
  M. Izabachène, *Faster Fully Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*,
  ASIACRYPT 2016.
* [GentrySahaiWaters2013] C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from
  Learning with Errors*, CRYPTO 2013.
-/

public section

open Cslib.Negacyclic

namespace Cslib.Crypto.RLWE.TFHE

/-! ### 1. AP/FHEW Bootstrapping Key and Zero-Digit-Skipping Blind Rotation -/

/-- AP/FHEW base-`B_r` bootstrapping key for dimension `n`, ring degree `d`, modulus `q`, gadget
length `ℓ`, and `r` radix digits, storing RGSW encryptions only for nonzero digits
`u ∈ {1, ..., B_r - 1}` (indexed as `⟨u - 1, _⟩ : Fin (B_r - 1)`). -/
@[ext] structure APBootKey (n d q ℓ B_r r : ℕ) where
  /-- RGSW encryption of `X^{((u + 1) * B_r ^ j * s_in i) % (2 * d)}` under `S`. -/
  keys : Fin n → Fin r → Fin (B_r - 1) → RGSWCiphertext d q ℓ

/-- Validity predicate for an AP/FHEW bootstrapping key under RLWE secret `S` and arbitrary
modular LWE secret `s_in : Fin n → ZMod (2 * d)`. -/
@[expose] def IsAPBootKey {n d q ℓ B_r r : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bk : APBootKey n d q ℓ B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)),
    IsRGSW b_g S
      (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * (s_in i).val) % (2 * d)))
      (bk.keys i j u) (e₀ i j u) (e₁ i j u)

/-- Count of active base-`B_r` digits (`0 < u ∧ u < B_r`) across the first `r` digit positions of
each entry of `a : Fin n → ZMod (2 * d)`. Zero and out-of-range digits (including `B_r = 0`) are
skipped with zero noise by `apBlindRotateAcc`. -/
@[expose] def apActiveDigits {n d : ℕ} (B_r r : ℕ) (a : Fin n → ZMod (2 * d)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin r,
    let u := Radix.digit B_r (a i).val j.val
    if 0 < u ∧ u < B_r then 1 else 0

/-- The active digit count is bounded by the total number of digit positions `n * r`. -/
theorem apActiveDigits_le {n d : ℕ} (B_r r : ℕ) (a : Fin n → ZMod (2 * d)) :
    apActiveDigits B_r r a ≤ n * r := by
  calc apActiveDigits B_r r a
      ≤ ∑ _i : Fin n, ∑ _j : Fin r, (1 : ℕ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          dsimp only
          split_ifs <;> omega
    _ = n * r := by simp

/-- Computable materialized AP/FHEW blind rotation on an encrypted accumulator `acc₀`: multiplies
by `X^{-b}`, then folds over `(i, j) : Fin n × Fin r`, applying one `rgswExternalProduct` per
nonzero base-`B_r` digit of `(a i).val` and leaving the accumulator unchanged on zero digits. -/
@[expose] def apBlindRotateAcc {n d q ℓ B_r r : ℕ} (b_g : ℕ)
    (bk : APBootKey n d q ℓ B_r r) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i =>
      let ai := (a i).val
      Fin.foldl r
        (fun acc' j =>
          let u := Radix.digit B_r ai j.val
          if hu : 0 < u ∧ u < B_r then
            materializeCiphertext (rgswExternalProduct b_g ℓ (bk.keys i j ⟨u - 1, by omega⟩) acc')
          else acc')
        acc)
    (materializeCiphertext (acc₀.mulConst (negacyclicMonomial (2 * d - b.val))))

/-- Computable AP/FHEW blind rotation starting from the trivial accumulator `⟨0, tv⟩`. -/
@[expose] def apBlindRotate {n d q ℓ B_r r : ℕ} (b_g : ℕ)
    (bk : APBootKey n d q ℓ B_r r) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  apBlindRotateAcc b_g bk a b ⟨0, tv⟩

private def apDigitFold {d q ℓ B_r r : ℕ} (b_g : ℕ)
    (bk_i : Fin r → Fin (B_r - 1) → RGSWCiphertext d q ℓ) (ai : ℕ)
    (acc : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl r (fun acc' j =>
    let u := Radix.digit B_r ai j.val
    if hu : 0 < u ∧ u < B_r then
      materializeCiphertext (rgswExternalProduct b_g ℓ (bk_i j ⟨u - 1, by omega⟩) acc')
    else acc') acc

private theorem apBlindRotateAcc_of_active_zero {n d q ℓ B_r r : ℕ} (b_g : ℕ)
    (bk : APBootKey n d q ℓ B_r r) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) (hzero : apActiveDigits B_r r a = 0) :
    apBlindRotateAcc b_g bk a b acc₀ =
      acc₀.mulConst (negacyclicMonomial (2 * d - b.val)) := by
  have hd : ∀ (i : Fin n) (j : Fin r),
      ¬ (0 < Radix.digit B_r (a i).val j.val ∧ Radix.digit B_r (a i).val j.val < B_r) := by
    intro i j hpos
    have hi := (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
    simp [hpos] at hj
  have hinner : ∀ (m : ℕ) (bk_i : Fin m → Fin (B_r - 1) → RGSWCiphertext d q ℓ) (ai : ℕ)
      (acc : Ciphertext d q),
      (∀ j : Fin m, ¬ (0 < Radix.digit B_r ai j.val ∧ Radix.digit B_r ai j.val < B_r)) →
      apDigitFold b_g bk_i ai acc = acc := by
    intro m
    induction m with
    | zero =>
        intro _ _ _ _
        rfl
    | succ k ih =>
        intro bk_i ai acc hdi
        rw [apDigitFold, Fin.foldl_succ_last, dite_eq_right (by
          simpa only [Fin.val_last] using hdi (Fin.last k))]
        exact ih (fun j => bk_i j.castSucc) ai acc (fun j => hdi j.castSucc)
  have houter : ∀ (m : ℕ) (bk' : APBootKey m d q ℓ B_r r) (a' : Fin m → ZMod (2 * d)),
      (∀ (i : Fin m) (j : Fin r),
        ¬ (0 < Radix.digit B_r (a' i).val j.val ∧ Radix.digit B_r (a' i).val j.val < B_r)) →
      apBlindRotateAcc b_g bk' a' b acc₀ =
        acc₀.mulConst (negacyclicMonomial (2 * d - b.val)) := by
    intro m
    induction m with
    | zero =>
        intro _ _ _
        simp [apBlindRotateAcc, materializeCiphertext_eq]
    | succ k ih =>
        intro bk' a' hda
        rw [apBlindRotateAcc, Fin.foldl_succ_last]
        change apDigitFold b_g (bk'.keys (Fin.last k)) (a' (Fin.last k)).val _ = _
        rw [hinner r (bk'.keys (Fin.last k)) (a' (Fin.last k)).val _ (hda (Fin.last k))]
        exact ih ⟨fun i => bk'.keys i.castSucc⟩ (fun i => a' i.castSucc)
          (fun i j => hda i.castSucc j)
  exact houter n bk a hd

private theorem dot_eq_zero_of_active_zero {n d B_r r : ℕ} [NeZero d]
    (a s_in : Fin n → ZMod (2 * d))
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hzero : apActiveDigits B_r r a = 0) :
    a ⬝ᵥ s_in = 0 := by
  by_cases hne : ∃ i, a i ≠ 0
  · have hpr := hpow hne
    have hB_r : 0 < B_r := by
      by_contra h0
      have hle := hpr.trans_eq (by rw [Nat.eq_zero_of_not_pos h0, zero_pow_eq])
      have hd_pos := NeZero.pos d
      split_ifs at hle <;> omega
    have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
    have ha0 (i : Fin n) : a i = 0 := by
      have hi := (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
      have hsum : (a i).val % B_r ^ r = 0 := by
        rw [← Radix.sum_digit_mul_pow B_r (a i).val r, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
        have hdg : Radix.digit B_r (a i).val j.val = 0 := by
          by_contra hc
          simp [Nat.pos_of_ne_zero hc, Radix.digit_lt hB_r] at hj
        simp [hdg]
      have hv0 : (a i).val = 0 := by
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hpr)] at hsum
        exact hsum
      exact (ZMod.val_eq_zero (a i)).mp hv0
    simp [dotProduct, ha0]
  · push Not at hne
    simp [dotProduct, hne]

private theorem phase_apDigitFold {d q ℓ B_r r : ℕ} [NeZero q]
    (b_g B_rgsw B_acc : ℕ) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hB_r : 0 < B_r)
    (S : Negacyclic (ZMod q) d) (si : ZMod (2 * d))
    (bk_i : Fin r → Fin (B_r - 1) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ (j : Fin r) (u : Fin (B_r - 1)),
      IsRGSW b_g S (negacyclicMonomial (((u.val + 1) * B_r ^ j.val * si.val) % (2 * d)))
        (bk_i j u) (e₀ j u) (e₁ j u))
    (he₀ : ∀ j u c idx, |(e₀ j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : ∀ j u c idx, |(e₁ j u c).coeffs idx| ≤ B_rgsw)
    (ai : ℕ) (e_prev : ℕ) (acc : Ciphertext d q) (tv : Negacyclic (ZMod q) d)
    (e_acc : Negacyclic ℤ d)
    (hacc : acc.phase S = negacyclicMonomial e_prev * tv + castPoly e_acc)
    (he_acc : ∀ idx : Fin d, |e_acc.coeffs idx| ≤ B_acc) :
    let act := ∑ j : Fin r,
      let u := Radix.digit B_r ai j.val
      if 0 < u ∧ u < B_r then 1 else 0
    let sumD := ∑ j : Fin r, B_r ^ j.val * Radix.digit B_r ai j.val
    ∃ e_out : Negacyclic ℤ d,
      (apDigitFold b_g bk_i ai acc).phase S =
        negacyclicMonomial (e_prev + sumD * si.val) * tv + castPoly e_out ∧
      ∀ idx : Fin d,
        |e_out.coeffs idx| ≤
          (B_acc : ℤ) + (act : ℤ) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  induction r with
  | zero => exact ⟨e_acc, by simpa [apDigitFold] using hacc, fun idx => by simpa using he_acc idx⟩
  | succ k ih =>
      obtain ⟨e_mid, hmid_ph, hmid_bd⟩ := ih (bk_i ·.castSucc) (e₀ ·.castSucc) (e₁ ·.castSucc)
        (fun j => hbk j.castSucc) (fun j => he₀ j.castSucc) (fun j => he₁ j.castSucc)
      by_cases hu0 : Radix.digit B_r ai k = 0
      · exact ⟨e_mid, by simpa only [apDigitFold, Fin.foldl_succ_last, Fin.val_last,
            Fin.val_castSucc, Fin.sum_univ_castSucc, hu0, lt_self_iff_false, false_and, ↓reduceDIte,
            mul_zero, add_zero] using hmid_ph,
          fun idx => by simpa only [Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, hu0,
            lt_self_iff_false, false_and, ↓reduceIte, add_zero] using hmid_bd idx⟩
      · have hu_pos : 0 < Radix.digit B_r ai k := Nat.pos_of_ne_zero hu0
        have hu_lt : Radix.digit B_r ai k < B_r := Radix.digit_lt hB_r ai k
        let uF : Fin (B_r - 1) := ⟨Radix.digit B_r ai k - 1, Nat.sub_lt_sub_right hu_pos hu_lt⟩
        let am := apDigitFold b_g (bk_i ·.castSucc) ai acc
        let exp := ((uF.val + 1) * B_r ^ k * si.val) % (2 * d)
        refine ⟨negacyclicMonomial exp * e_mid +
          rgswExtNoise b_g ℓ am (e₀ (Fin.last k) uF) (e₁ (Fin.last k) uF), ?_, fun idx => ?_⟩
        · rw [apDigitFold, Fin.foldl_succ_last]
          dsimp only [Fin.val_last]
          rw [dite_eq_left ⟨hu_pos, hu_lt⟩, materializeCiphertext_eq]
          change (rgswExternalProduct b_g ℓ (bk_i (Fin.last k) uF) am).phase S = _
          rw [phase_rgswExternalProduct b_g ℓ hq_g S _ _ _ _ (hbk (Fin.last k) uF), hmid_ph,
            Fin.sum_univ_castSucc, mul_add, ← mul_assoc, ← negacyclicMonomial_add,
            ← negacyclicMonomial_mod_two_mul, map_add, map_mul, mapPoly_negacyclicMonomial,
            add_assoc]
          congr 2
          rw [← negacyclicMonomial_mod_two_mul (e_prev + _)]
          refine congrArg negacyclicMonomial ?_
          rw [show uF.val + 1 = Radix.digit B_r ai k from Nat.sub_add_cancel hu_pos,
            Nat.mod_add_mod, add_mul, Fin.val_last]
          exact congrArg (· % (2 * d)) (by simp only [Fin.val_castSucc]; ring)
        · simp only [Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, hu_pos, hu_lt,
            and_self, ↓reduceIte, Negacyclic.coeffs_add, Pi.add_apply]
          linarith [abs_negacyclicMonomial_mul_le exp hmid_bd idx,
            abs_rgswExtNoise_le b_g ℓ B_rgsw am _ _ (he₀ (Fin.last k) uF)
              (he₁ (Fin.last k) uF) idx,
            abs_add_le ((negacyclicMonomial exp * e_mid).coeffs idx)
              ((rgswExtNoise b_g ℓ am (e₀ (Fin.last k) uF) (e₁ (Fin.last k) uF)).coeffs idx)]

private theorem phase_apBlindRotateAcc_pos {n d q ℓ B_r r : ℕ} [NeZero d] [NeZero q]
    (b_g B_rgsw B_init : ℕ) (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hB_r : 0 < B_r)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (hpow : 2 * d ≤ B_r ^ r)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bk : APBootKey n d q ℓ B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsAPBootKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ idx : Fin d, |e₀_init.coeffs idx| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (apBlindRotateAcc b_g bk a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv + castPoly e_br ∧
      ∀ idx : Fin d,
        |e_br.coeffs idx| ≤
          (B_init : ℤ) +
            (apActiveDigits B_r r a : ℤ) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  induction n with
  | zero =>
      exact ⟨negacyclicMonomial (2 * d - b.val) * e₀_init,
        by simp [apBlindRotateAcc, materializeCiphertext_eq, Ciphertext.phase_mulConst, hacc₀,
          mul_add, map_mul, mapPoly_negacyclicMonomial, dotProduct],
        fun idx => by simpa [apActiveDigits] using abs_negacyclicMonomial_mul_le _ he₀_init idx⟩
  | succ k ih =>
      obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (a ·.castSucc) (s_in ·.castSucc)
        ⟨(bk.keys ·.castSucc)⟩ (e₀ ·.castSucc) (e₁ ·.castSucc)
        (hbk ·.castSucc) (he₀ ·.castSucc) (he₁ ·.castSucc)
      obtain ⟨e_out, hout_ph, hout_bd⟩ := phase_apDigitFold b_g B_rgsw
        (B_init + apActiveDigits B_r r (a ·.castSucc) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw))
        hq_g hB_r S (s_in (Fin.last k)) (bk.keys (Fin.last k)) (e₀ (Fin.last k)) (e₁ (Fin.last k))
        (hbk (Fin.last k)) (he₀ (Fin.last k)) (he₁ (Fin.last k)) (a (Fin.last k)).val _ _ tv e_prev
        hprev_ph (by exact_mod_cast hprev_bd)
      refine ⟨e_out, ?_, fun idx => by
        have hbd := hout_bd idx
        simp only [apActiveDigits, Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hbd ⊢
        linarith⟩
      rw [apBlindRotateAcc, Fin.foldl_succ_last]
      change (apDigitFold b_g (bk.keys (Fin.last k)) (a (Fin.last k)).val
        (apBlindRotateAcc b_g ⟨(bk.keys ·.castSucc)⟩ (a ·.castSucc) b acc₀)).phase S = _
      rw [hout_ph, show (∑ j : Fin r, B_r ^ j.val * Radix.digit B_r (a (Fin.last k)).val j.val) =
          (a (Fin.last k)).val by rw [Fin.sum_univ_eq_sum_range (fun j => B_r ^ j *
          Radix.digit B_r (a (Fin.last k)).val j), Radix.sum_digit_mul_pow,
          Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hpow)], ← negacyclicMonomial_mod_two_mul]
      conv_rhs => rw [← negacyclicMonomial_mod_two_mul]
      refine congrArg (fun e => negacyclicMonomial e * tv + castPoly e_out) ?_
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (show
          ((2 * d - (b - (fun i : Fin k => a i.castSucc) ⬝ᵥ (fun i => s_in i.castSucc)).val +
            (a (Fin.last k)).val * (s_in (Fin.last k)).val : ℕ) : ZMod (2 * d)) =
          ((2 * d - (b - a ⬝ᵥ s_in).val : ℕ) : ZMod (2 * d)) by
        simp only [Nat.cast_add, Nat.cast_sub (ZMod.val_lt _).le, Nat.cast_mul,
          ZMod.natCast_zmod_val, dotProduct, Fin.sum_univ_castSucc]
        ring)

/-- **Exact active-digit AP/FHEW blind-rotation phase and purely additive noise bound
(`phase_apBlindRotateAcc`)**: under `(∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r` (which derives `0 < B_r`),
blind-rotating `acc₀` over `(a, b)` for any arbitrary modular secret `s_in : Fin n → ZMod (2 * d)`
produces an RLWE encryption of `X^{-(b - a ⬝ᵥ s_in)} * tv` with additive noise bounded by
`B_init + apActiveDigits B_r r a * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`. `hq_pos` and `hq_g` are
guarded on `d ≠ 0 → apActiveDigits B_r r a ≠ 0 →` (skipping both at `d = 0` even for nonzero
`a : Fin n → ZMod 0`), while `hbk`, `he₀`, and `he₁` are guarded on `apActiveDigits B_r r a ≠ 0 →`
(trivial at `d = 0` by subsingleton/`Fin 0`, and inactive when `n = 0`, `r = 0`, `B_r ≤ 1`, or
`a = 0`, which also permits `q = 0`). -/
theorem phase_apBlindRotateAcc {n d q ℓ B_r r : ℕ}
    (b_g B_rgsw B_init : ℕ)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_pos : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 0 < q)
    (hq_g : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bk : APBootKey n d q ℓ B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d)
    (hbk : apActiveDigits B_r r a ≠ 0 → IsAPBootKey b_g S s_in bk e₀ e₁)
    (he₀ : apActiveDigits B_r r a ≠ 0 → ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : apActiveDigits B_r r a ≠ 0 → ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ idx : Fin d, |e₀_init.coeffs idx| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (apBlindRotateAcc b_g bk a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv + castPoly e_br ∧
      ∀ idx : Fin d,
        |e_br.coeffs idx| ≤
          (B_init : ℤ) +
            (apActiveDigits B_r r a : ℤ) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun idx => idx.elim0), fun idx => idx.elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  by_cases hact : apActiveDigits B_r r a = 0
  · exact ⟨negacyclicMonomial (2 * d - b.val) * e₀_init,
      by rw [apBlindRotateAcc_of_active_zero b_g bk a b acc₀ hact,
        dot_eq_zero_of_active_zero a s_in hpow hact, sub_zero,
        Ciphertext.phase_mulConst, hacc₀, mul_add, map_mul, mapPoly_negacyclicMonomial],
      fun idx => by simpa only [hact, Nat.cast_zero, zero_mul, add_zero] using
        abs_negacyclicMonomial_mul_le (2 * d - b.val) he₀_init idx⟩
  · have : NeZero q := ⟨(hq_pos hd.ne' hact).ne'⟩
    have hne_a : ∃ i, a i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hact (by simp [apActiveDigits, hc, Radix.digit_eq_div_pow_mod])
    have hB_pos : 0 < B_r := by
      by_contra h0
      have hpr := (hpow hne_a).trans_eq (by rw [Nat.eq_zero_of_not_pos h0, zero_pow_eq])
      split_ifs at hpr <;> omega
    exact phase_apBlindRotateAcc_pos b_g B_rgsw B_init (hq_g hd.ne' hact) hB_pos a b (hpow hne_a)
      S s_in bk e₀ e₁ (hbk hact) (he₀ hact) (he₁ hact) acc₀ tv e₀_init hacc₀ he₀_init

/-- Specialization of `phase_apBlindRotateAcc` to the trivial accumulator `⟨0, tv⟩`. -/
theorem phase_apBlindRotate {n d q ℓ B_r r : ℕ}
    (b_g B_rgsw : ℕ)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (hpow : (∃ i, a i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_pos : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → 0 < q)
    (hq_g : d ≠ 0 → apActiveDigits B_r r a ≠ 0 → q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod (2 * d))
    (bk : APBootKey n d q ℓ B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ → Negacyclic ℤ d)
    (hbk : apActiveDigits B_r r a ≠ 0 → IsAPBootKey b_g S s_in bk e₀ e₁)
    (he₀ : apActiveDigits B_r r a ≠ 0 → ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : apActiveDigits B_r r a ≠ 0 → ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (apBlindRotate b_g bk a b tv).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ s_in).val) * tv + castPoly e_br ∧
      ∀ idx : Fin d,
        |e_br.coeffs idx| ≤
          (apActiveDigits B_r r a : ℤ) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  simpa only [apBlindRotate, Nat.cast_zero, zero_add] using
    phase_apBlindRotateAcc b_g B_rgsw 0 a b hpow hq_pos hq_g S s_in bk e₀ e₁ hbk he₀ he₁
      ⟨0, tv⟩ tv 0 (by simp [Ciphertext.phase]) (fun _ => by simp)

/-! ### 2. End-to-End Arbitrary-Secret AP/FHEW Programmable Bootstrapping -/

/-- Purely additive active-digit `ℓ_∞` noise bound for `apPBS` with `k` active base-`B_r` digits:
`0` at `k = 0`, and `pbsNoiseBound k d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks` for `k > 0`. -/
@[expose] def apPBSNoiseBound (k d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  if k = 0 then 0
  else pbsNoiseBound k d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks

/-- Computable arbitrary-secret AP/FHEW programmable bootstrapping (`apPBS`): mod-switches `ct_in`
to `2 * d`, runs zero-digit-skipping `apBlindRotate` on `testPoly f`, sample-extracts coefficient
`0`, and key-switches from `S.coeffs` back to `s_in` (materialized via `materializeLWECt`). -/
@[expose] def apPBS {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d]
    (b_g b_ks : ℕ) (bk : APBootKey n d q ℓ_br B_r r)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (f : ZMod (2 * d) → ZMod q)
    (ct_in : LWECiphertext n q) : LWECiphertext n q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := apBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  materializeLWECt (lweKeySwitch b_ks ksk (sampleExtract acc))

/-- **End-to-end AP/FHEW PBS phase and active-digit noise bound (`apPBS_phase`)**: for any
integer LWE secret `s_in : Fin n → ℤ`, `apPBS` evaluates `f` at the mod-switched phase `μ_ms` with
rounding error `≤ (1 + ∑ i, |s_in i|) / 2` and purely additive noise `≤ apPBSNoiseBound` at the
exact active-digit count `apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask`. All key and
decomposition premises are guarded on `apActiveDigits ≠ 0 →`. -/
theorem apPBS_phase {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (ct_in : LWECiphertext n q)
    (hpow : (∃ i, (lweModSwitch (2 * d) ct_in).mask i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ℤ)
    (bk : APBootKey n d q ℓ_br B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk e₀ e₁)
    (he₀ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ j c, |e_ksk j c| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (μ_q : ℤ)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q)) :
    let ct_ms := lweModSwitch (2 * d) ct_in
    let k := apActiveDigits B_r r ct_ms.mask
    ∃ (μ_ms e_out : ℤ),
      ct_ms.phase (fun i => (s_in i : ZMod (2 * d))) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 ∧
      (apPBS b_g b_ks bk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (apPBSNoiseBound k d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  intro ct_ms k
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_int_error_le (NeZero.pos q) s_in ct_in μ_q hct
  have hms_bd' : |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤
      (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 := by
    have hq2 : ((2 * d : ℕ) : ℚ) = (2 * d : ℚ) := by
      push_cast
      rfl
    rwa [hq2] at hms_bd
  set acc := apBlindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  have hms_eq : ct_ms.body - ct_ms.mask ⬝ᵥ (fun i => (s_in i : ZMod (2 * d))) =
      (μ_ms : ZMod (2 * d)) := hms_ph
  by_cases hk0 : k = 0
  · have hacc_eq : acc = (⟨0, testPoly f⟩ : Ciphertext d q).mulConst
        (negacyclicMonomial (2 * d - ct_ms.body.val)) :=
      apBlindRotateAcc_of_active_zero b_g bk ct_ms.mask ct_ms.body ⟨0, testPoly f⟩ hk0
    have hacc_mask : acc.mask = 0 := by
      simp [hacc_eq, Ciphertext.mulConst]
    have hse_mask : (sampleExtract acc).mask = 0 := by
      ext j
      simp [sampleExtract_mask, hacc_mask]
    have hdot0 : ct_ms.mask ⬝ᵥ (fun i => (s_in i : ZMod (2 * d))) = 0 :=
      dot_eq_zero_of_active_zero ct_ms.mask _ hpow hk0
    have hbody_eq : ct_ms.body = (μ_ms : ZMod (2 * d)) := by
      simpa only [hdot0, sub_zero] using hms_eq
    refine ⟨μ_ms, 0, hms_ph, hms_bd', ?_, by simp [apPBSNoiseBound, hk0]⟩
    rw [apPBS, materializeLWECt_eq]
    have hks : (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (fun i => (s_in i : ZMod q)) =
        acc.body.coeffs 0 := by
      simp [LWECiphertext.phase, lweKeySwitch_mask, lweKeySwitch_body, hse_mask,
        Radix.digit_eq_div_pow_mod, sampleExtract_body]
    rw [hks, hacc_eq, Ciphertext.mulConst, hbody_eq,
      coeffs_zero_negacyclicMonomial_mul_testPoly f hf, Int.cast_zero, add_zero]
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_apBlindRotate b_g B_rgsw ct_ms.mask ct_ms.body hpow
      (fun _ _ => NeZero.pos q) (fun _ => hq_g) S (fun i => (s_in i : ZMod (2 * d))) bk e₀ e₁ hbk
      he₀ he₁ (testPoly f)
    refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph, hms_bd',
      ?_, ?_⟩
    · rw [apPBS, materializeLWECt_eq,
        phase_lweKeySwitch b_ks (hq_ks hk0) (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk
          (hksk hk0),
        phase_sampleExtract, hbr_ph, hms_eq, Negacyclic.coeffs_add, Pi.add_apply,
        coeffs_zero_negacyclicMonomial_mul_testPoly f hf, coeffs_mapPoly, Int.coe_castRingHom,
        Int.cast_sub]
      ring
    · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk (he_ksk hk0)
      have hbr0 := hbr_bd 0
      simp only [apPBSNoiseBound, pbsNoiseBound, hk0, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat] at hks_bd hbr0 ⊢
      linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk)]

/-- **End-to-end AP/FHEW PBS correctness (`apPBS_correct`)**: for any arbitrary integer secret
`s_in : Fin n → ℤ`, any `[NeZero d]`, any `[NeZero q]`, and any negacyclic LUT `f` constant on the
rounding interval `{m + δ | |δ| ≤ tol + (1 + ∑ i, |s_in i|) / 2}`, `apPBS` evaluates `f m` with
purely additive active-digit noise `≤ apPBSNoiseBound`. -/
theorem apPBS_correct {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (ct_in : LWECiphertext n q)
    (hpow : (∃ i, (lweModSwitch (2 * d) ct_in).mask i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ℤ)
    (bk : APBootKey n d q ℓ_br B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk e₀ e₁)
    (he₀ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ j c, |e_ksk j c| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    let k := apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask
    ∃ e_out : ℤ,
      (apPBS b_g b_ks bk ksk f ct_in).phase (fun i => (s_in i : ZMod q)) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤ (apPBSNoiseBound k d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  intro k
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ :=
    apPBS_phase b_g b_ks B_rgsw B_lweks ct_in hpow hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁
      ksk e_ksk hksk he_ksk f hf μ_q hct
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2) hms_bd
    ⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero] using htol⟩
  exact ⟨e_out, by rwa [hμ, hflat δ hδ] at hpbs_ph, hpbs_bd⟩

/-- **End-to-end AP/FHEW PBS decoding correctness (`apPBS_decode_correct`)**: when `f m` encodes
`outMsg : ZMod p` at scale `⌊q / p⌋` and `hbudget` holds (which derives `NeZero q`),
`ZMod.modulusSwitch p` recovers `outMsg` from `apPBS b_g b_ks bk ksk f ct_in`. -/
theorem apPBS_decode_correct {n d q ℓ_br ℓ_ks B_r r p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (ct_in : LWECiphertext n q)
    (hpow : (∃ i, (lweModSwitch (2 * d) ct_in).mask i ≠ 0) → 2 * d ≤ B_r ^ r)
    (hq_g : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g))
    (hq_ks : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ℤ)
    (bk : APBootKey n d q ℓ_br B_r r)
    (e₀ e₁ : Fin n → Fin r → Fin (B_r - 1) → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsAPBootKey b_g S (fun i => (s_in i : ZMod (2 * d))) bk e₀ e₁)
    (he₀ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₀ i j u c).coeffs idx| ≤ B_rgsw)
    (he₁ : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ i j u c idx, |(e₁ i j u c).coeffs idx| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask ≠ 0 →
      ∀ j c, |e_ksk j c| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct_in.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i : Fin n, (s_in i).natAbs : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * apPBSNoiseBound (apActiveDigits B_r r (lweModSwitch (2 * d) ct_in).mask) d b_g ℓ_br
          B_rgsw b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((apPBS b_g b_ks bk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hph, hbd⟩ := apPBS_correct b_g b_ks B_rgsw B_lweks ct_in hpow hq_g hq_ks S s_in
    bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf m μ_q tol hct htol hflat
  rw [hph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbudget

/-! ### 3. Concrete Non-Binary, Non-Power-of-Two, and Boundary Witnesses -/

private abbrev fhewWitQ : ℕ := 2 ^ 18

private abbrev fhewWitSIn : Fin 3 → ℤ := ![2, -1, 1]

private def fhewWitS : Negacyclic (ZMod fhewWitQ) 6 := Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0]

private def fhewWitE : Negacyclic ℤ 6 := 1

private def fhewWitBk : APBootKey 3 6 fhewWitQ 9 4 2 :=
  ⟨fun i j u =>
    rgswEncrypt 2 fhewWitS
      (negacyclicMonomial (((u.val + 1) * 4 ^ j.val * ((fhewWitSIn i : ZMod 12).val)) % 12))
      (fun _ => 1) (fun _ => 1) (fun _ => fhewWitE) (fun _ => fhewWitE)⟩

private def fhewWitKsk : LWEKeySwitchKey 6 3 fhewWitQ 9 :=
  ⟨fun j c => ⟨![1, 1, 1], ![1, 1, 1] ⬝ᵥ (fun i => (fhewWitSIn i : ZMod fhewWitQ)) +
    (2 ^ (c.val * 2) : ZMod fhewWitQ) * fhewWitS.coeffs j + 1⟩⟩

private def fhewWitCt : LWECiphertext 3 fhewWitQ :=
  ⟨![87381, 0, 43691],
    ![87381, 0, 43691] ⬝ᵥ (fun i => (fhewWitSIn i : ZMod fhewWitQ)) +
      ((fhewWitQ / 4 : ℕ) : ZMod fhewWitQ)⟩

private theorem fhewWit_isNegLUT_quarter {q : ℕ} (hq : 4 ∣ q) :
    IsNegacyclicLUT 6 q (fun x =>
      if x.val < 6 then ((3 * (q / 4) : ℕ) : ZMod q) else ((1 * (q / 4) : ℕ) : ZMod q)) := by
  intro x
  have hx : x.val < 12 := ZMod.val_lt x
  have hadd : (x + ((6 : ℕ) : ZMod (2 * 6))).val = if x.val < 6 then x.val + 6 else x.val - 6 := by
    rw [ZMod.val_add, show ((6 : ℕ) : ZMod (2 * 6)).val = 6 by decide]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hsum : ((3 * (q / 4) : ℕ) : ZMod q) + ((1 * (q / 4) : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_add, show 3 * (q / 4) + 1 * (q / 4) = 4 * (q / 4) by ring,
      Nat.mul_div_cancel' hq, ZMod.natCast_self]
  by_cases h : x.val < 6
  · simp only [h, ↓reduceIte]
    rw [show (x + ((6 : ℕ) : ZMod (2 * 6))).val = x.val + 6 by simpa [h] using hadd,
      ite_eq_right (by omega)]
    exact eq_neg_of_add_eq_zero_right hsum
  · simp only [h, ↓reduceIte]
    rw [show (x + ((6 : ℕ) : ZMod (2 * 6))).val = x.val - 6 by simpa [h] using hadd,
      ite_eq_left (by omega)]
    exact eq_neg_of_add_eq_zero_left hsum

private theorem fhewWitMsMask : (lweModSwitch 12 fhewWitCt).mask = ![4, 0, 2] := by
  ext i
  fin_cases i
  · simp only [lweModSwitch_mask, fhewWitCt, Fin.zero_eta, Matrix.cons_val_zero]
    change ZMod.modulusSwitch 12 ((87381 : ℤ) : ZMod fhewWitQ) = 4
    rw [ZMod.modulusSwitch_intCast (by norm_num [fhewWitQ]),
      ZMod.round_scale_eq_div (by norm_num [fhewWitQ])]
    norm_num [fhewWitQ]
  · simp only [lweModSwitch_mask, fhewWitCt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    change ZMod.modulusSwitch 12 ((0 : ℤ) : ZMod fhewWitQ) = 0
    rw [ZMod.modulusSwitch_intCast (by norm_num [fhewWitQ]),
      ZMod.round_scale_eq_div (by norm_num [fhewWitQ])]
    norm_num [fhewWitQ]
  · simp only [lweModSwitch_mask, fhewWitCt, Fin.reduceFinMk, Matrix.cons_val]
    change ZMod.modulusSwitch 12 ((43691 : ℤ) : ZMod fhewWitQ) = 2
    rw [ZMod.modulusSwitch_intCast (by norm_num [fhewWitQ]),
      ZMod.round_scale_eq_div (by norm_num [fhewWitQ])]
    norm_num [fhewWitQ]

-- W1: Non-binary, non-ternary secret `![2, -1, 1]`, non-power-of-two `d = 6`, base `B_r = 4`,
-- `r = 2`, EVEN `q = 2 ^ 18` (`¬ Odd q`), `p = 4`, nonzero `S = X`, nonzero masks and key errors,
-- and exact zero-digit savings `apActiveDigits = 2 < 6 = 3 * 2`.
private example :
    let f : ZMod 12 → ZMod fhewWitQ := fun x =>
      if x.val < 6 then ((3 * (fhewWitQ / 4) : ℕ) : ZMod fhewWitQ)
      else ((1 * (fhewWitQ / 4) : ℕ) : ZMod fhewWitQ)
    ¬ Odd fhewWitQ ∧ apActiveDigits (d := 6) 4 2 (lweModSwitch 12 fhewWitCt).mask = 2 ∧
      apActiveDigits (d := 6) 4 2 (lweModSwitch 12 fhewWitCt).mask < 3 * 2 ∧
      ZMod.modulusSwitch 4
        ((apPBS 2 2 fhewWitBk fhewWitKsk f fhewWitCt).phase
          (fun i => (fhewWitSIn i : ZMod fhewWitQ))) = (3 : ZMod 4) := by
  intro f
  have hact : apActiveDigits (d := 6) 4 2 (lweModSwitch 12 fhewWitCt).mask = 2 := by
    rw [fhewWitMsMask]
    decide
  have he : ∀ r : Fin 6, |fhewWitE.coeffs r| ≤ (1 : ℕ) := fun r => by
    simpa only [fhewWitE, Nat.cast_one] using Negacyclic.abs_one_coeffs_le (d := 6) r
  have hbk : IsAPBootKey 2 fhewWitS (fun i => (fhewWitSIn i : ZMod 12)) fhewWitBk
      (fun _ _ _ _ => fhewWitE) (fun _ _ _ _ => fhewWitE) := fun i j u =>
    isRGSW_rgswEncrypt 2 fhewWitS _ _ _ _ _
  have hksk : IsLWEKeySwitchKey 2 (fun i => (fhewWitSIn i : ZMod fhewWitQ)) fhewWitS.coeffs
      fhewWitKsk (fun _ _ => 1) := fun j c => by
    simp only [fhewWitKsk, LWECiphertext.phase]
    ring
  have hf : IsNegacyclicLUT 6 fhewWitQ f := fhewWit_isNegLUT_quarter (by norm_num [fhewWitQ])
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (1 + ((∑ i : Fin 3, (fhewWitSIn i).natAbs : ℕ) : ℚ)) / 2 →
      f ((3 : ZMod 12) + (δ : ZMod 12)) = f (3 : ZMod 12) := fun δ hδ => by
    have ⟨hl, hr⟩ := abs_le.mp (show |(δ : ℚ)| ≤ 5 / 2 by
      rw [show ∑ i : Fin 3, (fhewWitSIn i).natAbs = 4 by decide] at hδ
      norm_num at hδ ⊢
      exact hδ)
    have hlo : -2 ≤ δ := by
      by_contra hc
      linarith [show (δ : ℚ) ≤ -3 by exact_mod_cast (by omega : δ ≤ -3)]
    have hhi : δ ≤ 2 := by
      by_contra hc
      linarith [show (3 : ℚ) ≤ δ by exact_mod_cast (by omega : 3 ≤ δ)]
    have hlt : ((3 : ZMod 12) + (δ : ZMod 12)).val < 6 := by
      rcases (by omega : δ = -2 ∨ δ = -1 ∨ δ = 0 ∨ δ = 1 ∨ δ = 2) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [f, ite_eq_left hlt, ite_eq_left (by decide : (3 : ZMod 12).val < 6)]
  have hval3 : (3 : ZMod 12).val = 3 := by decide
  have hval3p : (3 : ZMod 4).val = 3 := by decide
  have hdec := apPBS_decode_correct (p := 4) 2 2 1 1 fhewWitCt (fun _ => by norm_num)
    (fun _ => by norm_num [fhewWitQ]) (fun _ => by norm_num [fhewWitQ]) fhewWitS fhewWitSIn
    fhewWitBk _ _ (fun _ => hbk) (fun _ _ _ _ _ idx => he idx) (fun _ _ _ _ _ idx => he idx)
    fhewWitKsk _ (fun _ => hksk) (fun _ _ _ => by norm_num) f hf (3 : ZMod 12)
    (fhewWitQ / 4 : ℕ) 0 (3 : ZMod 4)
    (by
      simp only [fhewWitCt, LWECiphertext.phase, fhewWitQ]
      norm_num)
    (by
      simp only [hval3, fhewWitQ]
      norm_num) hflat
    (by simp [f, hval3, hval3p, fhewWitQ])
    (by
      rw [hact]
      simp only [apPBSNoiseBound, pbsNoiseBound, fhewWitQ]
      norm_num)
  exact ⟨by
      rintro ⟨t, ht⟩
      dsimp only [fhewWitQ] at ht
      omega, hact, by omega, hdec⟩

-- W2: Boundary witnesses showing all key/modulus guards are inactive when `apActiveDigits = 0`:
-- `n = 0` for `apBlindRotateAcc = ⟨0, 0⟩`, `n = 2` with `a = 0` at `q = 0, b_g = ℓ = 0` for
-- `phase_apBlindRotateAcc`, and `n = 2` with zero mod-switched mask at `q = 2 ^ 16` and
-- `b_g = ℓ_br = b_ks = ℓ_ks = 0` for `apPBS_decode_correct`.
private example :
    let bk0 : APBootKey 0 6 0 0 0 0 := ⟨Fin.elim0⟩
    let bkZ : APBootKey 2 6 0 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let bkP : APBootKey 2 6 (2 ^ 16) 0 0 0 := ⟨fun _ => Fin.elim0⟩
    let kskP : LWEKeySwitchKey 6 2 (2 ^ 16) 0 := ⟨fun _ => Fin.elim0⟩
    let ctZ : LWECiphertext 2 (2 ^ 16) := ⟨0, ((3 * (2 ^ 16 / 12) : ℕ) : ZMod (2 ^ 16))⟩
    let fZ : ZMod 12 → ZMod (2 ^ 16) := fun x =>
      if x.val < 6 then ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
      else ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
    (apBlindRotateAcc 0 bk0 Fin.elim0 0 ⟨0, 0⟩ = ⟨0, 0⟩) ∧
    (apActiveDigits (d := 6) 0 0 (0 : Fin 2 → ZMod 12) = 0) ∧
    (apActiveDigits (d := 0) 0 1 (![1] : Fin 1 → ZMod (2 * 0)) = 0) ∧
    (∃ e_br : Negacyclic ℤ 0,
      (apBlindRotateAcc 0 (⟨fun _ _ _ => ⟨Fin.elim0, Fin.elim0⟩⟩ : APBootKey 1 0 0 0 2 1)
          ![1] 0 ⟨0, 0⟩).phase 0 = 0 + castPoly e_br ∧ ∀ idx, |e_br.coeffs idx| ≤ 0) ∧
    (∃ e_br : Negacyclic ℤ 6,
      (apBlindRotateAcc 0 bkZ 0 0 ⟨0, 0⟩).phase 0 = 0 + castPoly e_br ∧
      ∀ idx, |e_br.coeffs idx| ≤ 0) ∧
    ZMod.modulusSwitch 4 ((apPBS 0 0 bkP kskP fZ ctZ).phase 0) = (3 : ZMod 4) := by
  intro bk0 bkZ bkP kskP ctZ fZ
  have hms0 : (lweModSwitch 12 ctZ).mask = 0 := by
    ext i
    simp only [lweModSwitch_mask, ctZ, Pi.zero_apply]
    change ZMod.modulusSwitch 12 ((0 : ℤ) : ZMod (2 ^ 16)) = 0
    rw [ZMod.modulusSwitch_intCast (by norm_num), ZMod.round_scale_eq_div (by norm_num)]
    norm_num
  have hact0 : apActiveDigits (d := 6) 0 0 (lweModSwitch 12 ctZ).mask = 0 := by
    simp [apActiveDigits, hms0]
  have hfZ : IsNegacyclicLUT 6 (2 ^ 16) fZ := fhewWit_isNegLUT_quarter (by norm_num)
  have hval3 : (3 : ZMod 12).val = 3 := by decide
  have hval3p : (3 : ZMod 4).val = 3 := by decide
  have hdecZ := apPBS_decode_correct (p := 4) 0 0 0 0 ctZ
    (fun ⟨i, hi⟩ => (hi (congrFun hms0 i)).elim) (fun h => (h hact0).elim)
    (fun h => (h hact0).elim) 0 (fun _ => 0) bkP (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun h => (h hact0).elim) (fun h => (h hact0).elim) (fun h => (h hact0).elim)
    kskP (fun _ => Fin.elim0) (fun h => (h hact0).elim) (fun h => (h hact0).elim)
    fZ hfZ (3 : ZMod 12) (3 * (2 ^ 16 / 12) : ℕ) (1 / 100) (3 : ZMod 4)
    (by simp [ctZ, LWECiphertext.phase])
    (by
      simp only [hval3]
      norm_num)
    (fun δ hδ => by
      have ⟨hl, hr⟩ := abs_le.mp (show |(δ : ℚ)| ≤ 51 / 100 by
        simp only [Int.natAbs_zero, Finset.sum_const_zero, Nat.cast_zero, add_zero] at hδ
        linarith)
      have h0 : δ = 0 := by
        by_contra hc
        rcases lt_or_gt_of_ne hc with hlt | hgt
        · have : (δ : ℚ) ≤ -1 := by exact_mod_cast (by omega : δ ≤ -1)
          linarith
        · have : (1 : ℚ) ≤ δ := by exact_mod_cast (by omega : 1 ≤ δ)
          linarith
      subst h0
      simp)
    (by simp [fZ, hval3, hval3p])
    (by
      simp only [hact0, apPBSNoiseBound]
      norm_num)
  refine ⟨by simp [apBlindRotateAcc, materializeCiphertext_eq, Ciphertext.mulConst],
    by simp [apActiveDigits], by simp [apActiveDigits], ?_, ?_, hdecZ⟩
  · simpa using phase_apBlindRotateAcc (n := 1) (d := 0) (q := 0) (ℓ := 0) (B_r := 2) (r := 1)
      0 0 0 ![1] 0 (fun _ => by decide) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      0 0 ⟨fun _ _ _ => ⟨Fin.elim0, Fin.elim0⟩⟩ (fun _ _ _ => Fin.elim0) (fun _ _ _ => Fin.elim0)
      (fun _ _ _ _ => ⟨fun c => c.elim0, fun c => c.elim0⟩) (fun _ _ _ _ _ idx => idx.elim0)
      (fun _ _ _ _ _ idx => idx.elim0) ⟨0, 0⟩ 0 0 (by simp [Ciphertext.phase])
      (fun idx => idx.elim0)
  simpa using phase_apBlindRotateAcc (n := 2) (d := 6) (q := 0) (ℓ := 0) (B_r := 0) (r := 0)
    0 0 0 0 0 (fun ⟨_, hi⟩ => (hi rfl).elim) (by simp [apActiveDigits]) (by simp [apActiveDigits])
    0 0 bkZ (fun _ => Fin.elim0) (fun _ => Fin.elim0) (by simp [apActiveDigits])
    (by simp [apActiveDigits]) (by simp [apActiveDigits]) ⟨0, 0⟩ 0 0
    (by simp [Ciphertext.phase]) (fun _ => by simp)

end Cslib.Crypto.RLWE.TFHE
