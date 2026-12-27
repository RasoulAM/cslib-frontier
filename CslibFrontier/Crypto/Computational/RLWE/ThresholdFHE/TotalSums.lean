/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collective-Key Packed Rotate-and-Sum Aggregations for Threshold RLWE FHE

Composes 1-round collective Galois automorphism key generation (`ThresholdFHE.collectiveAutKey`)
with packed rotate-and-sum aggregations (`SlotBatching.rowSum`, `SlotBatching.totalSum`, and
`RLWE.totalSumsCt`), additive `n`-of-`n` and `(k + 1)`-of-`n` Shamir 1-round threshold decryption,
and unconditional `Q`-query smudging simulation across BFV, BGV, and CKKS:

1. **Collective-key rotate-and-sum phase and noise
   (`collectiveRowSum_phase_and_noise_le`, `collectiveTotalSum_phase_and_noise_le`)**: aggregates
   power-of-two rotation keys (`5 ^ (2 ^ r)`) and (for `totalSum`) the row-swap conjugation key
   (`2 * 2 ^ m - 1`) via `isKSK_collectiveAutKey`, yielding key-switching error `n * B_e` without
   any single party holding `∑ i, s i`.
2. **Additive `n`-of-`n` threshold decryption
   (`batchEquiv_threshold_totalSum_bfvDecrypt`, `batchEquiv_threshold_totalSum_bgvDecrypt`,
   `threshold_ckksTotalSums_decrypt_error_le`)**: combines collective `totalSum` / `totalSumsCt`
   with 1-round smudged additive decryption across BFV, BGV, and CKKS.
3. **`(k + 1)`-of-`n` Shamir threshold decryption
   (`batchEquiv_shamir_totalSum_bfvDecrypt`, `batchEquiv_shamir_totalSum_bgvDecrypt`,
   `shamir_ckksTotalSums_decrypt_error_le`)**: combines collective `totalSum` / `totalSumsCt` with
   coalition-independent integer-Lagrange Shamir decryption for any qualifying committee
   `S` (`k + 1 ≤ S.card`).
4. **`Q`-query smudging simulation
   (`threshold_totalSum_partialDecrypt_multi_closeTo`, `shamir_totalSum_multiShamir_closeTo`)**:
   proves unconditional `CloseTo` simulation bounds on `Q` collective `totalSum` outputs against
   any proper additive coalition `C ≠ Finset.univ` or bounded Shamir coalition `C ⊆ L`
   (`L.card = k`) for any noise scale `η : ℕ` (covering BFV and CKKS at `η = 1`, and BGV at
   `η = t`).

## Scope

* Reuses `ThresholdFHE.collectiveAutKey`, `SlotBatching.rowSum`, `SlotBatching.totalSum`,
  `RLWE.totalSumsCt`, `ThresholdFHE.{bfvDecrypt,bgvDecrypt,ckksDecrypt}`,
  `ThresholdFHE.{shamirBfvDecrypt,shamirBgvDecrypt,ckksShamirDecrypt}`,
  `ThresholdFHE.partialDecrypt_multi_closeTo`, and `ThresholdFHE.multiShamir_closeTo` directly.
* Passive (honest-but-curious) model with fixed corrupt coalition `C`. The `n`-of-`n` additive
  theorems evaluate `rowSum` / `totalSum` at the summed secret `∑ i : Fin n, s i` with per-party
  key-generation noise bounded by `B_e` (total `n * B_e`); Shamir theorems additionally require
  prime `q`, `k < n < q`, and (for BFV/BGV) `Nat.Coprime (Nat.factorial n) t`. On
  `collectiveRowSum_phase_and_noise_le` and both CKKS theorems, modulus coverage `q ≤ 2 ^ (ℓ * b)`
  is guarded by `1 < m →` so `m = 1` runs rotation-free with `b = ℓ = 0`.
* `partialDecrypt_multi_closeTo` and `multiShamir_closeTo` simulate the combined `totalSum`
  output transcripts via `noncomputable` ideal `PMF`s with no PPT witness. Distributed key
  generation transcripts, active/malicious security, adaptive corruptions, and runtime
  certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveRowSum_phase_and_noise_le`: phase and `ℓ_∞` noise
  bound for `SlotBatching.rowSum` under `collectiveAutKey` rotation keys.
* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveTotalSum_phase_and_noise_le`: phase and `ℓ_∞` noise
  bound for `SlotBatching.totalSum` under `collectiveAutKey` rotation and row-swap keys.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_threshold_totalSum_bfvDecrypt`: additive `n`-of-`n`
  threshold BFV slot-sum decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_threshold_totalSum_bgvDecrypt`: additive `n`-of-`n`
  threshold BGV slot-sum decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_ckksTotalSums_decrypt_error_le`: additive `n`-of-`n`
  threshold CKKS slot-sum approximate decryption error bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_shamir_totalSum_bfvDecrypt`: Shamir `(k + 1)`-of-`n`
  threshold BFV slot-sum decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_shamir_totalSum_bgvDecrypt`: Shamir `(k + 1)`-of-`n`
  threshold BGV slot-sum decryption correctness.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_ckksTotalSums_decrypt_error_le`: Shamir `(k + 1)`-of-`n`
  threshold CKKS slot-sum approximate decryption error bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_totalSum_partialDecrypt_multi_closeTo`: additive
  `n`-of-`n` `Q`-query smudging simulation bound on `SlotBatching.totalSum` outputs.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamir_totalSum_multiShamir_closeTo`: Shamir `(k + 1)`-of-`n`
  `Q`-query smudging simulation bound on `SlotBatching.totalSum` outputs.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11),
  pp. 612–613, 1979.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Cslib.Probability
open scoped NNReal

/-! ### 1. Shared Private Helpers -/

private theorem abs_totalSumPoly_le {m B : ℕ} (hm : 1 ≤ m) {v : Negacyclic ℤ (2 ^ m)}
    (hv : ∀ idx, |v.coeffs idx| ≤ (B : ℤ)) (idx : Fin (2 ^ m)) :
    let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
    |(rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs).coeffs idx| ≤
      ((2 ^ m * B : ℕ) : ℤ) := by
  intro rs
  have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := mul_pow_sub_one (by omega : m ≠ 0) 2
  have h1 := abs_add_swap_le (p := rs) (B := 2 ^ (m - 1) * B) (fun idx' => by
    dsimp only [rs]
    rw [← totalSumsPoly_eq_sum]
    exact abs_totalSumsPoly_le (m - 1) hv idx') idx
  rwa [← mul_assoc, hpow] at h1

private theorem batchEquiv_castPoly_totalSum {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m)
    (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (p : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hp : castPoly (q := t) p = (batchEquiv hm ζ hprim).symm u)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) p
    batchEquiv hm ζ hprim
        (castPoly (q := t)
          (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  intro rs
  rw [show castPoly (q := t)
      (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs) =
      (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) +
      galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) ((batchEquiv hm ζ hprim).symm u)) by
        simp only [rs, map_add, map_sum, mapPoly_galoisAutomorph, hp],
    batchEquiv_totalSum_poly hm ζ hprim]
  simp only [RingEquiv.apply_symm_apply]

private theorem two_mul_pow_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    2 * 2 ^ (m - 1) - 1 = 2 ^ m - 1 := by
  rw [mul_pow_sub_one (by omega : m ≠ 0) 2]

private theorem ckksTotalSums_collective_phase {m q n b ℓ B_e : ℕ} {Δ E_in : ℝ}
    (hm : 1 ≤ m) (hq_pos : 0 < q) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare 1 b
      (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val))
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (totalSumsCt b ℓ (fun r => collectiveAutKey (a_rot r) (rotShares r)) ct).phase
          (∑ i : Fin n, s i) = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ : ℂ) * ∑ r : Fin (2 ^ m / 2), z r‖ ≤
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in := by
  have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
  have hkeys := fun r : Fin (m - 1) =>
    isKSK_collectiveAutKey 1 b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
      (odd_powMod_five m (2 ^ r.val)) (a_rot r) s (e_rot r) (rotShares r) (hrot r) (he_rot r)
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_phase_and_error_le hm b ℓ (n * B_e)
    (fun _ => hq_pos) (fun h => hq (hk_iff.mp h)) (∑ i : Fin n, s i)
    (fun r => collectiveAutKey (a_rot r) (rotShares r))
    (fun r j => ∑ i : Fin n, e_rot r i j)
    (fun r => by simpa only [Nat.cast_one, one_smul] using (hkeys r).1)
    (fun r j idx => (hkeys r).2 j idx) ct v_in z hph hE
  refine ⟨v_out, hph_out, fun j => ?_⟩
  simpa only [sum_rot_eq_sum hm z j] using hE_out j

/-! ### 2. Collective-Key Rotate-and-Sum Phase and Noise Bounds -/

/-- Exact `η`-scaled phase and `ℓ_∞` noise bound for `SlotBatching.rowSum` using 1-round
collective rotation keys `collectiveAutKey`: key-switching error scales by `n * B_e` with no party
holding `∑ i, s i`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded by `1 < m →` (at `m ≤ 1`,
`rowSum` is the identity with zero key-switching error). -/
theorem collectiveRowSum_phase_and_noise_le {m q n : ℕ} (η b ℓ B_e : ℕ)
    (hq : 1 < m → q ≤ 2 ^ (ℓ * b)) (hq_pos : 1 < m → 0 < q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v) :
    let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (rowSum b ℓ rotKeys ct).phase (∑ i : Fin n, s i) =
        castPoly (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v +
          (η : ℤ) • e_ks) ∧
      ∀ idx : Fin (2 ^ m), |e_ks.coeffs idx| ≤
        (((2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ) := by
  intro rotKeys
  by_cases hm : 1 < m
  · have : NeZero q := ⟨(hq_pos hm).ne'⟩
    have hkeys := fun r : Fin (m - 1) =>
      isKSK_collectiveAutKey η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
        (a_rot r) s (e_rot r) (rotShares r) (hrot r) (he_rot r)
    exact rowSum_phase_and_noise_le b ℓ η (n * B_e) (hq hm) (∑ i : Fin n, s i) rotKeys
      (fun r j => ∑ i : Fin n, e_rot r i j) (fun r => (hkeys r).1)
      (fun r j idx => (hkeys r).2 j idx) ct v hph
  · have hm0 : m - 1 = 0 := by omega
    refine ⟨0, ?_, fun idx => by simp [hm0]⟩
    have hrow : rowSum b ℓ rotKeys ct = ct := by
      simp [rowSum, hm0]
    rw [hrow, hph, smul_zero, add_zero]
    congr 1
    have hsum : (∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v) =
        v := by
      rw [hm0, pow_zero, Fin.sum_univ_one]
      simp [galoisAutomorph_one]
    exact hsum.symm

/-- Exact `η`-scaled phase and `ℓ_∞` noise bound for `SlotBatching.totalSum` using 1-round
collective rotation and row-swap keys `collectiveAutKey`: key-switching error scales by `n * B_e`
with no party holding `∑ i, s i`. -/
theorem collectiveTotalSum_phase_and_noise_le {m q n : ℕ} [NeZero q] (η b ℓ B_e : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare η b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) (a_swap) (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v) :
    let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
    let swapKey := collectiveAutKey a_swap swapShares
    let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (totalSum b ℓ rotKeys swapKey ct).phase (∑ i : Fin n, s i) =
        castPoly (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs +
          (η : ℤ) • e_ks) ∧
      ∀ idx : Fin (2 ^ m), |e_ks.coeffs idx| ≤
        (((2 * 2 ^ (m - 1) - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ) := by
  intro rotKeys swapKey rs
  have hkeys := fun r : Fin (m - 1) =>
    isKSK_collectiveAutKey η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) s (e_rot r) (rotShares r) (hrot r) (he_rot r)
  have hsw := isKSK_collectiveAutKey η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
    a_swap s e_swap swapShares hswap he_swap
  exact totalSum_phase_and_noise_le b ℓ η (n * B_e) hq (∑ i : Fin n, s i) rotKeys
    (fun r j => ∑ i : Fin n, e_rot r i j) (fun r => (hkeys r).1)
    (fun r j idx => (hkeys r).2 j idx) swapKey (fun j => ∑ i : Fin n, e_swap i j)
    hsw.1 (fun j idx => hsw.2 j idx) ct v hph

private theorem collectiveTotalSum_phase_split {m q n b ℓ η B_ksk B_in : ℕ} [NeZero q]
    (hm : 1 ≤ m) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_ksk : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare η b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_ksk : ℤ))
    (ct : Ciphertext (2 ^ m) q) (target_in err_in : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly target_in + castPoly ((η : ℤ) • err_in))
    (herr : ∀ idx, |err_in.coeffs idx| ≤ (B_in : ℤ)) :
    let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
    let swapKey := collectiveAutKey a_swap swapShares
    let rs_t := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) target_in
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (totalSum b ℓ rotKeys swapKey ct).phase (∑ i : Fin n, s i) =
        castPoly (rs_t + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs_t) +
          castPoly ((η : ℤ) • e_out) ∧
      ∀ idx, |e_out.coeffs idx| ≤
        ((2 ^ m * B_in + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_ksk)) : ℕ) : ℤ) := by
  intro rotKeys swapKey rs_t
  let rs_e := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) err_in
  let err_sum := rs_e + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs_e
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le η b ℓ B_ksk hq s a_rot
    e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct
    (target_in + (η : ℤ) • err_in) (by rwa [map_add])
  refine ⟨err_sum + e_ks, ?_, fun idx => ?_⟩
  · rw [hph_out, ← map_add]
    congr 1
    simp only [rs_t, rs_e, err_sum, Finset.sum_add_distrib, Finset.smul_sum, map_add, map_sum,
      map_zsmul, smul_add]
    abel
  · rw [two_mul_pow_sub_one_eq hm] at he_ks
    rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_totalSumPoly_le hm herr idx) (he_ks idx))

/-! ### 3. Additive `n`-of-`n` Threshold Total-Sum Decryption -/

/-- Additive `n`-of-`n` threshold BFV slot-sum decryption correctness: composes collective
`totalSum` with 1-round `bfvDecrypt` and `bfvPartial`, recovering `∑ r, ∑ c, u r c` in every slot
whenever `2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm)
+ (q % t) * (2 ^ m * (t - 1))) < q`. -/
theorem batchEquiv_threshold_totalSum_bfvDecrypt {m t q n b ℓ B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare 1 b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare 1 b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) +
        n * B_sm) + (q % t) * (2 ^ m * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (a_rot r) (rotShares r))
      (collectiveAutKey a_swap swapShares) ct
    batchEquiv hm ζ hprim
        (bfvDecrypt t Finset.univ ctOut (fun i => bfvPartial ctOut (s i) (e_sm i))) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  have : NeZero q := ⟨by omega⟩
  intro ctOut
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  let rs_m := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) m0
  let mOut := rs_m + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs_m
  obtain ⟨e_tot, hph_out, he_tot⟩ := collectiveTotalSum_phase_split (η := 1) hm hq s a_rot e_rot
    rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct
    ((BFV.delta q t : ℤ) • m0) v (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hv
  have hcomb : Ciphertext.phase 0
      ⟨0, combine Finset.univ ctOut fun i => bfvPartial ctOut (s i) (e_sm i)⟩ =
      castPoly ((BFV.delta q t : ℤ) • mOut + (e_tot - ∑ i : Fin n, e_sm i)) := by
    have hc := combine_scaled_eq Finset.univ 1 (∑ i : Fin n, s i) s rfl ctOut e_sm
    rw [Ciphertext.phase, mul_zero, sub_zero]
    rw [show (fun i => bfvPartial ctOut (s i) (e_sm i)) =
      fun i => partialScaled 1 ctOut (s i) (e_sm i) from
      funext fun i => by simp [bfvPartial, partialScaled], hc, hph_out]
    simp only [Nat.cast_one, one_smul, ← map_add, ← map_sub]
    congr 1
    simp only [rs_m, mOut, map_zsmul, map_sum, ← Finset.smul_sum, smul_add]
    abel
  have hdec_eq := BFV.decrypt_correct_int 0 _ mOut (e_tot - ∑ i : Fin n, e_sm i) hcomb fun idx => by
    have hm_bd := abs_totalSumPoly_le hm (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)) idx
    have he_bd : |(e_tot - ∑ i : Fin n, e_sm i).coeffs idx| ≤
        ((2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) +
          n * B_sm : ℕ) : ℤ) := by
      have hsm_bd : |(∑ i : Fin n, e_sm i).coeffs idx| ≤ ((n * B_sm : ℕ) : ℤ) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ e_sm idx fun i _ => hsm i idx
      rw [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add]
      exact (abs_sub _ _).trans (add_le_add (he_tot idx) hsm_bd)
    have hq' : (2 : ℤ) * ((t : ℤ) *
        ((2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) +
          n * B_sm : ℕ) : ℤ) +
        ((q % t : ℕ) : ℤ) * ((2 ^ m * (t - 1) : ℕ) : ℤ)) < (q : ℤ) := by exact_mod_cast hdec
    nlinarith [Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
  rw [bfvDecrypt, hdec_eq]
  exact batchEquiv_castPoly_totalSum hm ζ hprim m0 u (BFV.castPoly_plainLift _) row col

/-- Additive `n`-of-`n` threshold BGV slot-sum decryption correctness: composes collective
`totalSum` with 1-round `bgvDecrypt` and `bgvPartial`, recovering `∑ r, ∑ c, u r c` in every slot
whenever `2 * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
n * t * B_sm) < q`. -/
theorem batchEquiv_threshold_totalSum_bgvDecrypt {m t q n b ℓ B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare t b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare t b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
        n * t * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := totalSum b ℓ (fun r => collectiveAutKey (a_rot r) (rotShares r))
      (collectiveAutKey a_swap swapShares) ct
    batchEquiv hm ζ hprim
        (bgvDecrypt t Finset.univ ctOut (fun i => bgvPartial t ctOut (s i) (e_sm i))) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  have : NeZero q := ⟨by omega⟩
  intro ctOut
  let rs := ∑ r : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v
  let vOut := rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le t b ℓ B_e hq s a_rot
    e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct v hph
  have hdec' := bgv_decrypt_correct
    (B_v := 2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t)
    (∑ i : Fin n, s i) s rfl ctOut (vOut + (t : ℤ) • e_ks) (castPoly (q := t) vOut) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun idx => by
      rw [two_mul_pow_sub_one_eq hm] at he_ks
      have h1 : |vOut.coeffs idx| ≤ ((2 ^ m * B_v : ℕ) : ℤ) := abs_totalSumPoly_le hm hv idx
      have h2 := mul_le_mul_of_nonneg_left (he_ks idx) (Int.natCast_nonneg t)
      rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htri := abs_add_le (vOut.coeffs idx) ((t : ℤ) * e_ks.coeffs idx)
      rw [abs_mul, Int.abs_natCast] at htri
      exact htri.trans ((add_le_add h1 h2).trans_eq (by
        push_cast
        ring)))
    hsm
    (by linarith)
  rw [hdec']
  exact batchEquiv_castPoly_totalSum hm ζ hprim v u hmu row col

/-- Additive `n`-of-`n` threshold CKKS slot-sum approximate decryption error bound: composes
collective `totalSumsCt` with 1-round `ckksDecrypt`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded
by `1 < m →` so `m = 1` runs rotation-free with `b = ℓ = 0`; `1 ≤ m` is derived from `j` and
`0 < q` from `hnowrap`. -/
theorem threshold_ckksTotalSums_decrypt_error_le {m q n b ℓ B_e B_sm : ℕ}
    {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ r i, rotShares r i = collectiveAutKeyShare 1 b
      (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val))
      (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in)
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
      ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in + ((n * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ctOut := totalSumsCt b ℓ (fun r => collectiveAutKey (a_rot r) (rotShares r)) ct
    ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (s i) (e_sm i)) j -
        ∑ r : Fin (2 ^ m / 2), z r‖ ≤
      (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in +
        (2 ^ m : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ctOut
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    exact (Nat.not_lt_zero _ j.isLt).elim
  have hq_pos : 0 < q := by
    have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hE ⟨0, by
      exact Nat.div_pos (by exact Nat.le_self_pow (by omega) 2) two_pos⟩)
    have hnn : 0 ≤ Δ * ‖∑ r : Fin (2 ^ m / 2), z r‖ +
        ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in + ((n * B_sm : ℕ) : ℝ) := by
      unfold ckksTotalSumsErr
      positivity
    exact_mod_cast (by linarith : (0 : ℝ) < q)
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_collective_phase hm hq_pos hq s a_rot e_rot
    rotShares hrot he_rot ct v_in z hph hE
  have hres := ckks_decrypt_approx_error_of_sum (B_e := 0) (B_sm := B_sm)
    (pow_ne_zero m two_ne_zero) hΔ Finset.univ (∑ i : Fin n, s i) s rfl ctOut v_out 0 e_sm
    (fun _ => ∑ r : Fin (2 ^ m / 2), z r) (by simpa only [add_zero] using hph_out) hE_out
    (fun _ => by simp) (fun i _ idx => hsm i idx) (fun idx => by
      have hv_bd := CKKS.abs_coeffs_int_le_of_approx hm hΔ.le v_out
        (fun _ => ∑ r : Fin (2 ^ m / 2), z r) (fun _ => le_rfl) hE_out idx
      have hsm_bd : |((∑ i : Fin n, e_sm i).coeffs idx : ℝ)| ≤ ((n * B_sm : ℕ) : ℝ) := by
        exact_mod_cast (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul] using
          Negacyclic.abs_sum_coeffs_le Finset.univ e_sm idx fun i _ => hsm i idx :
          |(∑ i : Fin n, e_sm i).coeffs idx| ≤ ((n * B_sm : ℕ) : ℤ))
      simp only [add_zero, Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
      linarith [abs_sub (v_out.coeffs idx : ℝ) ((∑ i : Fin n, e_sm i).coeffs idx : ℝ)]) j
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
    zero_add] using hres

/-! ### 4. Shamir `(k + 1)`-of-`n` Threshold Total-Sum Decryption -/

/-- `(k + 1)`-of-`n` Shamir threshold BFV slot-sum decryption correctness: composes collective
`totalSum` (under `∑ i, s i`) with coalition-independent `shamirBfvDecrypt` over any qualifying
committee `S` (`k + 1 ≤ S.card`). -/
theorem batchEquiv_shamir_totalSum_bfvDecrypt {m t q k n b ℓ B_e B_v B_sm : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ j i, rotShares j i = collectiveAutKeyShare 1 b (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
      (a_rot j) (s i) (fun l => castPoly (e_rot j i l)))
    (he_rot : ∀ j i l idx, |(e_rot j i l).coeffs idx| ≤ (B_e : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare 1 b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun l => castPoly (e_swap i l)))
    (he_swap : ∀ i l idx, |(e_swap i l).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 *
          (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (2 ^ m * (t - 1)))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := totalSum b ℓ (fun j => collectiveAutKey (a_rot j) (rotShares j))
      (collectiveAutKey a_swap swapShares) ct
    let shares := shamirShare hkn hnq r (∑ i : Fin n, s i)
    batchEquiv hm ζ hprim
        (shamirBfvDecrypt t hcop S ctOut
          (fun i => shamirPartial n 1 ctOut (shares i) (e_sm i))) row col =
      ∑ rw : Fin 2, ∑ c : Fin (2 ^ m / 2), u rw c := by
  intro ctOut shares
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  let rs_m := ∑ j : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) m0
  let mOut := rs_m + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs_m
  let mInt : Negacyclic ℤ (2 ^ m) := ((Nat.factorial n ^ 2 : ℕ) : ℤ) • mOut
  obtain ⟨e_tot, hph_out, he_tot⟩ := collectiveTotalSum_phase_split (η := 1) hm hq s a_rot e_rot
    rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct
    ((BFV.delta q t : ℤ) • m0) v (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hv
  let vInt : Negacyclic ℤ (2 ^ m) :=
    ((Nat.factorial n ^ 2 : ℕ) : ℤ) • e_tot - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hdec_int : BFV.decrypt t 0
      ⟨0, shamirCombine S ctOut fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)⟩ =
      castPoly (q := t) mInt := by
    refine BFV.decrypt_correct_int 0 _ mInt vInt ?_ fun idx => ?_
    · rw [Ciphertext.phase, mul_zero, sub_zero,
        shamirCombine_scaled_eq 1 hkn hnq r (∑ i : Fin n, s i) S hS ctOut e_sm, hph_out, one_smul]
      have hsmul :
          (∑ j : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five)
              ((BFV.delta q t : ℤ) • m0)) +
            galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
              (∑ j : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five)
                ((BFV.delta q t : ℤ) • m0)) =
          (BFV.delta q t : ℤ) • mOut := by
        simp only [mOut, rs_m, map_zsmul, map_sum, Finset.smul_sum, smul_add]
      rw [hsmul, ← map_add, ← BGV.castPoly_smul_nat, ← map_sub, Nat.cast_one, one_smul]
      dsimp only [mInt, vInt, mOut]
      rw [smul_add, smul_comm]
      abel_nf
    · have hm_j : |mInt.coeffs idx| ≤ ((Nat.factorial n ^ 2 * (2 ^ m * (t - 1)) : ℕ) : ℤ) := by
        simpa only [mInt, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          Int.abs_natCast, Nat.cast_mul] using mul_le_mul_of_nonneg_left
          (abs_totalSumPoly_le hm (BFV.abs_plainLift_le ((batchEquiv hm ζ hprim).symm u)) idx)
          (Int.natCast_nonneg _)
      have h1 : |(((Nat.factorial n ^ 2 : ℕ) : ℤ) • e_tot).coeffs idx| ≤
          ((Nat.factorial n ^ 2 *
            (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) : ℕ) : ℤ) := by
        simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
          Nat.cast_mul] using mul_le_mul_of_nonneg_left (he_tot idx) (Int.natCast_nonneg _)
      have hv_j : |vInt.coeffs idx| ≤
          ((Nat.factorial n ^ 2 *
              (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
            S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) := by
        simpa only [vInt, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
          (abs_sub _ _).trans (add_le_add h1 (abs_sum_lagrangeInt_smul_le S e_sm hsm idx))
      have hq' : (2 : ℤ) * ((t : ℤ) * ((Nat.factorial n ^ 2 *
            (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
          S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((Nat.factorial n ^ 2 * (2 ^ m * (t - 1)) : ℕ) : ℤ)) < (q : ℤ) := by
        exact_mod_cast hdec
      nlinarith [Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
  rw [shamirBfvDecrypt, hdec_int, show castPoly (q := t) mInt =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod t) • castPoly (q := t) mOut by
        simp only [mInt, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast],
    cancel_unit_factorial_sq hcop]
  exact batchEquiv_castPoly_totalSum hm ζ hprim m0 u (BFV.castPoly_plainLift _) row col

/-- `(k + 1)`-of-`n` Shamir threshold BGV slot-sum decryption correctness: composes collective
`totalSum` (under `∑ i, s i`) with coalition-independent `shamirBgvDecrypt` over any qualifying
committee `S` (`k + 1 ≤ S.card`). -/
theorem batchEquiv_shamir_totalSum_bgvDecrypt {m t q k n b ℓ B_e B_v B_sm : ℕ}
    [Fact q.Prime] [Fact t.Prime] (hm : 1 ≤ m) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ j i, rotShares j i = collectiveAutKeyShare t b (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
      (a_rot j) (s i) (fun l => castPoly (e_rot j i l)))
    (he_rot : ∀ j i l idx, |(e_rot j i l).coeffs idx| ≤ (B_e : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : ∀ i, swapShares i = collectiveAutKeyShare t b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun l => castPoly (e_swap i l)))
    (he_swap : ∀ i l idx, |(e_swap i l).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ idx, |v.coeffs idx| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : 2 * (Nat.factorial n ^ 2 *
          (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := totalSum b ℓ (fun j => collectiveAutKey (a_rot j) (rotShares j))
      (collectiveAutKey a_swap swapShares) ct
    let shares := shamirShare hkn hnq r (∑ i : Fin n, s i)
    batchEquiv hm ζ hprim
        (shamirBgvDecrypt t hcop S ctOut
          (fun i => shamirPartial n (t : ℤ) ctOut (shares i) (e_sm i))) row col =
      ∑ rw : Fin 2, ∑ c : Fin (2 ^ m / 2), u rw c := by
  intro ctOut shares
  let rs := ∑ j : Fin (2 ^ (m - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) v
  let vOut := rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le t b ℓ B_e hq s a_rot
    e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct v hph
  have hdec' := shamirBgvDecrypt_correct hkn hnq hcop r (∑ i : Fin n, s i) S hS ctOut
    (vOut + (t : ℤ) • e_ks) (castPoly (q := t) vOut) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun idx => by
      rw [two_mul_pow_sub_one_eq hm] at he_ks
      have h1 : |vOut.coeffs idx| ≤ ((2 ^ m * B_v : ℕ) : ℤ) := abs_totalSumPoly_le hm hv idx
      have h2 := mul_le_mul_of_nonneg_left (he_ks idx) (Int.natCast_nonneg t)
      have htri := abs_add_le (vOut.coeffs idx) ((t : ℤ) * e_ks.coeffs idx)
      rw [abs_mul, Int.abs_natCast] at htri
      rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact htri.trans ((add_le_add h1 h2).trans_eq (by
        push_cast
        ring)))
    hsm hdec
  rw [hdec']
  exact batchEquiv_castPoly_totalSum hm ζ hprim v u hmu row col

/-- `(k + 1)`-of-`n` Shamir threshold CKKS slot-sum approximate decryption error bound: composes
collective `totalSumsCt` with `ckksShamirDecrypt`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded
by `1 < m →` so `m = 1` runs rotation-free with `b = ℓ = 0`; `1 ≤ m` is derived from `j`. -/
theorem shamir_ckksTotalSums_decrypt_error_le {m q k n b ℓ B_e B_sm : ℕ}
    [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : 1 < m → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : ∀ j i, rotShares j i = collectiveAutKeyShare 1 b
      (Nat.powMod 5 (2 ^ j.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ j.val))
      (a_rot j) (s i) (fun l => castPoly (e_rot j i l)))
    (he_rot : ∀ j i l idx, |(e_rot j i l).coeffs idx| ≤ (B_e : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s i) = castPoly v_in)
    (hE : ∀ j, ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ : ℂ) * z j‖ ≤ E_in)
    (hsm : ∀ i ∈ S, ∀ idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hnowrap : ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        (Δ * ‖∑ r' : Fin (2 ^ m / 2), z r'‖ +
          ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in) +
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ctOut := totalSumsCt b ℓ (fun j' => collectiveAutKey (a_rot j') (rotShares j')) ct
    let shares := shamirShare hkn hnq r (∑ i : Fin n, s i)
    ‖ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
        (fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)) j -
        ∑ r' : Fin (2 ^ m / 2), z r'‖ ≤
      (ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in +
        (2 ^ m : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ctOut shares
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    exact (Nat.not_lt_zero _ j.isLt).elim
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_collective_phase hm (Fact.out : q.Prime).pos
    hq s a_rot e_rot rotShares hrot he_rot ct v_in z hph hE
  have hres := ckks_shamir_decrypt_approx_error_le (B_e := 0) (B_sm := B_sm)
    hkn hnq (pow_ne_zero m two_ne_zero) hΔ S hS r (∑ i : Fin n, s i) ctOut v_out 0 e_sm
    (fun _ => ∑ r' : Fin (2 ^ m / 2), z r') (by simpa only [add_zero] using hph_out) hE_out
    (fun _ => by simp) hsm (fun idx => by
      have hv_bd := CKKS.abs_coeffs_int_le_of_approx hm hΔ.le v_out
        (fun _ => ∑ r' : Fin (2 ^ m / 2), z r') (fun _ => le_rfl) hE_out idx
      have h1 : |(((Nat.factorial n ^ 2 : ℤ) • v_out).coeffs idx : ℝ)| ≤
          ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
            (Δ * ‖∑ r' : Fin (2 ^ m / 2), z r'‖ +
              ckksTotalSumsErr m (m - 1) b ℓ (n * B_e) E_in) := by
        rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity), Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left (by simpa only [Int.cast_abs] using hv_bd)
          (pow_nonneg (Nat.cast_nonneg _) 2)
      have h2 : |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs idx : ℝ)| ≤
          ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) := by
        exact_mod_cast abs_sum_lagrangeInt_smul_le S e_sm hsm idx
      simp only [add_zero, Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
      linarith [abs_sub (((Nat.factorial n ^ 2 : ℤ) • v_out).coeffs idx : ℝ)
        ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs idx : ℝ)]) j
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_add] using hres

/-! ### 5. `Q`-Query Smudging Simulation on Collective Total-Sum Outputs -/

/-- Additive `n`-of-`n` `Q`-query unconditional smudging simulation on collective `totalSum`
outputs against any proper corrupt coalition `C ≠ Finset.univ` (covering BFV and CKKS at `η = 1`,
and BGV at `η = t`). Key-switching premises are guarded by `Q ≠ 0 →` so `Q = 0` runs with
`b = ℓ = 0`. -/
theorem threshold_totalSum_partialDecrypt_multi_closeTo {m q n Q b ℓ η B_ksk B_sm : ℕ}
    [NeZero q] (hm : Q ≠ 0 → 1 ≤ m) (hq : Q ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : Q ≠ 0 → ∀ r i, rotShares r i = collectiveAutKeyShare η b (5 ^ (2 ^ r.val))
      (Odd.pow odd_five) (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : Q ≠ 0 → ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_ksk : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : Q ≠ 0 → ∀ i, swapShares i = collectiveAutKeyShare η b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : Q ≠ 0 → ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_ksk : ℤ))
    (cts : Fin Q → Ciphertext (2 ^ m) q) (targets_in errs_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase (∑ i : Fin n, s i) =
      castPoly (targets_in k) + castPoly ((η : ℤ) • errs_in k))
    (he : ∀ k : Fin Q, ∀ idx, |(errs_in k).coeffs idx| ≤ (B_e k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
    let swapKey := collectiveAutKey a_swap swapShares
    let ctsOut := fun k => totalSum b ℓ rotKeys swapKey (cts k)
    let targetsOut : Fin Q → Negacyclic (ZMod q) (2 ^ m) := fun k =>
      let rs := ∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) (targets_in k)
      castPoly (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs)
    let B_out : Fin Q → ℕ := fun k =>
      2 ^ m * B_e k + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_ksk))
    CloseTo (multiAdditiveReal (η : ℤ) B_sm (∑ i : Fin n, s i) ctsOut C)
      (multiAdditiveSim (η : ℤ) B_sm ctsOut targetsOut C hC)
      (∑ k : Fin Q,
        ((((2 ^ m * B_out k : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0))) := by
  intro rotKeys swapKey ctsOut targetsOut B_out
  choose e_out he_ph he_bd using fun k : Fin Q =>
    have hQ : Q ≠ 0 := Nat.ne_of_gt ((Nat.zero_le k.val).trans_lt k.isLt)
    collectiveTotalSum_phase_split (hm hQ) (hq hQ) s a_rot e_rot rotShares (hrot hQ) (he_rot hQ)
      a_swap e_swap swapShares (hswap hQ) (he_swap hQ) (cts k) (targets_in k) (errs_in k)
      (hphase k) (he k)
  intro event
  refine (partialDecrypt_multi_closeTo (B_sm := B_sm) (η : ℤ) (∑ i : Fin n, s i) ctsOut targetsOut
    e_out B_out he_ph he_bd C hC event).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div]
  push_cast
  rfl

/-- `(k + 1)`-of-`n` Shamir `Q`-query unconditional smudging simulation on collective `totalSum`
outputs against any unauthorized coalition `C ⊆ L` (`L.card = k`) and qualifying committee `S`
(covering BFV and CKKS at `η = 1`, and BGV at `η = t`). Key-switching premises are guarded by
`Q ≠ 0 →` so `Q = 0` runs with `b = ℓ = 0`. -/
theorem shamir_totalSum_multiShamir_closeTo {m q k n Q b ℓ η B_ksk B_sm : ℕ}
    [Fact q.Prime] (hm : Q ≠ 0 → 1 ≤ m) (hkn : k < n) (hnq : n < q) (hq : Q ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_rot : Fin (m - 1) → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (rotShares : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hrot : Q ≠ 0 → ∀ r i, rotShares r i = collectiveAutKeyShare η b (5 ^ (2 ^ r.val))
      (Odd.pow odd_five) (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
    (he_rot : Q ≠ 0 → ∀ r i j idx, |(e_rot r i j).coeffs idx| ≤ (B_ksk : ℤ))
    (a_swap : Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (swapShares : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (hswap : Q ≠ 0 → ∀ i, swapShares i = collectiveAutKeyShare η b (2 * 2 ^ m - 1)
      (odd_two_mul_two_pow_sub_one m) a_swap (s i) (fun j => castPoly (e_swap i j)))
    (he_swap : Q ≠ 0 → ∀ i j idx, |(e_swap i j).coeffs idx| ≤ (B_ksk : ℤ))
    (cts : Fin Q → Ciphertext (2 ^ m) q) (targets_in errs_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_e : Fin Q → ℕ) (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ∀ k' : Fin Q, (cts k').phase (∑ i : Fin n, s i) =
      castPoly (targets_in k') + castPoly ((η : ℤ) • errs_in k'))
    (he : ∀ k' : Fin Q, ∀ idx, |(errs_in k').coeffs idx| ≤ (B_e k' : ℤ)) :
    let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
    let swapKey := collectiveAutKey a_swap swapShares
    let ctsOut := fun k' => totalSum b ℓ rotKeys swapKey (cts k')
    let targetsOut : Fin Q → Negacyclic (ZMod q) (2 ^ m) := fun k' =>
      let rs := ∑ r : Fin (2 ^ (m - 1)),
        galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) (targets_in k')
      castPoly (rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) rs)
    let B_out : Fin Q → ℕ := fun k' =>
      2 ^ m * B_e k' + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_ksk))
    CloseTo (multiShamirReal hkn hnq (η : ℤ) B_sm (∑ i : Fin n, s i) ctsOut S C)
      (multiShamirSim hkn hnq (η : ℤ) B_sm ctsOut targetsOut S C L hCL)
      (∑ k' : Fin Q,
        ((((S \ C).card * 2 ^ m * Nat.factorial n ^ 2 * B_out k' : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) := by
  intro rotKeys swapKey ctsOut targetsOut B_out
  choose e_out he_ph he_bd using fun k' : Fin Q =>
    have hQ : Q ≠ 0 := Nat.ne_of_gt ((Nat.zero_le k'.val).trans_lt k'.isLt)
    collectiveTotalSum_phase_split (hm hQ) (hq hQ) s a_rot e_rot rotShares (hrot hQ) (he_rot hQ)
      a_swap e_swap swapShares (hswap hQ) (he_swap hQ) (cts k') (targets_in k') (errs_in k')
      (hphase k') (he k')
  exact multiShamir_closeTo hkn hnq (η : ℤ) B_sm (∑ i : Fin n, s i) ctsOut targetsOut e_out B_out
    S C L hCL hL he_ph he_bd

/-! ### 6. Independent Concrete Witnesses -/

private theorem wit_prime_q : Nat.Prime 595591169 := by
  refine Cslib.Pratt.prime_of_certifies (cert :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨7, 3, [2, 3]⟩, ⟨71, 7, [2, 5, 7]⟩,
     ⟨595591169, 3, [71, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩])
    ?_
  decide +kernel

private theorem wit_isPrimitiveRoot_three_seventeen :
    IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) := by
  refine IsPrimitiveRoot.iff_orderOf.mpr <|
    (orderOf_eq_iff (by decide : 0 < 2 * 2 ^ 3)).mpr ⟨by decide, fun k hk1 hk2 => ?_⟩
  have hk_lt : k < 16 := by omega
  interval_cases k <;> decide

private theorem wit_ckks_embed_one {m : ℕ} {Δ : ℝ} (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) 1 j - (Δ : ℂ) * 0‖ ≤ (2 ^ m : ℝ) := by
  simpa only [mul_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat, mul_one] using
    CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) 1 (B := 1)
      (fun idx => by exact_mod_cast Negacyclic.abs_one_coeffs_le idx) j

-- W1a: Additive `n = 2` (`s 0 ≠ s 1`, `m = 3, d = 8, t = 17, ζ = 3, q = 17 * 2 ^ 16, b = 4,
-- ℓ = 6`), nonzero secrets, masks, errors, and plaintexts, jointly instantiating additive BFV,
-- BGV, CKKS (`Δ = 2 ^ 16`, error `< 1`), and `Q = 1` `CloseTo` simulation (`< 1`).
private example :
    ∃ (ht : Fact (Nat.Prime 17)) (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
      let _ := ht
      let q := 17 * 2 ^ 16
      let s : Fin 2 → Negacyclic (ZMod q) 8 := ![1, 2]
      let a_rot : Fin 2 → Fin 6 → Negacyclic (ZMod q) 8 := fun _ _ => 3
      let e_rot : Fin 2 → Fin 2 → Fin 6 → Negacyclic ℤ 8 := fun _ _ _ => 1
      let rotShares : Fin 2 → Fin 2 → KeySwitchKey 8 q 6 := fun r i =>
        collectiveAutKeyShare 1 4 (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (a_rot r) (s i)
          (fun j => castPoly (e_rot r i j))
      let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
      let rotKeysBgv := fun r : Fin 2 => collectiveAutKey (a_rot r)
        (fun i => collectiveAutKeyShare 17 4 (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (a_rot r) (s i)
          (fun j => castPoly (e_rot r i j)))
      let rotKeysCkks := fun r : Fin 2 => collectiveAutKey (a_rot r)
        (fun i => collectiveAutKeyShare 1 4 (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
      let a_swap : Fin 6 → Negacyclic (ZMod q) 8 := fun _ => 5
      let e_swap : Fin 2 → Fin 6 → Negacyclic ℤ 8 := fun _ _ => 1
      let swapShares : Fin 2 → KeySwitchKey 8 q 6 := fun i =>
        collectiveAutKeyShare 1 4 (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) a_swap (s i)
          (fun j => castPoly (e_swap i j))
      let swapKey := collectiveAutKey a_swap swapShares
      let swapKeyBgv := collectiveAutKey a_swap
        (fun i => collectiveAutKeyShare 17 4 (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) a_swap
          (s i) (fun j => castPoly (e_swap i j)))
      let u : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 1
      let mEnc := BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm u)
      let ctBfv : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly ((BFV.delta q 17 : ℤ) • mEnc + 1)⟩
      let ctBgv : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly mEnc⟩
      let ctCkks : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly (1 : Negacyclic ℤ 8)⟩
      let e_sm : Fin 2 → Negacyclic ℤ 8 := fun _ => 1
      let ctsOut : Fin 1 → Ciphertext 8 q := fun _ => totalSum (m := 3) 4 6 rotKeys swapKey ctBfv
      let rs := ∑ r : Fin (2 ^ (3 - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five)
        ((BFV.delta q 17 : ℤ) • mEnc)
      let targetsOut : Fin 1 → Negacyclic (ZMod q) 8 := fun _ =>
        castPoly (rs + galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) rs)
      let ε : ℝ≥0 := ((8 * (8 * 1 + 7 * (6 * 8 * 15 * 2)) : ℕ) : ℝ≥0) / (2 * 100000 + 1)
      s 0 ≠ s 1 ∧
        batchEquiv (m := 3) (by decide) 3 hprim
          (bfvDecrypt 17 Finset.univ (totalSum 4 6 rotKeys swapKey ctBfv)
            fun i => bfvPartial (totalSum 4 6 rotKeys swapKey ctBfv) (s i) (e_sm i))
          0 ⟨0, by decide⟩ = 8 ∧
        batchEquiv (m := 3) (by decide) 3 hprim
          (bgvDecrypt 17 Finset.univ (totalSum 4 6 rotKeysBgv swapKeyBgv ctBgv)
            fun i => bgvPartial 17 (totalSum 4 6 rotKeysBgv swapKeyBgv ctBgv) (s i) (e_sm i))
          0 ⟨0, by decide⟩ = 8 ∧
        (‖ckksDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 16 : ℝ) Finset.univ
            (totalSumsCt 4 6 rotKeysCkks ctCkks)
            (fun i => partialScaled 1 (totalSumsCt 4 6 rotKeysCkks ctCkks) (s i) (e_sm i))
            ⟨0, by decide⟩ - 0‖ ≤ (ckksTotalSumsErr 3 2 4 6 2 8 + 8 * 2) / (2 ^ 16 : ℝ) ∧
          (ckksTotalSumsErr 3 2 4 6 2 8 + 8 * 2) / (2 ^ 16 : ℝ) < 1) ∧
        (CloseTo (multiAdditiveReal 1 100000 (∑ i, s i) ctsOut ({0} : Finset (Fin 2)))
          (multiAdditiveSim 1 100000 ctsOut targetsOut ({0} : Finset (Fin 2)) (by decide))
          ε ∧ ε < 1) := by
  have ht : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hprim := wit_isPrimitiveRoot_three_seventeen
  refine ⟨ht, hprim, fun h => ?_, ?_, ?_, ⟨?_, by norm_num [ckksTotalSumsErr]⟩, ?_, by norm_num⟩
  · have hc := congrArg (fun p => (p.coeffs ⟨0, by decide⟩).val) h
    have h2 : (2 : Negacyclic (ZMod (17 * 2 ^ 16)) 8) = 1 + 1 := one_add_one_eq_two.symm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, Negacyclic.coeffs_add,
      Pi.add_apply, Negacyclic.coeffs_one, ↓reduceIte] at hc
    exact absurd hc (by decide)
  · have hok := batchEquiv_threshold_totalSum_bfvDecrypt (m := 3) (t := 17) (q := 17 * 2 ^ 16)
      (n := 2) (b := 4) (ℓ := 6) (B_e := 1) (B_v := 1) (B_sm := 1) (by decide) 3 hprim (by norm_num)
      ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 16)) 8) i +
        castPoly ((BFV.delta (17 * 2 ^ 16) 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩
      (fun _ _ => 1) 1 (fun _ => 1) (add_sub_cancel_left _ _) Negacyclic.abs_one_coeffs_le
      (fun _ => Negacyclic.abs_one_coeffs_le) (by norm_num) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := batchEquiv_threshold_totalSum_bgvDecrypt (m := 3) (t := 17) (q := 17 * 2 ^ 16)
      (n := 2) (b := 4) (ℓ := 6) (B_e := 1) (B_v := 17) (B_sm := 1) (by decide) 3 hprim
      (by norm_num) ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 16)) 8) i +
        castPoly (BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))⟩
      _ (fun _ _ => 1) (fun _ => 1) (add_sub_cancel_left _ _) (BFV.castPoly_plainLift _)
      (fun idx => (BFV.abs_plainLift_le _ idx).trans (by norm_num))
      (fun _ => Negacyclic.abs_one_coeffs_le) (by norm_num) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := threshold_ckksTotalSums_decrypt_error_le (m := 3) (q := 17 * 2 ^ 16) (n := 2)
      (b := 4) (ℓ := 6) (B_e := 1) (B_sm := 1) (Δ := (2 ^ 16 : ℝ)) (E_in := 8) (by norm_num)
      (fun _ => by norm_num) ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 16)) 8) i +
        castPoly (1 : Negacyclic ℤ 8)⟩ 1 (fun _ => 0) (fun _ => 1) (add_sub_cancel_left _ _)
      (fun j => by
        simpa only [show ((2 : ℝ) ^ 3) = 8 by norm_num] using
          wit_ckks_embed_one (m := 3) (Δ := (2 ^ 16 : ℝ)) j)
      (fun _ => Negacyclic.abs_one_coeffs_le) (by norm_num [ckksTotalSumsErr]) ⟨0, by decide⟩
    convert hok using 1
    · simp only [Finset.sum_const_zero]
    · norm_num [ckksTotalSumsErr]
  · convert threshold_totalSum_partialDecrypt_multi_closeTo
      (m := 3) (q := 17 * 2 ^ 16) (n := 2) (Q := 1) (b := 4) (ℓ := 6) (η := 1) (B_ksk := 1)
      (B_sm := 100000) (fun _ => by decide) (fun _ => by norm_num) ![1, 2] (fun _ _ => 3)
      (fun _ _ _ => 1) _ (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 16)) 8) i +
        castPoly ((BFV.delta (17 * 2 ^ 16) 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩)
      (fun _ => (BFV.delta (17 * 2 ^ 16) 17 : ℤ) •
        BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))
      (fun _ => 1) (fun _ => 1)
      (fun _ => by
        dsimp only [Ciphertext.phase]
        rw [add_sub_cancel_left, map_add, Nat.cast_one, one_smul])
      (fun _ _ => Negacyclic.abs_one_coeffs_le _) {0} (by decide) using 1
    norm_num [Fin.sum_univ_one]

-- W1b: Shamir `2`-of-`3` (`k = 1, n = 3`, prime `q = 595591169`, `m = 3, d = 8, t = 17, ζ = 3`,
-- `b = 8, ℓ = 4`, committee `S = {1, 2}`, corrupt `C = L = {0}`), nonzero secrets, masks, errors,
-- and plaintexts, instantiating Shamir BFV, BGV, CKKS (`Δ = 2 ^ 20`, error `< 1`), and `Q = 1`
-- `CloseTo` simulation (`< 1`).
private example :
    ∃ (hq : Fact (Nat.Prime 595591169)) (ht : Fact (Nat.Prime 17))
      (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
      let _ := hq
      let _ := ht
      let q := 595591169
      let hkn : 1 < 3 := by decide
      let hnq : 3 < q := by norm_num [q]
      let hcop : Nat.Coprime (Nat.factorial 3) 17 := by decide
      let S : Finset (Fin 3) := {1, 2}
      let s : Fin 3 → Negacyclic (ZMod q) 8 := ![1, 2, 0]
      let r : Fin 8 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 1
      let shares := shamirShare hkn hnq r (∑ i, s i)
      let rotKeys := fun j : Fin 2 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 1 8 (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
          (fun _ => 3) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 8)))
      let rotKeysBgv := fun j : Fin 2 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 17 8 (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
          (fun _ => 3) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 8)))
      let swapKey := collectiveAutKey (fun _ => 5)
        (fun i => collectiveAutKeyShare 1 8 (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3)
          (fun _ => 5) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 8)))
      let swapKeyBgv := collectiveAutKey (fun _ => 5)
        (fun i => collectiveAutKeyShare 17 8 (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3)
          (fun _ => 5) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 8)))
      let u : Fin 2 → Fin 4 → ZMod 17 := fun _ _ => 1
      let mEnc := BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm u)
      let ctBfv : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly ((BFV.delta q 17 : ℤ) • mEnc + 1)⟩
      let ctBgv : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly mEnc⟩
      let ctCkks : Ciphertext 8 q := ⟨7, 7 * ∑ i, s i + castPoly (1 : Negacyclic ℤ 8)⟩
      let ctOut := totalSum 8 4 rotKeys swapKey ctBfv
      let ctOutBgv := totalSum 8 4 rotKeysBgv swapKeyBgv ctBgv
      let ckksOut := totalSumsCt 8 4 (fun j : Fin 2 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 1 8 (Nat.powMod 5 (2 ^ j.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ j.val)) (fun _ => 3) (s i)
          (fun _ => castPoly (1 : Negacyclic ℤ 8)))) ctCkks
      let rs := ∑ j : Fin (2 ^ (3 - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five)
        ((BFV.delta q 17 : ℤ) • mEnc)
      let targetsOut : Fin 1 → Negacyclic (ZMod q) 8 := fun _ =>
        castPoly (rs + galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) rs)
      let ε : ℝ≥0 := ((2 * 8 * Nat.factorial 3 ^ 2 * (8 * 1 + 7 * (4 * 8 * 255 * 3)) : ℕ) : ℝ≥0) /
        (2 * 100000000 + 1)
      batchEquiv (m := 3) (by decide) 3 hprim
          (shamirBfvDecrypt 17 hcop S ctOut fun i => shamirPartial 3 1 ctOut (shares i) 1)
          0 ⟨0, by decide⟩ = 8 ∧
        batchEquiv (m := 3) (by decide) 3 hprim
          (shamirBgvDecrypt 17 hcop S ctOutBgv
            fun i => shamirPartial 3 17 ctOutBgv (shares i) 1) 0 ⟨0, by decide⟩ = 8 ∧
        (‖ckksShamirDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 20 : ℝ) S ckksOut
            (fun i => shamirPartial 3 1 ckksOut (shares i) 1) ⟨0, by decide⟩ - 0‖ ≤
          (ckksTotalSumsErr 3 2 8 4 3 8 + 8 * (2 * 1)) / (2 ^ 20 : ℝ) ∧
          (ckksTotalSumsErr 3 2 8 4 3 8 + 8 * (2 * 1)) / (2 ^ 20 : ℝ) < 1) ∧
        (CloseTo (multiShamirReal hkn hnq 1 100000000 (∑ i, s i) (fun _ => ctOut) S {0})
          (multiShamirSim hkn hnq 1 100000000 (fun _ => ctOut) targetsOut S {0} {0}
            (Finset.Subset.refl _)) ε ∧ ε < 1) := by
  have hq : Fact (Nat.Prime 595591169) := ⟨wit_prime_q⟩
  have ht : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hprim := wit_isPrimitiveRoot_three_seventeen
  refine ⟨hq, ht, hprim, ?_, ?_, ⟨?_, by norm_num [ckksTotalSumsErr]⟩, ?_,
    by norm_num [Nat.factorial]⟩
  · have hok := batchEquiv_shamir_totalSum_bfvDecrypt (m := 3) (t := 17) (q := 595591169) (k := 1)
      (n := 3) (b := 8) (ℓ := 4) (B_e := 1) (B_v := 1) (B_sm := 1) (by decide) (by decide)
      (by norm_num) (by decide) 3 hprim (by norm_num) ![1, 2, 0] (fun _ _ => 1) {1, 2} (by decide)
      (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 8) i +
        castPoly ((BFV.delta 595591169 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩
      (fun _ _ => 1) 1 (fun _ => 1) (add_sub_cancel_left _ _)
      Negacyclic.abs_one_coeffs_le (fun _ _ => Negacyclic.abs_one_coeffs_le)
      (by norm_num [Nat.factorial]) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := batchEquiv_shamir_totalSum_bgvDecrypt (m := 3) (t := 17) (q := 595591169) (k := 1)
      (n := 3) (b := 8) (ℓ := 4) (B_e := 1) (B_v := 17) (B_sm := 1) (by decide) (by decide)
      (by norm_num) (by decide) 3 hprim (by norm_num) ![1, 2, 0] (fun _ _ => 1) {1, 2} (by decide)
      (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 8) i +
        castPoly (BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))⟩
      _ (fun _ _ => 1) (fun _ => 1) (add_sub_cancel_left _ _)
      (BFV.castPoly_plainLift _) (fun idx => (BFV.abs_plainLift_le _ idx).trans (by norm_num))
      (fun _ _ => Negacyclic.abs_one_coeffs_le) (by norm_num [Nat.factorial]) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := shamir_ckksTotalSums_decrypt_error_le (m := 3) (q := 595591169) (k := 1) (n := 3)
      (b := 8) (ℓ := 4) (B_e := 1) (B_sm := 1) (Δ := (2 ^ 20 : ℝ)) (E_in := 8)
      (by decide) (by norm_num) (by norm_num) (fun _ => by norm_num) ![1, 2, 0] (fun _ _ => 1)
      {1, 2} (by decide) (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 8) i +
        castPoly (1 : Negacyclic ℤ 8)⟩ 1 (fun _ => 0) (fun _ => 1) (add_sub_cancel_left _ _)
      (fun j => by simpa only [show ((2 : ℝ) ^ 3) = 8 by norm_num] using wit_ckks_embed_one j)
      (fun _ _ => Negacyclic.abs_one_coeffs_le) (by norm_num [ckksTotalSumsErr, Nat.factorial])
      ⟨0, by decide⟩
    rw [show (0 : ℂ) = ∑ _ : Fin (2 ^ 3 / 2), (0 : ℂ) by simp only [Finset.sum_const_zero]]
    refine hok.trans_eq ?_
    norm_num [ckksTotalSumsErr, show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
  · convert shamir_totalSum_multiShamir_closeTo (m := 3) (q := 595591169) (k := 1) (n := 3) (Q := 1)
      (b := 8) (ℓ := 4) (η := 1) (B_ksk := 1) (B_sm := 100000000) (fun _ => by decide)
      (by decide) (by norm_num) (fun _ => by norm_num) ![1, 2, 0] (fun _ _ => 3) (fun _ _ _ => 1)
      _ (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5)
      (fun _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 8) i +
        castPoly ((BFV.delta 595591169 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩)
      (fun _ => (BFV.delta 595591169 17 : ℤ) •
        BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))
      (fun _ => 1) (fun _ => 1) {1, 2} {0} {0} (Finset.Subset.refl _) (by decide)
      (fun _ => by
        dsimp only [Ciphertext.phase]
        rw [add_sub_cancel_left, map_add, Nat.cast_one, one_smul])
      (fun _ _ => Negacyclic.abs_one_coeffs_le _) using 1
    rw [Fin.sum_univ_one, show (({1, 2} : Finset (Fin 3)) \ {0}).card = 2 by decide]
    norm_num [Nat.factorial]

-- W2: Boundaries (`m = 1` rotation-free CKKS at `b = ℓ = 0`, `q = 100`, `Q = 0` exact distance
-- `0` retaining error bounds).
private example :
    let s : Fin 2 → Negacyclic (ZMod 100) 2 := ![1, 2]
    let ckksOut := totalSumsCt 0 0
      (fun j : Fin 0 => collectiveAutKey Fin.elim0 fun i =>
        collectiveAutKeyShare 1 0 (Nat.powMod 5 (2 ^ j.val) 4) (odd_powMod_five 1 (2 ^ j.val))
          Fin.elim0 (s i) Fin.elim0) ⟨7, 7 * ∑ i, s i + castPoly (1 : Negacyclic ℤ 2)⟩
    ‖ckksDecrypt (pow_ne_zero 1 two_ne_zero) (10 : ℝ) Finset.univ ckksOut
        (fun i => partialScaled 1 ckksOut (s i) 1) ⟨0, by decide⟩ - 0‖ ≤
          (2 + 2 * (2 * 1)) / (10 : ℝ) ∧
      CloseTo
        (multiAdditiveReal (d := 2) (q := 100) (n := 2) (Q := 0) 1 0 (∑ i, s i) Fin.elim0 {0})
        (multiAdditiveSim (d := 2) (q := 100) (n := 2) (Q := 0) 1 0 Fin.elim0 Fin.elim0 {0}
          (by decide))
        0 := by
  refine ⟨?_, ?_⟩
  · have hok := threshold_ckksTotalSums_decrypt_error_le (m := 1) (q := 100) (n := 2) (b := 0)
      (ℓ := 0) (B_e := 5) (B_sm := 1) (Δ := (10 : ℝ)) (E_in := 2) (by norm_num)
      (fun h => absurd h (by decide)) ![1, 2] (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod 100) 2) i +
        castPoly (1 : Negacyclic ℤ 2)⟩ 1 (fun _ => 0)
      (fun _ => 1) (add_sub_cancel_left _ _)
      (fun j => by simpa only [pow_one] using wit_ckks_embed_one (m := 1) (Δ := (10 : ℝ)) j)
      (fun _ => Negacyclic.abs_one_coeffs_le) (by norm_num [ckksTotalSumsErr]) ⟨0, by decide⟩
    convert hok using 1
    · simp only [Finset.sum_const_zero]
      rw [show (fun j : Fin 0 => collectiveAutKey Fin.elim0 fun i =>
        collectiveAutKeyShare 1 0 (Nat.powMod 5 (2 ^ j.val) 4) (odd_powMod_five 1 (2 ^ j.val))
          Fin.elim0 ((![1, 2] : Fin 2 → Negacyclic (ZMod 100) 2) i) Fin.elim0) =
        fun r : Fin 0 => collectiveAutKey r.elim0 r.elim0 from funext fun j => j.elim0]
    · simp only [ckksTotalSumsErr]
      norm_num
  · have hok := threshold_totalSum_partialDecrypt_multi_closeTo (m := 1) (q := 100) (n := 2)
      (Q := 0) (b := 0) (ℓ := 0) (η := 1) (B_ksk := 0) (B_sm := 0) (fun h => absurd rfl h)
      (fun h => absurd rfl h) ![1, 2] (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) Fin.elim0 (fun _ => Fin.elim0)
      (fun i => collectiveAutKeyShare 1 0 (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1)
        Fin.elim0 ((![1, 2] : Fin 2 → Negacyclic (ZMod 100) 2) i) Fin.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun k => k.elim0) (fun k => k.elim0) {0} (by decide)
    convert hok using 1
    · exact congrArg (fun f => multiAdditiveReal 1 0 _ f {0}) (funext fun k => k.elim0)
    · exact (congrArg (fun f => multiAdditiveSim 1 0 f _ {0} _) (funext fun k => k.elim0)).trans
        (congrArg (fun g => multiAdditiveSim 1 0 _ g {0} _) (funext fun k => k.elim0))
    · simp

-- W3: Closed negative `n = 2, C = Finset.univ` witness running real `SlotBatching.totalSum` and
-- `collectiveAutKey` (`m = 1, d = 2, q = 257, b = 1, ℓ = 9, B_in = 1, B_ksk = 1, B_sm = 100`):
-- verifies all non-`hC` premises, admitted `CloseTo` RHS `76 / 201 < 1`, and exact
-- `Game.advantage = 1` distinguishing `s₀` from `s₁`.
private example :
    let q := 257
    let s₀ : Fin 2 → Negacyclic (ZMod q) 2 := ![Negacyclic.ofCoeffs ![1, 0], 0]
    let s₁ : Fin 2 → Negacyclic (ZMod q) 2 := ![0, 0]
    let a_swap : Fin 9 → Negacyclic (ZMod q) 2 := fun _ => 3
    let swapShares : Fin 2 → KeySwitchKey 2 q 9 := fun i =>
      collectiveAutKeyShare 1 1 (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1) a_swap (s₀ i)
        (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let ct : Ciphertext 2 q := ⟨1, ∑ i, s₀ i + castPoly (1 : Negacyclic ℤ 2)⟩
    let ctOut := totalSum (m := 1) 1 9 (fun j => j.elim0) (collectiveAutKey a_swap swapShares) ct
    let D : MultiAdditiveView 2 q 1 (Finset.univ : Finset (Fin 2)) → Bool :=
      fun v => decide (∑ i : (Finset.univ : Finset (Fin 2)), v.1 i = ∑ i, s₀ i)
    let B_out := 2 ^ 1 * 1 + (2 ^ 1 - 1) * (9 * 2 ^ 1 * (2 ^ 1 - 1) * (2 * 1))
    q ≤ 2 ^ (9 * 1) ∧
      ct.phase (∑ i, s₀ i) = castPoly (0 : Negacyclic ℤ 2) +
        castPoly ((1 : ℤ) • (1 : Negacyclic ℤ 2)) ∧
      (∀ idx, |(1 : Negacyclic ℤ 2).coeffs idx| ≤ (1 : ℤ)) ∧
      (((2 ^ 1 * B_out : ℕ) : ℝ≥0) / (2 * 100 + 1) : ℝ≥0) < 1 ∧
      Game.advantage
        ((multiAdditiveReal 1 100 (∑ i, s₀ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D)
        ((multiAdditiveReal 1 100 (∑ i, s₁ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D) = 1 := by
  intro q s₀ s₁ a_swap swapShares ct ctOut D B_out
  have hne : ∑ i : Fin 2, s₁ i ≠ ∑ i : Fin 2, s₀ i := by decide
  have hmap (s : Fin 2 → Negacyclic (ZMod q) 2) :
      (multiAdditiveReal 1 100 (∑ i, s i) (fun _ : Fin 1 => ctOut) Finset.univ).map D =
        PMF.pure (decide (∑ i : Fin 2, s i = ∑ i : Fin 2, s₀ i)) := by
    rw [multiAdditiveReal,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase (0 : Fin 2) (∑ i, s i),
      PMF.bind_map, PMF.map_bind]
    refine (congrArg _ (funext fun rest => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    refine (congrArg (fun f => PMF.map f _) (funext fun _ => ?_)).trans (PMF.map_const _ _)
    have hsum : ∑ i : (Finset.univ : Finset (Fin 2)),
        ProbComp.completeSharesErase (0 : Fin 2) (∑ i, s i) rest i.val = ∑ i : Fin 2, s i := by
      rw [Finset.sum_coe_sort Finset.univ,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 2))]
      simp only [ProbComp.completeSharesErase, ↓reduceDIte]
      have hr : ∑ x ∈ Finset.univ.erase (0 : Fin 2),
          (if hx : x = 0 then ∑ i, s i - ∑ k : ↥(Finset.univ.erase (0 : Fin 2)), rest k
            else rest ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩) =
          ∑ k : ↥(Finset.univ.erase (0 : Fin 2)), rest k := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : Fin 2))]
        exact Finset.sum_congr rfl fun ⟨x, hx⟩ _ => by simp [(Finset.mem_erase.mp hx).1]
      rw [hr]
      abel
    simp only [Function.comp_apply, Function.const_apply, D, hsum]
  refine ⟨by norm_num [q], by simp [ct, Ciphertext.phase],
    Negacyclic.abs_one_coeffs_le, by norm_num [B_out], ?_⟩
  rw [hmap s₀, hmap s₁, decide_eq_true rfl, decide_eq_false hne]
  exact Game.advantage_pure_of_ne (by decide)

end Cslib.Crypto.RLWE.ThresholdFHE
