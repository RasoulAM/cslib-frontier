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
import Mathlib.Tactic.Positivity

/-!
# Collective-Key Packed Rotate-and-Sum Aggregations for Threshold RLWE FHE

Composes 1-round collective Galois automorphism key generation (`ThresholdFHE.collectiveAutKey`)
with packed rotate-and-sum aggregations (`SlotBatching.totalSum` and `RLWE.totalSumsCt`), additive
`n`-of-`n` and `(k + 1)`-of-`n` Shamir 1-round threshold decryption, and unconditional `Q`-query
smudging simulation on `SlotBatching.totalSum` outputs (BFV at `η = 1`, BGV at `η = t`, and for
CKKS only the conjugate-added `rs + τ_{2 * 2 ^ m - 1}(rs)` output rather than `RLWE.totalSumsCt`):

1. **Collective-key rotate-and-sum phase and noise (`collectiveTotalSum_phase_and_noise_le`)**:
   aggregates power-of-two rotation keys (`5 ^ (2 ^ r)`) and the row-swap conjugation key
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
   proves unconditional `CloseTo` simulation bounds on partial-decryption transcripts of `Q`
   collective `SlotBatching.totalSum` outputs against any proper additive coalition
   `C ≠ Finset.univ` or bounded Shamir coalition `C ⊆ L` (`L.card = k`) and any participating set
   `S : Finset (Fin n)`, for any noise scale `η : ℕ` (covering BFV at `η = 1`, BGV at `η = t`,
   and for CKKS only the conjugate-added `rs + τ_{2 * 2 ^ m - 1}(rs) = 2 Re(∑ z)` output, not
   `RLWE.totalSumsCt`).

## Scope

* Reuses `ThresholdFHE.collectiveAutKey`, `SlotBatching.totalSum`, `RLWE.totalSumsCt`,
  `ThresholdFHE.{bfvDecrypt,bgvDecrypt,ckksDecrypt}`,
  `ThresholdFHE.{shamirBfvDecrypt,shamirBgvDecrypt,ckksShamirDecrypt}`,
  `ThresholdFHE.partialDecrypt_multi_closeTo`, and `ThresholdFHE.multiShamir_closeTo` directly.
* Passive (honest-but-curious) model with fixed corrupt coalition `C`. The `n`-of-`n` additive
  theorems evaluate `totalSum` / `totalSumsCt` at the summed secret `∑ i : Fin n, s i` with
  per-party key-generation noise bounded by `B_e` (total `n * B_e`). Modulus coverage
  `q ≤ 2 ^ (ℓ * b)` (and `0 < q` on `collectiveTotalSum_phase_and_noise_le`) is guarded by
  `n ≠ 0 →` on the additive theorems (at `n = 0`, collective key bodies vanish), and by `1 < m →`
  on both CKKS theorems so `m = 1` runs rotation-free with `b = ℓ = 0`.
* Shamir theorems additionally require prime `q`, `k < n < q`, and (for BFV/BGV)
  `Nat.Coprime (Nat.factorial n) t`. All three Shamir decryption theorems build `collectiveAutKey`
  from `n`-of-`n` additive shares `s` while decrypting under a separate
  `shamirShare hkn hnq r (∑ i, s i)`; no additive-to-Shamir conversion or Shamir-share
  `collectiveAutKey` is modeled.
* `partialDecrypt_multi_closeTo` and `multiShamir_closeTo` simulate partial-decryption transcripts
  of `SlotBatching.totalSum` outputs (corrupt shares on `C` paired with individual honest partial
  decryptions on `Finset.univ \ C` or `S \ C`) via `noncomputable` ideal `PMF`s with no PPT
  witness. Both `multiAdditiveReal` and `multiShamirReal` draw fresh uniform additive or Shamir
  sharings of `∑ i, s i` independent of the fixed key-generation shares `s` (and of `rotShares`
  and `swapShares`), `targetsOut` is the unreduced integer-lifted
  `castPoly (rs + τ_{2 * 2 ^ m - 1}(rs))` (not reduced modulo `t` for arbitrary `targets_in`), and
  the `CloseTo` bounds are sums of coerced `ℝ≥0` terms in `ℝ≥0∞`. Distributed key generation
  transcripts, active/malicious security, adaptive corruptions, and runtime certificates are out
  of scope.

No `CslibFrontierResults/` entry is claimed.

## Main results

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

private theorem collectiveAutKey_phase_zero {d q ℓ : ℕ} (b k : ℕ) (hk : Odd k)
    (a : Fin ℓ → Negacyclic (ZMod q) d) (shares : Fin 0 → KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) :
    (automorphKeySwitch b ℓ k hk (collectiveAutKey a shares) ct).phase 0 =
      galoisAutomorph k hk (ct.phase 0) := by
  simp [automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.phase, collectiveAutKey,
    Ciphertext.mapAut]

private theorem totalSumsCt_phase_zero {m q : ℕ} (b ℓ : ℕ) (ct : Ciphertext (2 ^ m) q)
    (v : Negacyclic ℤ (2 ^ m)) (hph : ct.phase 0 = castPoly v) :
    ∀ (k : ℕ) (rk : Fin k → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
      (rs : Fin k → Fin 0 → KeySwitchKey (2 ^ m) q ℓ),
      (totalSumsCt b ℓ (fun r => collectiveAutKey (rk r) (rs r)) ct).phase 0 =
        castPoly (totalSumsPoly m k v) := by
  intro k
  induction k with
  | zero =>
      intro _ _
      exact hph
  | succ k ih =>
      intro rk rs
      rw [totalSumsCt, materializeCiphertext_eq, Ciphertext.phase_add,
        rotStep_of_ne_zero b ℓ (Nat.two_pow_pos k).ne', collectiveAutKey_phase_zero,
        ih (fun r => rk r.castSucc) (fun r => rs r.castSucc)]
      simp only [totalSumsPoly, map_add, mapPoly_galoisAutomorph, galoisAutomorph_powMod_five]

private theorem foldl_eq_totalSumsCt {m q : ℕ} (b ℓ : ℕ) :
    ∀ (k : ℕ) (rk : Fin k → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q),
      Fin.foldl k (fun acc r => acc + automorphKeySwitch b ℓ (5 ^ (2 ^ r.val))
        (Odd.pow odd_five) (rk r) acc) ct = totalSumsCt b ℓ rk ct
  | 0, _, _ => rfl
  | k + 1, rk, ct => by
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [foldl_eq_totalSumsCt b ℓ k (fun r => rk r.castSucc) ct,
        totalSumsCt, materializeCiphertext_eq, rotStep_of_ne_zero b ℓ (Nat.two_pow_pos k).ne']

private theorem ckksTotalSums_collective_phase {m q n b ℓ B_e : ℕ} {Δ E_in : ℝ}
    (hm : 1 ≤ m) (hq_pos : 0 < q) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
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
  by_cases hn : n = 0
  · subst hn
    have hph0 := totalSumsCt_phase_zero b ℓ ct v_in (by simpa using hph) (m - 1) a_rot rotShares
    refine ⟨totalSumsPoly m (m - 1) v_in, by simpa using hph0, fun j => ?_⟩
    have hemb : CKKS.embedInt (pow_ne_zero m two_ne_zero) (totalSumsPoly m (m - 1) v_in) j =
        ∑ r : Fin (2 ^ (m - 1)), CKKS.embedInt (pow_ne_zero m two_ne_zero) v_in
          ⟨(j.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ := by
      simp only [CKKS.embedInt_eq_canonicalEmbedReal, CKKS.canonicalEmbedReal_apply,
        totalSumsPoly_eq_sum, map_sum, Finset.sum_apply, mapPoly_galoisAutomorph]
      exact Finset.sum_congr rfl fun r _ => CKKS.canonicalEmbed_automorph_five_pow hm r.val _ j
    rw [hemb, ← sum_rot_eq_sum hm z j, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => hE _).trans_eq ?_)
    simp [ckksTotalSumsErr]
  · have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
    have hkeys := fun r : Fin (m - 1) =>
      isKSK_collectiveAutKey 1 b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) (a_rot r) s (e_rot r) (rotShares r) (hrot r) (he_rot r)
    obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_phase_and_error_le hm b ℓ (n * B_e)
      (fun _ => hq_pos) (fun h => hq hn (hk_iff.mp h)) (∑ i : Fin n, s i)
      (fun r => collectiveAutKey (a_rot r) (rotShares r))
      (fun r j => ∑ i : Fin n, e_rot r i j)
      (fun r => by simpa only [Nat.cast_one, one_smul] using (hkeys r).1)
      (fun r j idx => (hkeys r).2 j idx) ct v_in z hph hE
    refine ⟨v_out, hph_out, fun j => ?_⟩
    simpa only [sum_rot_eq_sum hm z j] using hE_out j

/-! ### 2. Collective-Key Total-Sum Phase and Noise Bounds -/

/-- Exact `η`-scaled phase and `ℓ_∞` noise bound for `SlotBatching.totalSum` using 1-round
collective rotation and row-swap keys `collectiveAutKey`: key-switching error scales by `n * B_e`
with no party holding `∑ i, s i`. Modulus premises `q ≤ 2 ^ (ℓ * b)` and `0 < q` are guarded by
`n ≠ 0 →` (at `n = 0`, collective key bodies vanish and `e_ks = 0`). -/
theorem collectiveTotalSum_phase_and_noise_le {m q n : ℕ} (η b ℓ B_e : ℕ)
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_pos : n ≠ 0 → 0 < q)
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
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_, fun _ => by simp⟩
    have hrow0 := totalSumsCt_phase_zero b ℓ ct v (by simpa using hph) (m - 1) a_rot rotShares
    simp only [Finset.univ_eq_empty, Finset.sum_empty, totalSum, Ciphertext.phase_add,
      collectiveAutKey_phase_zero, rowSum, foldl_eq_totalSumsCt, rotKeys, swapKey, hrow0,
      totalSumsPoly_eq_sum, rs, smul_zero, add_zero, ← map_add, ← mapPoly_galoisAutomorph]
  · have : NeZero q := ⟨(hq_pos hn).ne'⟩
    have hkeys := fun r : Fin (m - 1) =>
      isKSK_collectiveAutKey η b (5 ^ (2 ^ r.val)) (Odd.pow odd_five)
        (a_rot r) s (e_rot r) (rotShares r) (hrot r) (he_rot r)
    have hsw := isKSK_collectiveAutKey η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
      a_swap s e_swap swapShares hswap he_swap
    exact totalSum_phase_and_noise_le b ℓ η (n * B_e) (hq hn) (∑ i : Fin n, s i) rotKeys
      (fun r j => ∑ i : Fin n, e_rot r i j) (fun r => (hkeys r).1)
      (fun r j idx => (hkeys r).2 j idx) swapKey (fun j => ∑ i : Fin n, e_swap i j)
      hsw.1 (fun j idx => hsw.2 j idx) ct v hph

private theorem collectiveTotalSum_phase_split {m q n b ℓ η B_ksk B_in : ℕ}
    (hm : 1 ≤ m) (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b)) (hq_pos : n ≠ 0 → 0 < q)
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
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le η b ℓ B_ksk hq hq_pos
    s a_rot e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap he_swap ct
    (target_in + (η : ℤ) • err_in) (by rwa [map_add])
  refine ⟨err_sum + e_ks, ?_, fun idx => ?_⟩
  · rw [hph_out, ← map_add]
    congr 1
    simp only [rs_t, rs_e, err_sum, Finset.sum_add_distrib, Finset.smul_sum, map_add, map_sum,
      map_zsmul, smul_add]
    abel
  · rw [mul_pow_sub_one (by omega : m ≠ 0) 2] at he_ks
    exact Negacyclic.abs_add_coeffs_le (abs_totalSumPoly_le hm herr) he_ks idx

/-! ### 3. Additive `n`-of-`n` Threshold Total-Sum Decryption -/

/-- Additive `n`-of-`n` threshold BFV slot-sum decryption correctness: composes collective
`totalSum` with 1-round `bfvDecrypt` and `bfvPartial`, recovering `∑ r, ∑ c, u r c` in every slot
whenever `2 * (t * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm)
+ (q % t) * (2 ^ m * (t - 1))) < q`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded by `n ≠ 0 →`
(at `n = 0`, collective key bodies vanish). -/
theorem batchEquiv_threshold_totalSum_bfvDecrypt {m t q n b ℓ B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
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
  obtain ⟨e_tot, hph_out, he_tot⟩ := collectiveTotalSum_phase_split (η := 1) hm hq
    (fun _ => NeZero.pos q) s a_rot e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap
    he_swap ct ((BFV.delta q t : ℤ) • m0) v
    (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hv
  have hcomb : Ciphertext.phase 0
      ⟨0, combine Finset.univ ctOut fun i => bfvPartial ctOut (s i) (e_sm i)⟩ =
      castPoly ((BFV.delta q t : ℤ) • mOut + (e_tot + -∑ i : Fin n, e_sm i)) := by
    have hc := combine_scaled_eq Finset.univ 1 (∑ i : Fin n, s i) s rfl ctOut e_sm
    rw [Ciphertext.phase, mul_zero, sub_zero]
    rw [show (fun i => bfvPartial ctOut (s i) (e_sm i)) =
      fun i => partialScaled 1 ctOut (s i) (e_sm i) from
      funext fun i => by simp [bfvPartial, partialScaled], hc, hph_out]
    simp only [Nat.cast_one, one_smul, ← map_add, ← map_sub]
    congr 1
    simp only [rs_m, mOut, map_zsmul, map_sum, ← Finset.smul_sum, smul_add]
    abel
  have hsm_bd : ∀ idx, |(-∑ i : Fin n, e_sm i).coeffs idx| ≤ ((n * B_sm : ℕ) : ℤ) := fun idx => by
    rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      using Negacyclic.abs_sum_coeffs_le Finset.univ e_sm idx fun i _ => hsm i idx
  rw [bfvDecrypt, BFV.decrypt_scaled 0 _ mOut e_tot (-∑ i : Fin n, e_sm i) hcomb
    (abs_totalSumPoly_le hm (BFV.abs_plainLift_le _)) he_tot hsm_bd hdec]
  exact batchEquiv_castPoly_totalSum hm ζ hprim m0 u (BFV.castPoly_plainLift _) row col

/-- Additive `n`-of-`n` threshold BGV slot-sum decryption correctness: composes collective
`totalSum` with 1-round `bgvDecrypt` and `bgvPartial`, recovering `∑ r, ∑ c, u r c` in every slot
whenever `2 * (2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
n * t * B_sm) < q`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded by `n ≠ 0 →` (at `n = 0`,
collective key bodies vanish). -/
theorem batchEquiv_threshold_totalSum_bgvDecrypt {m t q n b ℓ B_e B_v B_sm : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hq : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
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
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le t b ℓ B_e hq
    (fun _ => NeZero.pos q) s a_rot e_rot rotShares hrot he_rot a_swap e_swap swapShares hswap
    he_swap ct v hph
  have hdec' := bgv_decrypt_correct
    (B_v := 2 ^ m * B_v + (2 ^ m - 1) * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t)
    (∑ i : Fin n, s i) s rfl ctOut (vOut + (t : ℤ) • e_ks) (castPoly (q := t) vOut) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun idx => by
      rw [mul_pow_sub_one (by omega : m ≠ 0) 2] at he_ks
      exact (Negacyclic.abs_add_coeffs_le (a := vOut) (b := (t : ℤ) • e_ks)
        (abs_totalSumPoly_le hm hv) (BGV.abs_natSmul_coeffs_le (t := t) he_ks) idx).trans_eq
        (by rw [Nat.mul_comm t]))
    hsm hdec
  rw [hdec']
  exact batchEquiv_castPoly_totalSum hm ζ hprim v u hmu row col

/-- Additive `n`-of-`n` threshold CKKS slot-sum approximate decryption error bound: composes
collective `totalSumsCt` with 1-round `ckksDecrypt`. Modulus coverage `q ≤ 2 ^ (ℓ * b)` is guarded
by `n ≠ 0 → 1 < m →` so `n = 0` or `m = 1` runs rotation-free with `b = ℓ = 0`; `1 ≤ m` is derived
from `j` and `0 < q` from `hnowrap`. -/
theorem threshold_ckksTotalSums_decrypt_error_le {m q n b ℓ B_e B_sm : ℕ}
    {Δ E_in : ℝ} (hΔ : 0 < Δ) (hq : n ≠ 0 → 1 < m → q ≤ 2 ^ (ℓ * b))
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
  have hm : 1 ≤ m := one_le_of_fin_half j
  have hq_pos : 0 < q := by
    have hE_in : 0 ≤ E_in := (norm_nonneg _).trans (hE ⟨0, halfDim_pos hm⟩)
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
`totalSum` (built from additive shares `s`) with coalition-independent `shamirBfvDecrypt` over a
separate `shamirShare hkn hnq r (∑ i, s i)` and any qualifying committee `S` (`k + 1 ≤ S.card`). -/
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
  obtain ⟨e_tot, hph_out, he_tot⟩ := collectiveTotalSum_phase_split (η := 1) hm
    (fun _ => hq) (fun _ => (Fact.out : q.Prime).pos) s a_rot e_rot rotShares hrot he_rot a_swap
    e_swap swapShares hswap he_swap ct ((BFV.delta q t : ℤ) • m0) v
    (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hv
  let eSm : Negacyclic ℤ (2 ^ m) := -∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hcomb : Ciphertext.phase 0
      ⟨0, shamirCombine S ctOut fun i => shamirPartial n 1 ctOut (shares i) (e_sm i)⟩ =
      castPoly ((BFV.delta q t : ℤ) • mInt +
        (((Nat.factorial n ^ 2 : ℕ) : ℤ) • e_tot + eSm)) := by
    rw [Ciphertext.phase, mul_zero, sub_zero,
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
    dsimp only [mInt, eSm]
    rw [smul_add, smul_comm]
    abel_nf
  have heSm : ∀ idx, |eSm.coeffs idx| ≤ ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) :=
    fun idx => by
      simpa only [eSm, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using
        abs_sum_lagrangeInt_smul_le S e_sm hsm idx
  rw [shamirBfvDecrypt,
    BFV.decrypt_scaled 0 _ mInt (((Nat.factorial n ^ 2 : ℕ) : ℤ) • e_tot) eSm hcomb
      (BGV.abs_natSmul_coeffs_le (abs_totalSumPoly_le hm (BFV.abs_plainLift_le _)))
      (BGV.abs_natSmul_coeffs_le he_tot) heSm hdec,
    BGV.castPoly_smul_nat, cancel_unit_factorial_sq hcop]
  exact batchEquiv_castPoly_totalSum hm ζ hprim m0 u (BFV.castPoly_plainLift _) row col

/-- `(k + 1)`-of-`n` Shamir threshold BGV slot-sum decryption correctness: composes collective
`totalSum` (built from additive shares `s`) with coalition-independent `shamirBgvDecrypt` over a
separate `shamirShare hkn hnq r (∑ i, s i)` and any qualifying committee `S` (`k + 1 ≤ S.card`). -/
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
  obtain ⟨e_ks, hph_out, he_ks⟩ := collectiveTotalSum_phase_and_noise_le t b ℓ B_e
    (fun _ => hq) (fun _ => (Fact.out : q.Prime).pos) s a_rot e_rot rotShares hrot he_rot a_swap
    e_swap swapShares hswap he_swap ct v hph
  have hdec' := shamirBgvDecrypt_correct hkn hnq hcop r (∑ i : Fin n, s i) S hS ctOut
    (vOut + (t : ℤ) • e_ks) (castPoly (q := t) vOut) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (fun idx => by
      rw [mul_pow_sub_one (by omega : m ≠ 0) 2] at he_ks
      exact (Negacyclic.abs_add_coeffs_le (a := vOut) (b := (t : ℤ) • e_ks)
        (abs_totalSumPoly_le hm hv) (BGV.abs_natSmul_coeffs_le (t := t) he_ks) idx).trans_eq
        (by rw [Nat.mul_comm t]))
    hsm hdec
  rw [hdec']
  exact batchEquiv_castPoly_totalSum hm ζ hprim v u hmu row col

/-- `(k + 1)`-of-`n` Shamir threshold CKKS slot-sum approximate decryption error bound: composes
collective `totalSumsCt` (built from additive shares `s`) with `ckksShamirDecrypt` over a separate
`shamirShare hkn hnq r (∑ i, s i)` and any qualifying committee `S` (`k + 1 ≤ S.card`). Modulus
coverage `q ≤ 2 ^ (ℓ * b)` is guarded by `1 < m →` so `m = 1` runs rotation-free with `b = ℓ = 0`;
`1 ≤ m` is derived from `j`. -/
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
  have hm : 1 ≤ m := one_le_of_fin_half j
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksTotalSums_collective_phase hm (Fact.out : q.Prime).pos
    (fun _ => hq) s a_rot e_rot rotShares hrot he_rot ct v_in z hph hE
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
        exact mul_le_mul_of_nonneg_left hv_bd (pow_nonneg (Nat.cast_nonneg _) 2)
      have h2 : |((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs idx : ℝ)| ≤
          ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℝ) := by
        exact_mod_cast abs_sum_lagrangeInt_smul_le S e_sm hsm idx
      simp only [add_zero, Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
      linarith [abs_sub (((Nat.factorial n ^ 2 : ℤ) • v_out).coeffs idx : ℝ)
        ((∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs idx : ℝ)]) j
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_add] using hres

/-! ### 5. `Q`-Query Smudging Simulation on Collective Total-Sum Outputs -/

/-- Additive `n`-of-`n` `Q`-query unconditional smudging simulation on partial-decryption
transcripts of collective `SlotBatching.totalSum` outputs against any proper corrupt coalition
`C ≠ Finset.univ` (covering BFV at `η = 1`, BGV at `η = t`, and for CKKS only the conjugate-added
`rs + τ_{2 * 2 ^ m - 1}(rs) = 2 Re(∑ z)` output, not `RLWE.totalSumsCt`). `multiAdditiveReal`
draws a fresh uniform additive sharing of `∑ i, s i` independent of `s`, `targetsOut` is the
unreduced integer-lifted `castPoly (rs + τ_{2 * 2 ^ m - 1}(rs))`, and the `CloseTo` bound is a sum
of coerced `ℝ≥0` terms in `ℝ≥0∞`. Key-switching premises are guarded by `Q ≠ 0 →` so `Q = 0` runs
with `b = ℓ = 0`. -/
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
    collectiveTotalSum_phase_split (hm hQ) (fun _ => hq hQ) (fun _ => NeZero.pos q) s a_rot e_rot
      rotShares (hrot hQ) (he_rot hQ) a_swap e_swap swapShares (hswap hQ) (he_swap hQ) (cts k)
      (targets_in k) (errs_in k) (hphase k) (he k)
  refine (partialDecrypt_multi_closeTo (B_sm := B_sm) (η : ℤ) (∑ i : Fin n, s i) ctsOut targetsOut
    e_out B_out he_ph he_bd C hC).mono (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div]
  push_cast
  rfl

/-- `(k + 1)`-of-`n` Shamir `Q`-query unconditional smudging simulation on partial-decryption
transcripts of collective `SlotBatching.totalSum` outputs against any unauthorized coalition
`C ⊆ L` (`L.card = k`) and any participating set `S : Finset (Fin n)` (covering BFV at `η = 1`,
BGV at `η = t`, and for CKKS only the conjugate-added `rs + τ_{2 * 2 ^ m - 1}(rs) = 2 Re(∑ z)`
output, not `RLWE.totalSumsCt`). `multiShamirReal` draws a fresh uniform Shamir sharing of
`∑ i, s i` independent of `s`, `targetsOut` is the unreduced integer-lifted
`castPoly (rs + τ_{2 * 2 ^ m - 1}(rs))`, and the `CloseTo` bound is a sum of coerced `ℝ≥0` terms
in `ℝ≥0∞`. Key-switching premises are guarded by `Q ≠ 0 →` so `Q = 0` runs with `b = ℓ = 0`. -/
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
    collectiveTotalSum_phase_split (hm hQ) (fun _ => hq hQ) (fun _ => (Fact.out : q.Prime).pos)
      s a_rot e_rot rotShares (hrot hQ) (he_rot hQ) a_swap e_swap swapShares (hswap hQ)
      (he_swap hQ) (cts k') (targets_in k') (errs_in k') (hphase k') (he k')
  exact multiShamir_closeTo hkn hnq (η : ℤ) B_sm (∑ i : Fin n, s i) ctsOut targetsOut e_out B_out
    S C L hCL hL he_ph he_bd

/-! ### 6. Independent Concrete Witnesses -/

private theorem wit_prime_q : Nat.Prime 595591169 := by
  refine Cslib.Pratt.prime_of_certifies (cert :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨5, 2, [2, 2]⟩, ⟨7, 3, [2, 3]⟩, ⟨71, 7, [2, 5, 7]⟩,
     ⟨595591169, 3, [71, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩])
    ?_
  decide +kernel

private theorem wit_ckks_embed_one {m : ℕ} {Δ : ℝ} (j : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) 1 j - (Δ : ℂ) * 0‖ ≤ (2 ^ m : ℝ) := by
  simpa only [mul_zero, sub_zero, Nat.cast_pow, Nat.cast_ofNat, mul_one] using
    CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) 1 (B := 1)
      (fun idx => by exact_mod_cast Negacyclic.abs_one_coeffs_le idx) j

-- W1a: Additive `n = 2` (`s 0 ≠ s 1`, `m = 3, d = 8, t = 17, ζ = 3, q = 17 * 2 ^ 20, b = 4,
-- ℓ = 7`), nonzero secrets, masks, key-switch/smudging errors, and plaintexts, with one shared
-- `B_sm = 100000` across additive BFV, BGV (zero input error), CKKS (`Δ = 2 ^ 21, z = 0,
-- E_in = 8`, error `< 1`), and `Q = 1` `CloseTo` simulation (`94144 / 200001 < 1`).
private example :
    ∃ (ht : Fact (Nat.Prime 17)) (hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3)),
      let _ := ht
      let q := 17 * 2 ^ 20
      let s : Fin 2 → Negacyclic (ZMod q) 8 := ![1, 2]
      let a_rot : Fin 2 → Fin 7 → Negacyclic (ZMod q) 8 := fun _ _ => 3
      let e_rot : Fin 2 → Fin 2 → Fin 7 → Negacyclic ℤ 8 := fun _ _ _ => 1
      let rotShares : Fin 2 → Fin 2 → KeySwitchKey 8 q 7 := fun r i =>
        collectiveAutKeyShare 1 4 (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (a_rot r) (s i)
          (fun j => castPoly (e_rot r i j))
      let rotKeys := fun r => collectiveAutKey (a_rot r) (rotShares r)
      let rotKeysBgv := fun r : Fin 2 => collectiveAutKey (a_rot r)
        (fun i => collectiveAutKeyShare 17 4 (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (a_rot r) (s i)
          (fun j => castPoly (e_rot r i j)))
      let rotKeysCkks := fun r : Fin 2 => collectiveAutKey (a_rot r)
        (fun i => collectiveAutKeyShare 1 4 (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (a_rot r) (s i) (fun j => castPoly (e_rot r i j)))
      let a_swap : Fin 7 → Negacyclic (ZMod q) 8 := fun _ => 5
      let e_swap : Fin 2 → Fin 7 → Negacyclic ℤ 8 := fun _ _ => 1
      let swapShares : Fin 2 → KeySwitchKey 8 q 7 := fun i =>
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
      let ctsOut : Fin 1 → Ciphertext 8 q := fun _ => totalSum (m := 3) 4 7 rotKeys swapKey ctBfv
      let rs := ∑ r : Fin (2 ^ (3 - 1)), galoisAutomorph (5 ^ r.val) (Odd.pow odd_five)
        ((BFV.delta q 17 : ℤ) • mEnc)
      let targetsOut : Fin 1 → Negacyclic (ZMod q) 8 := fun _ =>
        castPoly (rs + galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) rs)
      let ε : ℝ≥0 := ((8 * (8 * 1 + 7 * (7 * 8 * 15 * 2)) : ℕ) : ℝ≥0) / (2 * 100000 + 1)
      s 0 ≠ s 1 ∧
        batchEquiv (m := 3) (by decide) 3 hprim
          (bfvDecrypt 17 Finset.univ (totalSum 4 7 rotKeys swapKey ctBfv)
            fun i => bfvPartial (totalSum 4 7 rotKeys swapKey ctBfv) (s i) (e_sm i))
          0 ⟨0, by decide⟩ = 8 ∧
        batchEquiv (m := 3) (by decide) 3 hprim
          (bgvDecrypt 17 Finset.univ (totalSum 4 7 rotKeysBgv swapKeyBgv ctBgv)
            fun i => bgvPartial 17 (totalSum 4 7 rotKeysBgv swapKeyBgv ctBgv) (s i) (e_sm i))
          0 ⟨0, by decide⟩ = 8 ∧
        (‖ckksDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 21 : ℝ) Finset.univ
            (totalSumsCt 4 7 rotKeysCkks ctCkks)
            (fun i => partialScaled 1 (totalSumsCt 4 7 rotKeysCkks ctCkks) (s i) (e_sm i))
            ⟨0, by decide⟩ - 0‖ ≤ (ckksTotalSumsErr 3 2 4 7 2 8 + 8 * (2 * 100000)) / (2 ^ 21 : ℝ) ∧
          (ckksTotalSumsErr 3 2 4 7 2 8 + 8 * (2 * 100000)) / (2 ^ 21 : ℝ) < 1) ∧
        (CloseTo (multiAdditiveReal 1 100000 (∑ i, s i) ctsOut ({0} : Finset (Fin 2)))
          (multiAdditiveSim 1 100000 ctsOut targetsOut ({0} : Finset (Fin 2)) (by decide))
          ε ∧ ε < 1) := by
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim := negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (m := 3) (q := 17) (by decide)
    (ζ := 3)
    (by exact_mod_cast (ZMod.intCast_eq_intCast_iff (3 ^ (2 ^ 3 : ℕ)) (-1) 17).mpr (by decide))
  refine ⟨ht, hprim, fun h => ?_, ?_, ?_, ⟨?_, by norm_num [ckksTotalSumsErr]⟩, ?_, by norm_num⟩
  · have hc := congrArg (fun p => (p.coeffs ⟨0, by decide⟩).val) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_add_one_eq_two.symm,
      Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_one, ↓reduceIte] at hc
    exact absurd hc (by decide)
  · have hok := batchEquiv_threshold_totalSum_bfvDecrypt (m := 3) (t := 17) (q := 17 * 2 ^ 20)
      (n := 2) (b := 4) (ℓ := 7) (B_e := 1) (B_v := 1) (B_sm := 100000) (by decide) 3 hprim
      (fun _ => by norm_num) ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 20)) 8) i +
        castPoly ((BFV.delta (17 * 2 ^ 20) 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩
      (fun _ _ => 1) 1 (fun _ => 1) (add_sub_cancel_left _ _) Negacyclic.abs_one_coeffs_le
      (fun _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num)) (by norm_num) 0
      ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := batchEquiv_threshold_totalSum_bgvDecrypt (m := 3) (t := 17) (q := 17 * 2 ^ 20)
      (n := 2) (b := 4) (ℓ := 7) (B_e := 1) (B_v := 17) (B_sm := 100000) (by decide) 3 hprim
      (fun _ => by norm_num) ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 20)) 8) i +
        castPoly (BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))⟩
      _ (fun _ _ => 1) (fun _ => 1) (add_sub_cancel_left _ _) (BFV.castPoly_plainLift _)
      (fun idx => (BFV.abs_plainLift_le _ idx).trans (by norm_num))
      (fun _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num)) (by norm_num) 0
      ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := threshold_ckksTotalSums_decrypt_error_le (m := 3) (q := 17 * 2 ^ 20) (n := 2)
      (b := 4) (ℓ := 7) (B_e := 1) (B_sm := 100000) (Δ := (2 ^ 21 : ℝ)) (E_in := 8) (by norm_num)
      (fun _ _ => by norm_num) ![1, 2] (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 20)) 8) i +
        castPoly (1 : Negacyclic ℤ 8)⟩ 1 (fun _ => 0) (fun _ => 1) (add_sub_cancel_left _ _)
      (fun j => by simpa only [show ((2 : ℝ) ^ 3) = 8 by norm_num] using wit_ckks_embed_one j)
      (fun _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num))
      (by norm_num [ckksTotalSumsErr]) ⟨0, by decide⟩
    rw [show (0 : ℂ) = ∑ _ : Fin (2 ^ 3 / 2), (0 : ℂ) by simp only [Finset.sum_const_zero]]
    exact hok.trans_eq (by norm_num [ckksTotalSumsErr])
  · convert threshold_totalSum_partialDecrypt_multi_closeTo
      (m := 3) (q := 17 * 2 ^ 20) (n := 2) (Q := 1) (b := 4) (ℓ := 7) (η := 1) (B_ksk := 1)
      (B_sm := 100000) (fun _ => by decide) (fun _ => by norm_num) ![1, 2] (fun _ _ => 3)
      (fun _ _ _ => 1) _ (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => ⟨7, 7 * ∑ i : Fin 2, (![1, 2] : Fin 2 → Negacyclic (ZMod (17 * 2 ^ 20)) 8) i +
        castPoly ((BFV.delta (17 * 2 ^ 20) 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)) + 1)⟩)
      (fun _ => (BFV.delta (17 * 2 ^ 20) 17 : ℤ) •
        BFV.plainLift ((batchEquiv (m := 3) (by decide) 3 hprim).symm (fun _ _ => 1)))
      (fun _ => 1) (fun _ => 1) (fun _ => by
        simp only [Ciphertext.phase, add_sub_cancel_left, map_add, Nat.cast_one, one_smul])
      (fun _ _ => Negacyclic.abs_one_coeffs_le _) {0} (by decide) using 1
    norm_num [Fin.sum_univ_one]

-- W1b: Shamir `2`-of-`3` (`k = 1, n = 3`, prime `q = 595591169`, `q % 17 = 11`, `m = 2, d = 4,
-- t = 17, ζ = 2, b = 1, ℓ = 30`, committee `S = {1, 2}`, corrupt `C = L = {0}`, `s 2 = 0`), with
-- one shared `B_sm = 160000` across Shamir BFV, BGV (zero input error), CKKS (`Δ = 2 ^ 21, z = 0,
-- E_in = 4`, error `< 1`), and `Q = 1` `CloseTo` simulation (`312192 / 320001 < 1`).
private example :
    ∃ (hq : Fact (Nat.Prime 595591169)) (ht : Fact (Nat.Prime 17))
      (hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2)),
      let _ := hq
      let _ := ht
      let q := 595591169
      let hkn : 1 < 3 := by decide
      let hnq : 3 < q := by norm_num [q]
      let hcop : Nat.Coprime (Nat.factorial 3) 17 := by decide
      let S : Finset (Fin 3) := {1, 2}
      let s : Fin 3 → Negacyclic (ZMod q) 4 := ![1, 2, 0]
      let r : Fin 4 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 1
      let shares := shamirShare hkn hnq r (∑ i, s i)
      let rotKeys := fun j : Fin 1 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 1 1 (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
          (fun _ => 3) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 4)))
      let rotKeysBgv := fun j : Fin 1 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 17 1 (5 ^ (2 ^ j.val)) (Odd.pow odd_five)
          (fun _ => 3) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 4)))
      let swapKey := collectiveAutKey (fun _ => 5)
        (fun i => collectiveAutKeyShare 1 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2)
          (fun _ => 5) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 4)))
      let swapKeyBgv := collectiveAutKey (fun _ => 5)
        (fun i => collectiveAutKeyShare 17 1 (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2)
          (fun _ => 5) (s i) (fun _ => castPoly (1 : Negacyclic ℤ 4)))
      let u : Fin 2 → Fin 2 → ZMod 17 := fun _ _ => 1
      let mEnc := BFV.plainLift ((batchEquiv (m := 2) (by decide) 2 hprim).symm u)
      let ctBfv : Ciphertext 4 q := ⟨7, 7 * ∑ i, s i + castPoly ((BFV.delta q 17 : ℤ) • mEnc + 1)⟩
      let ctBgv : Ciphertext 4 q := ⟨7, 7 * ∑ i, s i + castPoly mEnc⟩
      let ctCkks : Ciphertext 4 q := ⟨7, 7 * ∑ i, s i + castPoly (1 : Negacyclic ℤ 4)⟩
      let ctOut := totalSum 1 30 rotKeys swapKey ctBfv
      let ctOutBgv := totalSum 1 30 rotKeysBgv swapKeyBgv ctBgv
      let ckksOut := totalSumsCt 1 30 (fun j : Fin 1 => collectiveAutKey (fun _ => 3)
        (fun i => collectiveAutKeyShare 1 1 (Nat.powMod 5 (2 ^ j.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ j.val)) (fun _ => 3) (s i)
          (fun _ => castPoly (1 : Negacyclic ℤ 4)))) ctCkks
      let rs := ∑ j : Fin (2 ^ (2 - 1)), galoisAutomorph (5 ^ j.val) (Odd.pow odd_five)
        ((BFV.delta q 17 : ℤ) • mEnc)
      let targetsOut : Fin 1 → Negacyclic (ZMod q) 4 := fun _ =>
        castPoly (rs + galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) rs)
      let ε : ℝ≥0 := ((2 * 4 * Nat.factorial 3 ^ 2 * (4 * 1 + 3 * (30 * 4 * 1 * 3)) : ℕ) : ℝ≥0) /
        (2 * 160000 + 1)
      batchEquiv (m := 2) (by decide) 2 hprim
          (shamirBfvDecrypt 17 hcop S ctOut fun i => shamirPartial 3 1 ctOut (shares i) 1)
          0 ⟨0, by decide⟩ = 4 ∧
        batchEquiv (m := 2) (by decide) 2 hprim
          (shamirBgvDecrypt 17 hcop S ctOutBgv
            fun i => shamirPartial 3 17 ctOutBgv (shares i) 1) 0 ⟨0, by decide⟩ = 4 ∧
        (‖ckksShamirDecrypt (pow_ne_zero 2 two_ne_zero) (2 ^ 21 : ℝ) S ckksOut
            (fun i => shamirPartial 3 1 ckksOut (shares i) 1) ⟨0, by decide⟩ - 0‖ ≤
          (ckksTotalSumsErr 2 1 1 30 3 4 + 4 * (2 * 160000)) / (2 ^ 21 : ℝ) ∧
          (ckksTotalSumsErr 2 1 1 30 3 4 + 4 * (2 * 160000)) / (2 ^ 21 : ℝ) < 1) ∧
        (CloseTo (multiShamirReal hkn hnq 1 160000 (∑ i, s i) (fun _ => ctOut) S {0})
          (multiShamirSim hkn hnq 1 160000 (fun _ => ctOut) targetsOut S {0} {0}
            (Finset.Subset.refl _)) ε ∧ ε < 1) := by
  have hq : Fact (Nat.Prime 595591169) := ⟨wit_prime_q⟩
  have ht : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim := negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (m := 2) (q := 17) (by decide)
    (ζ := 2)
    (by exact_mod_cast (ZMod.intCast_eq_intCast_iff (2 ^ (2 ^ 2 : ℕ)) (-1) 17).mpr (by decide))
  refine ⟨hq, ht, hprim, ?_, ?_, ⟨?_, by norm_num [ckksTotalSumsErr]⟩, ?_,
    by norm_num [Nat.factorial]⟩
  · have hok := batchEquiv_shamir_totalSum_bfvDecrypt (m := 2) (t := 17) (q := 595591169) (k := 1)
      (n := 3) (b := 1) (ℓ := 30) (B_e := 1) (B_v := 1) (B_sm := 160000) (by decide) (by decide)
      (by norm_num) (by decide) 2 hprim (by norm_num) ![1, 2, 0] (fun _ _ => 1) {1, 2} (by decide)
      (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 4) i +
        castPoly ((BFV.delta 595591169 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 2) (by decide) 2 hprim).symm (fun _ _ => 1)) + 1)⟩
      (fun _ _ => 1) 1 (fun _ => 1) (add_sub_cancel_left _ _) Negacyclic.abs_one_coeffs_le
      (fun _ _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num))
      (by norm_num [Nat.factorial]) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := batchEquiv_shamir_totalSum_bgvDecrypt (m := 2) (t := 17) (q := 595591169) (k := 1)
      (n := 3) (b := 1) (ℓ := 30) (B_e := 1) (B_v := 17) (B_sm := 160000) (by decide) (by decide)
      (by norm_num) (by decide) 2 hprim (by norm_num) ![1, 2, 0] (fun _ _ => 1) {1, 2} (by decide)
      (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => 5) (fun _ _ => 1) _ (fun _ => rfl) (fun _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 4) i +
        castPoly (BFV.plainLift ((batchEquiv (m := 2) (by decide) 2 hprim).symm (fun _ _ => 1)))⟩
      _ (fun _ _ => 1) (fun _ => 1) (add_sub_cancel_left _ _) (BFV.castPoly_plainLift _)
      (fun idx => (BFV.abs_plainLift_le _ idx).trans (by norm_num))
      (fun _ _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num))
      (by norm_num [Nat.factorial]) 0 ⟨0, by decide⟩
    exact hok.trans (by norm_num [Finset.sum_const])
  · have hok := shamir_ckksTotalSums_decrypt_error_le (m := 2) (q := 595591169) (k := 1) (n := 3)
      (b := 1) (ℓ := 30) (B_e := 1) (B_sm := 160000) (Δ := (2 ^ 21 : ℝ)) (E_in := 4)
      (by decide) (by norm_num) (by norm_num) (fun _ => by norm_num) ![1, 2, 0] (fun _ _ => 1)
      {1, 2} (by decide) (fun _ _ => 3) (fun _ _ _ => 1) _ (fun _ _ => rfl)
      (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 4) i +
        castPoly (1 : Negacyclic ℤ 4)⟩ 1 (fun _ => 0) (fun _ => 1) (add_sub_cancel_left _ _)
      (fun j => by simpa only [show ((2 : ℝ) ^ 2) = 4 by norm_num] using wit_ckks_embed_one j)
      (fun _ _ _ => (Negacyclic.abs_one_coeffs_le _).trans (by norm_num))
      (by norm_num [ckksTotalSumsErr, Nat.factorial]) ⟨0, by decide⟩
    rw [show (0 : ℂ) = ∑ _ : Fin (2 ^ 2 / 2), (0 : ℂ) by simp only [Finset.sum_const_zero]]
    exact hok.trans_eq
      (by norm_num [ckksTotalSumsErr, show ({1, 2} : Finset (Fin 3)).card = 2 by decide])
  · convert shamir_totalSum_multiShamir_closeTo (m := 2) (q := 595591169) (k := 1) (n := 3) (Q := 1)
      (b := 1) (ℓ := 30) (η := 1) (B_ksk := 1) (B_sm := 160000) (fun _ => by decide)
      (by decide) (by norm_num) (fun _ => by norm_num) ![1, 2, 0] (fun _ _ => 3) (fun _ _ _ => 1)
      _ (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (fun _ => 5)
      (fun _ _ => 1) _ (fun _ _ => rfl) (fun _ _ _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => ⟨7, 7 * ∑ i : Fin 3, (![1, 2, 0] : Fin 3 → Negacyclic (ZMod 595591169) 4) i +
        castPoly ((BFV.delta 595591169 17 : ℤ) •
          BFV.plainLift ((batchEquiv (m := 2) (by decide) 2 hprim).symm (fun _ _ => 1)) + 1)⟩)
      (fun _ => (BFV.delta 595591169 17 : ℤ) •
        BFV.plainLift ((batchEquiv (m := 2) (by decide) 2 hprim).symm (fun _ _ => 1)))
      (fun _ => 1) (fun _ => 1) {1, 2} {0} {0} (Finset.Subset.refl _) (by decide)
      (fun _ => by
        simp only [Ciphertext.phase, add_sub_cancel_left, map_add, Nat.cast_one, one_smul])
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
      (fun _ h => absurd h (by decide)) ![1, 2] (fun j => j.elim0) (fun j => j.elim0)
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
-- `collectiveAutKey` (`m = 1, d = 2, q = 257, b = 1, ℓ = 9, B_in = 1, B_ksk = 1, B_sm = 100`) on a
-- shared `ct = ⟨0, castPoly 1⟩` whose `ctOut` satisfies all non-`hC` premises for both `s₀` and
-- `s₁` (via `polyDecomp_zero`), with `2 * (76 / 201) < 1` and exact `Game.advantage = 1`.
private example :
    let q := 257
    let s₀ : Fin 2 → Negacyclic (ZMod q) 2 := ![Negacyclic.ofCoeffs ![1, 0], 0]
    let s₁ : Fin 2 → Negacyclic (ZMod q) 2 := ![0, 0]
    let a_swap : Fin 9 → Negacyclic (ZMod q) 2 := fun _ => 3
    let swapShares₀ : Fin 2 → KeySwitchKey 2 q 9 := fun i =>
      collectiveAutKeyShare 1 1 (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1) a_swap (s₀ i)
        (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let swapShares₁ : Fin 2 → KeySwitchKey 2 q 9 := fun i =>
      collectiveAutKeyShare 1 1 (2 * 2 ^ 1 - 1) (odd_two_mul_two_pow_sub_one 1) a_swap (s₁ i)
        (fun _ => castPoly (1 : Negacyclic ℤ 2))
    let ct : Ciphertext 2 q := ⟨0, castPoly (1 : Negacyclic ℤ 2)⟩
    let ctOut := totalSum (m := 1) 1 9 (fun j => j.elim0) (collectiveAutKey a_swap swapShares₀) ct
    let ctOut₁ := totalSum (m := 1) 1 9 (fun j => j.elim0) (collectiveAutKey a_swap swapShares₁) ct
    let D : MultiAdditiveView 2 q 1 (Finset.univ : Finset (Fin 2)) → Bool :=
      fun v => decide (∑ i : (Finset.univ : Finset (Fin 2)), v.1 i = ∑ i, s₀ i)
    let B_out := 2 ^ 1 * 1 + (2 ^ 1 - 1) * (9 * 2 ^ 1 * (2 ^ 1 - 1) * (2 * 1))
    q ≤ 2 ^ (9 * 1) ∧ ctOut₁ = ctOut ∧
      ct.phase (∑ i, s₀ i) = castPoly (0 : Negacyclic ℤ 2) +
        castPoly ((1 : ℤ) • (1 : Negacyclic ℤ 2)) ∧
      ct.phase (∑ i, s₁ i) = castPoly (0 : Negacyclic ℤ 2) +
        castPoly ((1 : ℤ) • (1 : Negacyclic ℤ 2)) ∧
      (∀ idx, |(1 : Negacyclic ℤ 2).coeffs idx| ≤ (1 : ℤ)) ∧
      2 * (((2 ^ 1 * B_out : ℕ) : ℝ≥0) / (2 * 100 + 1) : ℝ≥0) < 1 ∧
      Game.advantage
        ((multiAdditiveReal 1 100 (∑ i, s₀ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D)
        ((multiAdditiveReal 1 100 (∑ i, s₁ i) (fun _ : Fin 1 => ctOut) Finset.univ).map D) = 1 := by
  intro q s₀ s₁ a_swap swapShares₀ swapShares₁ ct ctOut ctOut₁ D B_out
  have hne : ∑ i : Fin 2, s₁ i ≠ ∑ i : Fin 2, s₀ i := by decide
  have hct_eq : ctOut₁ = ctOut := by
    simp [ctOut, ctOut₁, totalSum, rowSum, automorphKeySwitch, keySwitch, keySwitchWith, ct,
      Ciphertext.mapAut, polyDecomp_zero]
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
        ProbComp.completeSharesErase (0 : Fin 2) (∑ i, s i) rest i.val = ∑ i : Fin 2, s i :=
      (Finset.sum_coe_sort Finset.univ _).trans (ProbComp.sum_completeSharesErase 0 _ rest)
    simp only [Function.comp_apply, Function.const_apply, D, hsum]
  refine ⟨by norm_num [q], hct_eq, by simp [ct, Ciphertext.phase], by simp [ct, Ciphertext.phase],
    Negacyclic.abs_one_coeffs_le, by norm_num [B_out], ?_⟩
  rw [hmap s₀, hmap s₁, decide_eq_true rfl, decide_eq_false hne]
  exact Game.advantage_pure_of_ne (by decide)

end Cslib.Crypto.RLWE.ThresholdFHE
