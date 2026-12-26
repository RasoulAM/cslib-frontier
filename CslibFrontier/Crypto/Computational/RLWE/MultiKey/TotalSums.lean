/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Automorphism

import CslibFrontier.Crypto.Computational.RLWE.TotalSums
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Key Packed Rotate-and-Sum and Encrypted Aggregations

Formalizes non-interactive doubling rotate-and-sum, packed SIMD row and total sums for multi-key
BGV and BFV, approximate slot total sums for multi-key CKKS, and multi-query proper-coalition
smudging simulation over `MKCiphertext n (2 ^ m) q`, stacked on
`CslibFrontier.Crypto.Computational.RLWE.BSGS`,
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Automorphism`, and
`CslibFrontier.Crypto.Computational.RLWE.TotalSums` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Doubling rotate-and-sum engine (`mkTotalSumsCt`, `mkTotalSumsNoiseBound`,
   `mkTotalSumsCt_phase_and_noise_le`)**: iterates `k` doubling steps using `mkAutomorphKeySwitch`
   at `g = Nat.powMod 5 (2 ^ r) (2 * 2 ^ m)` with `Vector`-materialized intermediate masks and
   bodies, proving a unified `η`-scaled phase and `ℓ_∞` noise bound
   `2 ^ k * B_in + (2 ^ k - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk` with `hq_pos` and
   `hq_decomp` guarded by `k ≠ 0 → n ≠ 0 →`.
2. **Packed SIMD row sums and total sums for multi-key BGV and BFV**: runs `m - 1` doubling
   steps (`mkTotalSumsCt`, noise-free at `m = 1`) and optionally adds one conjugation row swap
   `τ_{2 * 2 ^ m - 1}` (`mkTotalSum`), connecting to 1-round smudged decryption via
   `batchEquiv_mkRowSum_bgvDecrypt`, `batchEquiv_mkTotalSum_bgvDecrypt`,
   `batchEquiv_mkRowSum_bfvDecrypt`, and `batchEquiv_mkTotalSum_bfvDecrypt`.
3. **Multi-key packed CKKS approximate slot total sums (`mkCKKSTotalSumsErr`,
   `mkCKKSTotalSums_decrypt_error_le`)**: lifts `mkTotalSumsCt` (`k = m - 1`, `η = 1`) through
   `canonicalEmbed_totalSumsPoly` and `mkCKKSDecrypt`, recovering the full slot sum in every slot
   within `(2 ^ (m - 1) * ε_m + 2 ^ m * (mkTotalSumsNoiseBound ... + n * B_sm)) / Δ`.
4. **Multi-query proper-coalition smudging simulation
   (`mkTotalSums_multiCombine_closeTo_of_ne_univ`)**: composes `mkTotalSumsCt_phase_and_noise_le`
   directly with `mkMultiCombine_closeTo_of_ne_univ` for any proper corrupt coalition
   `C ≠ Finset.univ` and `Q` aggregated ciphertexts, guarding premises on `Q ≠ 0 →`.

## Scope

* All bounds are deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` bounds and non-adaptive
  statistical smudging bounds over `MKCiphertext n (2 ^ m) q`. `mkTotalSumsCt` materializes masks
  and bodies at every step via `Vector.ofFn` and `RLWE.materializePoly` to avoid nested closures;
  no asymptotic runtime claims are made.
* `hq_pos` and `hq_decomp` are guarded by `k ≠ 0 → n ≠ 0 →` on `mkTotalSumsCt_phase_and_noise_le`.
  The five BGV/BFV/CKKS decryption theorems take only `hq_decomp` (guarded by `1 < m → n ≠ 0 →` on
  `batchEquiv_mkRowSum_*` and `mkCKKSTotalSums_decrypt_error_le`, and by `n ≠ 0 →` on
  `batchEquiv_mkTotalSum_*`), deriving `0 < q` internally from `hdec` or `hnowrap`. On
  `mkTotalSums_multiCombine_closeTo_of_ne_univ`, key, modulus, and `hC` premises are guarded by
  `Q ≠ 0 →` (and modulus premises further by `k ≠ 0 → n ≠ 0 →`).
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/TotalSums.lean` (single-key packed inner
  products and CKKS total sums) and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Automorphism.lean` (single rotation step).
  Probabilistic/sub-Gaussian key-switching games, RNS arithmetic, multi-key bootstrapping, and
  computational RLWE security are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCt`: `k`-step materialized multi-key doubling
  rotate-and-sum engine.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsNoiseBound`: exact doubling recurrence noise bound
  `2 ^ k * B_in + (2 ^ k - 1) * mkAutomorphNoiseBound n d b ℓ B_ksk`.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSum`: full two-row total sum over `MKCiphertext n (2 ^ m) q`
  (composing `mkTotalSumsCt` with one conjugation row swap).
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSTotalSumsErr`: approximate slot-sum decryption error bound
  for multi-key CKKS.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCt_phase_and_noise_le`: unified `η`-scaled phase and
  `ℓ_∞` noise bound for `mkTotalSumsCt`.
* `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkRowSum_bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkTotalSum_bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkRowSum_bfvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkTotalSum_bfvDecrypt`: packed BGV and BFV 1-round
  smudged decryption correctness.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSTotalSums_decrypt_error_le`: multi-key CKKS approximate
  total-sum decryption error bound.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSums_multiCombine_closeTo_of_ne_univ`: multi-query
  proper-coalition smudging simulation for aggregated ciphertexts.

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
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open scoped NNReal

/-! ### 1. Multi-Key Doubling Rotate-and-Sum Engine -/

/-- `k`-step materialized multi-key doubling rotate-and-sum: iterates
`cur ↦ cur + mkAutomorphKeySwitch b ℓ (Nat.powMod 5 (2 ^ r) (2 * 2 ^ m)) _ (rotKeys r) cur` for
`r = 0, …, k - 1`, materializing every mask and body polynomial via `Vector.ofFn` and
`RLWE.materializePoly`. -/
@[expose] def mkTotalSumsCt {n m q : ℕ} (b ℓ : ℕ) :
    ∀ {k : ℕ}, (Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      MKCiphertext n (2 ^ m) q → MKCiphertext n (2 ^ m) q
  | 0, _, ct => ct
  | k + 1, rotKeys, ct =>
      let cur := mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct
      let rot := mkAutomorphKeySwitch b ℓ (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ k)) (rotKeys (Fin.last k)) cur
      let sum := cur.add rot
      let ms : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
        Vector.ofFn fun i => materializePoly (sum.masks i)
      { masks := fun i => ms[i.val]
        body := materializePoly sum.body }

/-- Worst-case `ℓ_∞` noise bound after `k` doubling rotate-and-sum steps:
`2 ^ k * B_in + (2 ^ k - 1) * mkAutomorphNoiseBound n d b ℓ B_ksk`. -/
@[expose] def mkTotalSumsNoiseBound (n d b ℓ B_ksk B_in k : ℕ) : ℕ :=
  2 ^ k * B_in + (2 ^ k - 1) * mkAutomorphNoiseBound n d b ℓ B_ksk

private theorem mkTotalSumsNoiseBound_succ (n d b ℓ B_ksk B_in k : ℕ) :
    2 * mkTotalSumsNoiseBound n d b ℓ B_ksk B_in k + mkAutomorphNoiseBound n d b ℓ B_ksk =
      mkTotalSumsNoiseBound n d b ℓ B_ksk B_in (k + 1) := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
  simp only [mkTotalSumsNoiseBound, pow_succ]
  have hp2 : 1 ≤ 2 ^ k * 2 := by omega
  zify [hp, hp2]
  ring

/-- Unified `η`-scaled phase and `ℓ_∞` noise bound for `mkTotalSumsCt`: maps input phase
`msg + castPoly (η • e_in)` to `totalSumsPoly m k msg + castPoly (η • e_out)` with
`‖e_out‖_∞ ≤ mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in k`. Guards `hq_pos` and `hq_decomp`
by `k ≠ 0 → n ≠ 0 →`. -/
theorem mkTotalSumsCt_phase_and_noise_le {n m q k : ℕ} (b ℓ η B_ksk B_in : ℕ)
    (hq_pos : k ≠ 0 → n ≠ 0 → 0 < q) (hq_decomp : k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (η : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (msg : Negacyclic (ZMod q) (2 ^ m))
    (e_in : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = msg + castPoly ((η : ℤ) • e_in))
    (he_in : ∀ l : Fin (2 ^ m), |e_in.coeffs l| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (mkTotalSumsCt b ℓ rotKeys ct).phase s =
        totalSumsPoly m k msg + castPoly ((η : ℤ) • e_out) ∧
      ∀ l : Fin (2 ^ m), |e_out.coeffs l| ≤ mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in k := by
  induction k with
  | zero =>
      exact ⟨e_in, hph, fun l => by simpa [mkTotalSumsNoiseBound] using he_in l⟩
  | succ k ih =>
      obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih
        (fun _ => hq_pos k.succ_ne_zero) (fun _ => hq_decomp k.succ_ne_zero)
        (fun r => rotKeys r.castSucc) (fun r => e_rot r.castSucc)
        (fun r => hrot r.castSucc) (fun r => he_rot r.castSucc)
      obtain ⟨e_rot_out, hrot_ph, hrot_bd⟩ := mkAutomorphKeySwitch_phase_and_noise_le
        b ℓ η B_ksk (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in k)
        (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ k))
        ((Nat.coprime_two_right.mpr (odd_powMod_five m (2 ^ k))).pow_right m)
        (hq_pos k.succ_ne_zero) (hq_decomp k.succ_ne_zero) s
        (rotKeys (Fin.last k)) (e_rot (Fin.last k))
        (hrot (Fin.last k)) (he_rot (Fin.last k))
        (mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct)
        (totalSumsPoly m k msg) e_prev hprev_ph hprev_bd
      refine ⟨e_prev + e_rot_out, ?_, fun l => ?_⟩
      · have hmat : (mkTotalSumsCt b ℓ rotKeys ct).phase s =
            ((mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct).add
              (mkAutomorphKeySwitch b ℓ (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ k)) (rotKeys (Fin.last k))
                (mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct))).phase s := by
          simp only [mkTotalSumsCt, MKCiphertext.phase, materializePoly_eq, Vector.getElem_ofFn]
        rw [hmat, MKCiphertext.phase_add, hprev_ph, hrot_ph, totalSumsPoly, smul_add, map_add]
        dsimp only
        ac_rfl
      · have hadd : |(e_prev + e_rot_out).coeffs l| ≤
            |e_prev.coeffs l| + |e_rot_out.coeffs l| := by
          simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
        have hstep := mkTotalSumsNoiseBound_succ n (2 ^ m) b ℓ B_ksk B_in k
        have hle := add_le_add (hprev_bd l) (hrot_bd l)
        have hcast :
            ((2 * mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in k +
              mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℕ) : ℤ) =
            (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (k + 1) : ℤ) := by
          exact_mod_cast hstep
        linarith

private theorem abs_totalSumsPoly_le {m k B : ℕ} {v : Negacyclic ℤ (2 ^ m)}
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B) (l : Fin (2 ^ m)) :
    |(totalSumsPoly m k v).coeffs l| ≤ (2 ^ k * B : ℕ) := by
  rw [totalSumsPoly_eq_sum]
  have hsum := Negacyclic.abs_sum_coeffs_le Finset.univ
    (fun r : Fin (2 ^ k) => galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) v) l fun r _ =>
      abs_galoisAutomorph_le (Odd.pow odd_five)
        ((Nat.coprime_two_right.mpr (Odd.pow odd_five)).pow_right m) hv l
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsum

private theorem abs_totalSum_poly_le {m B : ℕ} (hm : 1 ≤ m) {v : Negacyclic ℤ (2 ^ m)}
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B) (l : Fin (2 ^ m)) :
    |(totalSumsPoly m (m - 1) v +
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
          (totalSumsPoly m (m - 1) v)).coeffs l| ≤ (2 ^ m * B : ℕ) := by
  have h1 := abs_totalSumsPoly_le (k := m - 1) hv l
  have h2 := abs_galoisAutomorph_le (odd_two_mul_two_pow_sub_one m)
    ((Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m)
    (abs_totalSumsPoly_le (k := m - 1) hv) l
  have hpow : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_two]
  have htri : |(totalSumsPoly m (m - 1) v +
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
          (totalSumsPoly m (m - 1) v)).coeffs l| ≤
      |(totalSumsPoly m (m - 1) v).coeffs l| +
        |(galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
          (totalSumsPoly m (m - 1) v)).coeffs l| := by
    simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
  have hcast : ((2 ^ (m - 1) * B + 2 ^ (m - 1) * B : ℕ) : ℤ) = (2 ^ m * B : ℕ) := by
    exact_mod_cast (by rw [← add_mul, hpow] : 2 ^ (m - 1) * B + 2 ^ (m - 1) * B = 2 ^ m * B)
  exact (htri.trans (add_le_add h1 h2)).trans_eq (by rw [← Nat.cast_add, hcast])

private theorem batchEquiv_totalSumsPoly {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (p : Negacyclic (ZMod t) (2 ^ m))
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    SlotBatching.batchEquiv hm ζ hprim (totalSumsPoly m (m - 1) p) row col =
      ∑ c : Fin (2 ^ m / 2), SlotBatching.batchEquiv hm ζ hprim p row c := by
  rw [totalSumsPoly_eq_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  have hcongr : (∑ r : Fin (2 ^ (m - 1)),
        SlotBatching.batchEquiv hm ζ hprim
          (galoisAutomorph (5 ^ r.val) (Odd.pow odd_five) p) row col) =
      ∑ r : Fin (2 ^ (m - 1)),
        SlotBatching.batchEquiv hm ζ hprim p row
          ⟨(col.val + r.val) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩ :=
    Finset.sum_congr rfl fun r _ => by
      rw [SlotBatching.batchEquiv_galois_five_pow]
      exact congrArg _ (Fin.ext (SlotBatching.rotCol_val r.val col))
  rw [hcongr]
  exact sum_rot_eq_sum hm (SlotBatching.batchEquiv hm ζ hprim p row) col

/-! ### 2. Packed SIMD Row Sum and Total Sum for Multi-Key BGV and BFV -/

/-- Sum all `2 ^ m` CRT slots across both rows by running `m - 1` doubling steps (`mkTotalSumsCt`)
and adding one conjugation row swap `τ_{2 * 2 ^ m - 1}`. -/
@[expose] def mkTotalSum {n m q : ℕ} (b ℓ : ℕ)
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q :=
  let rs := mkTotalSumsCt b ℓ rotKeys ct
  rs.add (mkAutomorphKeySwitch b ℓ (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) swapKey rs)

private theorem mkTotalSum_phase_and_noise_le {n m q : ℕ} (hm : 1 ≤ m)
    (b ℓ η B_ksk B_in : ℕ) (hq_pos : n ≠ 0 → 0 < q) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (η : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (swapKey i) (fun j => (η : ℤ) • e_swap i j))
    (he_swap : ∀ i j l, |(e_swap i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (msg : Negacyclic (ZMod q) (2 ^ m))
    (e_in : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = msg + castPoly ((η : ℤ) • e_in))
    (he_in : ∀ l : Fin (2 ^ m), |e_in.coeffs l| ≤ B_in) :
    let m_rs := totalSumsPoly m (m - 1) msg
    ∃ e_out : Negacyclic ℤ (2 ^ m),
      (mkTotalSum b ℓ rotKeys swapKey ct).phase s =
        m_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) m_rs +
          castPoly ((η : ℤ) • e_out) ∧
      ∀ l : Fin (2 ^ m), |e_out.coeffs l| ≤ mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in m := by
  intro m_rs
  obtain ⟨e_rs, hrs_ph, hrs_bd⟩ := mkTotalSumsCt_phase_and_noise_le b ℓ η B_ksk B_in
    (fun _ => hq_pos) (fun _ => hq_decomp) s rotKeys e_rot hrot he_rot ct msg e_in hph he_in
  have hcop : Nat.Coprime (2 * 2 ^ m - 1) (2 ^ m) :=
    (Nat.coprime_two_right.mpr (odd_two_mul_two_pow_sub_one m)).pow_right m
  obtain ⟨e_sw, hsw_ph, hsw_bd⟩ := mkAutomorphKeySwitch_phase_and_noise_le
    b ℓ η B_ksk (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1))
    (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) hcop hq_pos hq_decomp s
    swapKey e_swap hswap he_swap (mkTotalSumsCt b ℓ rotKeys ct) m_rs e_rs hrs_ph hrs_bd
  refine ⟨e_rs + e_sw, ?_, fun l => ?_⟩
  · rw [mkTotalSum, MKCiphertext.phase_add, hrs_ph, hsw_ph, smul_add, map_add]
    abel
  · have hadd : |(e_rs + e_sw).coeffs l| ≤ |e_rs.coeffs l| + |e_sw.coeffs l| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
    have hstep := mkTotalSumsNoiseBound_succ n (2 ^ m) b ℓ B_ksk B_in (m - 1)
    rw [Nat.sub_add_cancel hm] at hstep
    have hcast :
        ((2 * mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1) +
          mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk : ℕ) : ℤ) =
        (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in m : ℤ) := by
      exact_mod_cast hstep
    linarith [hrs_bd l, hsw_bd l]

/-- Multi-key BGV 1-round smudged decryption of the row sum `mkTotalSumsCt b ℓ rotKeys ct`: every
column of row `row` recovers `∑ c : Fin (2 ^ m / 2), u row c`. Guards `hq_decomp` by
`1 < m → n ≠ 0 →` and derives `0 < q` from `hdec`. -/
theorem batchEquiv_mkRowSum_bgvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : 1 < m → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (t : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (SlotBatching.batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (2 ^ (m - 1) * B_v +
      t * ((2 ^ (m - 1) - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk) +
      t * n * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkTotalSumsCt b ℓ rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col =
      ∑ c : Fin (2 ^ m / 2), u row c := by
  have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkTotalSumsCt_phase_and_noise_le b ℓ t B_ksk 0
    (fun _ _ => by omega) (fun h => hq_decomp (hk_iff.mp h)) s rotKeys e_rot hrot he_rot ct
    (castPoly v) 0 (by simpa only [smul_zero, map_zero, add_zero] using hph) (fun _ => by simp)
  have hdec_eq := bgvDecrypt_correct s (mkTotalSumsCt b ℓ rotKeys ct)
    (totalSumsPoly m (m - 1) v + (t : ℤ) • e_ks)
    (totalSumsPoly m (m - 1) ((SlotBatching.batchEquiv hm ζ hprim).symm u)) e_sm
    (by
      rw [hph_out, map_add, mapPoly_totalSumsPoly])
    (by
      rw [map_add, mapPoly_totalSumsPoly, hmu, castPoly_smul_self, add_zero])
    (fun l => by
      have h1 := abs_totalSumsPoly_le (k := m - 1) hv l
      have h2 := BGV.abs_natSmul_coeffs_le (t := t)
        (fun r => by simpa only [mkTotalSumsNoiseBound, mul_zero, zero_add] using hbd_ks r) l
      have htri : |(totalSumsPoly m (m - 1) v + (t : ℤ) • e_ks).coeffs l| ≤
          |(totalSumsPoly m (m - 1) v).coeffs l| + |((t : ℤ) • e_ks).coeffs l| := by
        simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
      exact (htri.trans (add_le_add h1 h2)).trans_eq (Nat.cast_add _ _).symm) hsm hdec
  dsimp only
  rw [hdec_eq, batchEquiv_totalSumsPoly hm ζ hprim, RingEquiv.apply_symm_apply]

/-- Multi-key BGV 1-round smudged decryption of `mkTotalSum`: every slot across both rows recovers
`∑ row : Fin 2, ∑ c : Fin (2 ^ m / 2), u row c`. Guards `hq_decomp` by `n ≠ 0 →` and derives
`0 < q` from `hdec`. -/
theorem batchEquiv_mkTotalSum_bgvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (t : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (swapKey i) (fun j => (t : ℤ) • e_swap i j))
    (he_swap : ∀ i j l, |(e_swap i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v)
    (hmu : castPoly (q := t) v = (SlotBatching.batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (2 ^ m * B_v +
      t * ((2 ^ m - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk) +
      t * n * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkTotalSum b ℓ rotKeys swapKey ct
    SlotBatching.batchEquiv hm ζ hprim
        (bgvDecrypt t ct' fun i => mkPartial t ct' i (s i) (e_sm i)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  let g_sw := 2 * 2 ^ m - 1
  have hodd_sw : Odd g_sw := odd_two_mul_two_pow_sub_one m
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkTotalSum_phase_and_noise_le hm b ℓ t B_ksk 0
    (fun _ => by omega) hq_decomp s rotKeys e_rot hrot he_rot swapKey e_swap hswap he_swap ct
    (castPoly v) 0 (by simpa only [smul_zero, map_zero, add_zero] using hph) (fun _ => by simp)
  let v_rs := totalSumsPoly m (m - 1) v
  let v_tot := v_rs + galoisAutomorph g_sw hodd_sw v_rs
  let m_rs := totalSumsPoly m (m - 1) ((SlotBatching.batchEquiv hm ζ hprim).symm u)
  have hdec_eq := bgvDecrypt_correct s (mkTotalSum b ℓ rotKeys swapKey ct)
    (v_tot + (t : ℤ) • e_ks) (m_rs + galoisAutomorph g_sw hodd_sw m_rs) e_sm
    (by
      rw [hph_out, map_add, map_add, mapPoly_totalSumsPoly, mapPoly_galoisAutomorph]
      simp only [v_rs, g_sw, mapPoly_totalSumsPoly])
    (by
      rw [map_add, map_add, mapPoly_totalSumsPoly, hmu, mapPoly_galoisAutomorph,
        mapPoly_totalSumsPoly, hmu, castPoly_smul_self, add_zero])
    (fun l => by
      have hvt : |v_tot.coeffs l| ≤ (2 ^ m * B_v : ℕ) := abs_totalSum_poly_le hm hv l
      have h3 := BGV.abs_natSmul_coeffs_le (t := t)
        (fun r => by simpa only [mkTotalSumsNoiseBound, mul_zero, zero_add] using hbd_ks r) l
      have htri : |(v_tot + (t : ℤ) • e_ks).coeffs l| ≤
          |v_tot.coeffs l| + |((t : ℤ) • e_ks).coeffs l| := by
        simpa only [Negacyclic.coeffs_add, Pi.add_apply] using abs_add_le _ _
      exact (htri.trans (add_le_add hvt h3)).trans_eq (Nat.cast_add _ _).symm) hsm hdec
  dsimp only
  rw [hdec_eq, map_add, Pi.add_apply, Pi.add_apply,
    batchEquiv_totalSumsPoly hm ζ hprim, SlotBatching.batchEquiv_galois_swap,
    batchEquiv_totalSumsPoly hm ζ hprim, RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, add_comm]

/-- Multi-key BFV 1-round smudged decryption of the row sum `mkTotalSumsCt b ℓ rotKeys ct`: routes
directly through `BFV.decrypt_correct_int` on `totalSumsPoly m (m - 1) (BFV.plainLift _)` (no extra
`q % t` carry inside `t * (...)`). Guards `hq_decomp` by `1 < m → n ≠ 0 →` and derives `0 < q`
from `hdec`. -/
theorem batchEquiv_mkRowSum_bfvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : 1 < m → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (e_rot r i))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) •
      BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v (m - 1) + n * B_sm) +
      (q % t) * (2 ^ (m - 1) * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkTotalSumsCt b ℓ rotKeys ct
    SlotBatching.batchEquiv hm ζ hprim
        (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col =
      ∑ c : Fin (2 ^ m / 2), u row c := by
  have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
  let m0 := (SlotBatching.batchEquiv hm ζ hprim).symm u
  let m_int := totalSumsPoly m (m - 1) (BFV.plainLift m0)
  obtain ⟨e_out, hph_out, hbd_out⟩ := mkTotalSumsCt_phase_and_noise_le b ℓ 1 B_ksk B_v
    (fun _ _ => by omega) (fun h => hq_decomp (hk_iff.mp h)) s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot ct
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m0)) v
    (by simpa only [map_add, Nat.cast_one, one_smul] using hph) hv
  let ct' := mkTotalSumsCt b ℓ rotKeys ct
  have hdec' := BFV.decrypt_correct_int (t := t) 0
    ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩ m_int (e_out - ∑ i, e_sm i)
    (by
      simp only [Ciphertext.phase, zero_mul, sub_zero, mkCombine_eq, Nat.cast_one, one_smul,
        ct', hph_out, ← mapPoly_totalSumsPoly, map_add, map_sub, m_int]
      rw [show totalSumsPoly m (m - 1) ((BFV.delta q t : ℤ) • BFV.plainLift m0) =
          (BFV.delta q t : ℤ) • m_int by
        simp only [totalSumsPoly_eq_sum, m_int, Finset.smul_sum, galoisAutomorph_smul]]
      abel)
    (fun l => by
      have hm_bd := abs_totalSumsPoly_le (k := m - 1) (BFV.abs_plainLift_le m0) l
      have hsum_sm := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm l fun i _ => hsm i l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_sm
      have he_bd : |(e_out - ∑ i, e_sm i).coeffs l| ≤
          (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v (m - 1) + n * B_sm : ℕ) := by
        simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
        exact (abs_sub _ _).trans (add_le_add (hbd_out l) hsum_sm)
      have h1 := mul_le_mul_of_nonneg_left he_bd (Int.natCast_nonneg t)
      have h2 := mul_le_mul_of_nonneg_left hm_bd (Int.natCast_nonneg (q % t))
      have hqZ : 2 * ((t : ℤ) * ((mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v (m - 1) +
            n * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((2 ^ (m - 1) * (t - 1) : ℕ) : ℤ)) < (q : ℤ) := by
        exact_mod_cast hdec
      linarith)
  change SlotBatching.batchEquiv hm ζ hprim
    (BFV.decrypt t 0 ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩) row col = _
  rw [hdec', mapPoly_totalSumsPoly, BFV.castPoly_plainLift,
    batchEquiv_totalSumsPoly hm ζ hprim, RingEquiv.apply_symm_apply]

/-- Multi-key BFV 1-round smudged decryption of `mkTotalSum`: routes directly through
`BFV.decrypt_correct_int` (no extra `q % t` carry inside `t * (...)`). Guards `hq_decomp` by
`n ≠ 0 →` and derives `0 < q` from `hdec`. -/
theorem batchEquiv_mkTotalSum_bfvDecrypt {n m t q : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b ℓ B_ksk B_v B_sm : ℕ)
    (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (e_rot r i))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (swapKey i) (e_swap i))
    (he_swap : ∀ i j l, |(e_swap i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) •
      BFV.plainLift ((SlotBatching.batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v m + n * B_sm) +
      (q % t) * (2 ^ m * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ct' := mkTotalSum b ℓ rotKeys swapKey ct
    SlotBatching.batchEquiv hm ζ hprim
        (bfvDecrypt t ct' fun i => mkPartial 1 ct' i (s i) (e_sm i)) row col =
      ∑ r : Fin 2, ∑ c : Fin (2 ^ m / 2), u r c := by
  let g_sw := 2 * 2 ^ m - 1
  have hodd_sw : Odd g_sw := odd_two_mul_two_pow_sub_one m
  let m0 := (SlotBatching.batchEquiv hm ζ hprim).symm u
  let m_rs := totalSumsPoly m (m - 1) (BFV.plainLift m0)
  let m_int := m_rs + galoisAutomorph g_sw hodd_sw m_rs
  obtain ⟨e_out, hph_out, hbd_out⟩ := mkTotalSum_phase_and_noise_le hm b ℓ 1 B_ksk B_v
    (fun _ => by omega) hq_decomp s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot swapKey e_swap
    (by simpa only [Nat.cast_one, one_smul] using hswap) he_swap ct
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m0)) v
    (by simpa only [map_add, Nat.cast_one, one_smul] using hph) hv
  let ct' := mkTotalSum b ℓ rotKeys swapKey ct
  have hdec' := BFV.decrypt_correct_int (t := t) 0
    ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩ m_int (e_out - ∑ i, e_sm i)
    (by
      simp only [Ciphertext.phase, zero_mul, sub_zero, mkCombine_eq, Nat.cast_one, one_smul,
        ct', hph_out, ← mapPoly_totalSumsPoly, ← mapPoly_galoisAutomorph, map_add, map_sub, m_int]
      rw [show totalSumsPoly m (m - 1) ((BFV.delta q t : ℤ) • BFV.plainLift m0) =
          (BFV.delta q t : ℤ) • m_rs by
        simp only [totalSumsPoly_eq_sum, m_rs, Finset.smul_sum, galoisAutomorph_smul],
        galoisAutomorph_smul, ← map_add, ← smul_add]
      abel)
    (fun l => by
      have hm_bd := abs_totalSum_poly_le hm (BFV.abs_plainLift_le m0) l
      have hsum_sm := Negacyclic.abs_sum_coeffs_le Finset.univ e_sm l fun i _ => hsm i l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_sm
      have he_bd : |(e_out - ∑ i, e_sm i).coeffs l| ≤
          (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v m + n * B_sm : ℕ) := by
        simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul]
        exact (abs_sub _ _).trans (add_le_add (hbd_out l) hsum_sm)
      have h1' := mul_le_mul_of_nonneg_left he_bd (Int.natCast_nonneg t)
      have h2' := mul_le_mul_of_nonneg_left hm_bd (Int.natCast_nonneg (q % t))
      have hqZ : 2 * ((t : ℤ) * ((mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v m +
            n * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((2 ^ m * (t - 1) : ℕ) : ℤ)) < (q : ℤ) := by
        exact_mod_cast hdec
      linarith)
  change SlotBatching.batchEquiv hm ζ hprim
    (BFV.decrypt t 0 ⟨0, mkCombine ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i))⟩) row col = _
  rw [hdec', map_add, mapPoly_totalSumsPoly, mapPoly_galoisAutomorph,
    mapPoly_totalSumsPoly, BFV.castPoly_plainLift, map_add, Pi.add_apply, Pi.add_apply,
    batchEquiv_totalSumsPoly hm ζ hprim, SlotBatching.batchEquiv_galois_swap,
    batchEquiv_totalSumsPoly hm ζ hprim, RingEquiv.apply_symm_apply]
  fin_cases row <;> simp [Fin.sum_univ_two, add_comm]

/-! ### 3. Multi-Key Packed CKKS Approximate Slot Total Sums -/

/-- Approximate decryption error bound for `mkTotalSumsCt` (`k = m - 1`) in multi-key CKKS:
`(2 ^ (m - 1) * ε_m + 2 ^ m * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1) + n * B_sm))
/ Δ`. -/
@[expose] noncomputable def mkCKKSTotalSumsErr (n m b ℓ B_ksk B_in B_sm : ℕ) (ε_m Δ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (m - 1) * ε_m +
    ((2 ^ m : ℕ) : ℝ) *
      ((mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1) : ℝ) + (n : ℝ) * (B_sm : ℝ))) / Δ

/-- Multi-key CKKS approximate total-sum decryption bound: composes
`mkTotalSumsCt_phase_and_noise_le` (`k = m - 1`, `η = 1`), `canonicalEmbed_totalSumsPoly`, and
`mkCKKSDecrypt_approx_error_le` to recover `∑ j' : Fin (2 ^ m / 2), target j'` in every slot.
Guards `hq_decomp` by `1 < m → n ≠ 0 →` and derives `1 ≤ m` from `j` and `0 < q` from `hnowrap`. -/
theorem mkCKKSTotalSums_decrypt_error_le {n m q : ℕ} (b ℓ B_ksk B_in B_sm : ℕ)
    {Δ M ε_m : ℝ} (hΔ : 0 < Δ) (hq_decomp : 1 < m → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (e_rot r i))
    (he_rot : ∀ r i j' l, |(e_rot r i j').coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v_msg e_in : Negacyclic ℤ (2 ^ m))
    (target : Fin (2 ^ m / 2) → ℂ) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly (v_msg + e_in))
    (he_in : ∀ l : Fin (2 ^ m), |e_in.coeffs l| ≤ B_in)
    (hM : ∀ j' : Fin (2 ^ m / 2), ‖target j'‖ ≤ M)
    (hε : ∀ j' : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_msg j' - (Δ : ℂ) * target j'‖ ≤ ε_m)
    (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hnowrap : (2 : ℝ) ^ (m - 1) * (Δ * M + ε_m) +
        (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1) : ℝ) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ct' := mkTotalSumsCt b ℓ rotKeys ct
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
        (fun i => mkPartial 1 ct' i (s i) (e_sm i)) j -
        ∑ j' : Fin (2 ^ m / 2), target j'‖ ≤
      mkCKKSTotalSumsErr n m b ℓ B_ksk B_in B_sm ε_m Δ := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h => by
    subst h
    exact (Nat.not_lt_zero _ j.isLt).elim
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hk_iff : m - 1 ≠ 0 ↔ 1 < m := by omega
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, halfDim_pos hm⟩)
  have hε0 : 0 ≤ ε_m := (norm_nonneg _).trans (hε ⟨0, halfDim_pos hm⟩)
  have hq_pos : 0 < q := by
    have hhalf : (0 : ℝ) < (q : ℝ) / 2 := lt_of_le_of_lt (by positivity) hnowrap
    exact_mod_cast (by linarith : (0 : ℝ) < q)
  obtain ⟨e_out, hph_out, hbd_out⟩ := mkTotalSumsCt_phase_and_noise_le b ℓ 1 B_ksk B_in
    (fun _ _ => hq_pos) (fun h => hq_decomp (hk_iff.mp h)) s rotKeys e_rot
    (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot ct (castPoly v_msg) e_in
    (by simpa only [map_add, Nat.cast_one, one_smul] using hph) he_in
  let v_sum := totalSumsPoly m (m - 1) v_msg
  have hcard : 2 ^ m / 2 = 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, Nat.mul_div_cancel _ two_pos]
  have herr_sum :
      ‖embedInt hd v_sum j - (Δ : ℂ) * ∑ j' : Fin (2 ^ m / 2), target j'‖ ≤
        (2 : ℝ) ^ (m - 1) * ε_m := by
    have hemb : embedInt hd v_sum j = ∑ j' : Fin (2 ^ m / 2), embedInt hd v_msg j' := by
      simp only [v_sum, embedInt_apply, mapPoly_totalSumsPoly]
      exact canonicalEmbed_totalSumsPoly _ j
    rw [hemb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j' _ => hε j').trans_eq (by simp [hcard]))
  have herr_tot :
      ‖embedInt hd (v_sum + e_out) j - (Δ : ℂ) * ∑ j' : Fin (2 ^ m / 2), target j'‖ ≤
        (2 : ℝ) ^ (m - 1) * ε_m +
          ((2 ^ m : ℕ) : ℝ) * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_in (m - 1) : ℝ) := by
    rw [show embedInt hd (v_sum + e_out) j - (Δ : ℂ) * ∑ j' : Fin (2 ^ m / 2), target j' =
        (embedInt hd v_sum j - (Δ : ℂ) * ∑ j' : Fin (2 ^ m / 2), target j') +
          embedInt hd e_out j by
      simp only [map_add, Pi.add_apply]
      ring]
    exact (norm_add_le _ _).trans (add_le_add herr_sum (norm_embedInt_le hd e_out
      (fun l => by exact_mod_cast hbd_out l) j))
  have ha : ∀ i, |v_msg.coeffs i| ≤ (⌊Δ * M + ε_m⌋₊ : ℤ) := fun i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor (by
      simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using
        abs_coeffs_int_le_of_approx hm hΔ.le v_msg target hM hε i)
  have hdec := mkCKKSDecrypt_approx_error_le hd hΔ s _ (v_sum + e_out) e_sm
    (fun _ => ∑ j' : Fin (2 ^ m / 2), target j')
    (by rw [hph_out, Nat.cast_one, one_smul, ← mapPoly_totalSumsPoly, ← map_add])
    hsm (fun l => by
      have hv : |(v_sum.coeffs l : ℝ)| ≤ (2 : ℝ) ^ (m - 1) * (Δ * M + ε_m) := by
        have h1 : |(v_sum.coeffs l : ℝ)| ≤ ((2 ^ (m - 1) * ⌊Δ * M + ε_m⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast abs_totalSumsPoly_le (k := m - 1) ha l
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
      have he := (Int.cast_le (R := ℝ)).mpr (hbd_out l)
      rw [Int.cast_abs, Int.cast_natCast] at he
      rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      linarith [abs_add_le (v_sum.coeffs l : ℝ) (e_out.coeffs l : ℝ)]) j herr_tot
  exact hdec.trans_eq (by
    dsimp only [mkCKKSTotalSumsErr]
    ring)

/-! ### 4. Multi-Query Proper-Coalition Smudging Simulation -/

/-- Multi-query proper-coalition smudging simulation for `mkTotalSumsCt`: for any proper corrupt
coalition `C ≠ Finset.univ` and `Q` ciphertexts with phases `msgs r + castPoly (η • e_in r)` and
`‖e_in r‖_∞ ≤ B_in r`, the combined transcripts of their `k`-step aggregated outputs stay within
`CloseTo` distance `∑ r, (2 ^ m * mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk (B_in r) k) /
(2 * B_sm + 1)`. Key and `hC` premises are guarded by `Q ≠ 0 →`; modulus premises are guarded by
`Q ≠ 0 → k ≠ 0 → n ≠ 0 →`. -/
theorem mkTotalSums_multiCombine_closeTo_of_ne_univ {n m q k Q B_sm : ℕ} (b ℓ η B_ksk : ℕ)
    (hq_pos : Q ≠ 0 → k ≠ 0 → n ≠ 0 → 0 < q)
    (hq_decomp : Q ≠ 0 → k ≠ 0 → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin k → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : Q ≠ 0 → ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (η : ℤ) • e_rot r i j))
    (he_rot : Q ≠ 0 → ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (cts : Fin Q → MKCiphertext n (2 ^ m) q) (msgs : Fin Q → Negacyclic (ZMod q) (2 ^ m))
    (e_in : Fin Q → Negacyclic ℤ (2 ^ m)) (B_in : Fin Q → ℕ)
    (hphase : ∀ r : Fin Q, (cts r).phase s = msgs r + castPoly ((η : ℤ) • e_in r))
    (he_in : ∀ r : Fin Q, ∀ l : Fin (2 ^ m), |(e_in r).coeffs l| ≤ B_in r)
    (C : Finset (Fin n)) (hC : Q ≠ 0 → C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal η B_sm (fun r => mkTotalSumsCt b ℓ rotKeys (cts r)) s C)
      (mkMultiCombineSim η B_sm (fun r => totalSumsPoly m k (msgs r)) C)
      ((∑ r : Fin Q,
        (((2 ^ m * mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk (B_in r) k : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have heq : mkMultiCombineReal η B_sm (fun r => mkTotalSumsCt b ℓ rotKeys (cts r)) s C =
        mkMultiCombineSim η B_sm (fun r => totalSumsPoly m k (msgs r)) C :=
      PMF.ext fun x => by
        simp only [mkMultiCombineReal, mkMultiCombineSim, PMF.piFin_apply,
          Finset.univ_eq_empty, Finset.prod_empty]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, heq]
    exact CloseTo.refl _
  · have hQ0 : Q ≠ 0 := hQ.ne'
    have hstep (r : Fin Q) := mkTotalSumsCt_phase_and_noise_le b ℓ η B_ksk (B_in r)
      (hq_pos hQ0) (hq_decomp hQ0) s rotKeys e_rot (hrot hQ0) (he_rot hQ0)
      (cts r) (msgs r) (e_in r) (hphase r) (he_in r)
    choose e_out hph_out hbd_out using hstep
    exact mkMultiCombine_closeTo_of_ne_univ η
      (fun r => mkTotalSumsCt b ℓ rotKeys (cts r)) s
      (fun r => totalSumsPoly m k (msgs r)) e_out
      (fun r => mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk (B_in r) k) hph_out hbd_out C (hC hQ0)

/-! ### 5. Witnesses and Boundary Checks -/

-- W1: 2-party Multi-Key BGV row sum (`mkTotalSumsCt`) and `mkTotalSum` on a `2 × 4` CRT matrix at
-- `m = 3, d = 8, t = 17, ζ = 3, q = 2 ^ 24` with distinct row sums `6` and `8` (total sum `14`),
-- distinct nonzero secrets, and nonzero input/key/smudging errors.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 24
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 3) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0],
        Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0]]
    let A : Fin 2 → Fin (2 ^ 3 / 2) → ZMod 17 := ![![1, 2, 0, 3], ![4, 1, 2, 1]]
    let mA := (SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim).symm A
    let rotKeys : Fin (3 - 1) → Fin 2 → KeySwitchKey (2 ^ 3) q 24 := fun r i =>
      kskEncrypt 1 (s i)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (s i))
        (fun _ => Negacyclic.ofCoeffs ![1, 0, 1, 0, 0, 0, 0, 0]) (fun _ => (17 : ℤ) • 1)
    let swapKey : Fin 2 → KeySwitchKey (2 ^ 3) q 24 := fun i =>
      kskEncrypt 1 (s i)
        (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) (s i))
        (fun _ => Negacyclic.ofCoeffs ![0, 1, 1, 0, 0, 0, 0, 0]) (fun _ => (17 : ℤ) • 1)
    let msk : Fin 2 → Negacyclic (ZMod q) (2 ^ 3) :=
      ![Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0],
        Negacyclic.ofCoeffs ![2, 0, 1, 0, 0, 0, 0, 0]]
    let ct : MKCiphertext 2 (2 ^ 3) q :=
      ⟨msk, castPoly (centerLiftPoly mA + (17 : ℤ) • 1) + ∑ i : Fin 2, msk i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 3) := ![1, -1]
    let ctRow := mkTotalSumsCt 1 24 rotKeys ct
    let ctTot := mkTotalSum 1 24 rotKeys swapKey ct
    s 0 ≠ s 1 ∧
      (∑ c : Fin (2 ^ 3 / 2), A 0 c) ≠ (∑ c : Fin (2 ^ 3 / 2), A 1 c) ∧
      (∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bgvDecrypt 17 ctRow fun i => mkPartial 17 ctRow i (s i) (e_sm i)) row col =
          ∑ c : Fin (2 ^ 3 / 2), A row c) ∧
      (∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bgvDecrypt 17 ctTot fun i => mkPartial 17 ctTot i (s i) (e_sm i)) row col =
          ∑ r : Fin 2, ∑ c : Fin (2 ^ 3 / 2), A r c) := by
  intro _ hprim q s A mA rotKeys swapKey msk ct e_sm ctRow ctTot
  have h1_bd : ∀ i : Fin 8, |(1 : Negacyclic ℤ 8).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hv_bd : ∀ r : Fin 8, |(centerLiftPoly mA + (17 : ℤ) • (1 : Negacyclic ℤ 8)).coeffs r| ≤
      (25 : ℕ) := fun r => (BGV.abs_encrypt_phase_le mA h1_bd r).trans (by decide)
  have hph : ct.phase s = castPoly (centerLiftPoly mA + (17 : ℤ) • 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hmu : castPoly (q := 17) (centerLiftPoly mA + (17 : ℤ) • 1) = mA := by
    rw [map_add, castPoly_centerLiftPoly, show castPoly (q := 17) ((17 : ℤ) • (1 : Negacyclic ℤ _))
      = 0 from castPoly_smul_self 1, add_zero]
  refine ⟨by decide, by decide, fun row col => ?_, fun row col => ?_⟩
  · exact batchEquiv_mkRowSum_bgvDecrypt (m := 3) (t := 17) (q := q) (by decide) 3 hprim
      1 24 1 25 1 (fun _ _ => by decide) s rotKeys (fun _ _ _ => 1)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => h1_bd) ct _ A e_sm
      hph hmu hv_bd hsm_bd (by norm_num [mkAutomorphNoiseBound, q]) row col
  · exact batchEquiv_mkTotalSum_bgvDecrypt (m := 3) (t := 17) (q := q) (by decide) 3 hprim
      1 24 1 25 1 (fun _ => by decide) s rotKeys (fun _ _ _ => 1)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => h1_bd) swapKey (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct _ A e_sm
      hph hmu hv_bd hsm_bd (by norm_num [mkAutomorphNoiseBound, q]) row col

-- W2: 2-party Multi-Key BFV row sum (`mkTotalSumsCt`) and `mkTotalSum` on the same `2 × 4` CRT
-- matrix at `m = 3, d = 8, t = 17, ζ = 3, q = 2 ^ 24` (`q % 17 ≠ 0`).
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let q : ℕ := 2 ^ 24
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 3) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0],
        Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0]]
    let A : Fin 2 → Fin (2 ^ 3 / 2) → ZMod 17 := ![![1, 2, 0, 3], ![4, 1, 2, 1]]
    let mA := (SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim).symm A
    let rotKeys : Fin (3 - 1) → Fin 2 → KeySwitchKey (2 ^ 3) q 24 := fun r i =>
      kskEncrypt 1 (s i)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 3))
          (odd_powMod_five 3 (2 ^ r.val)) (s i))
        (fun _ => Negacyclic.ofCoeffs ![1, 0, 1, 0, 0, 0, 0, 0]) (fun _ => 1)
    let swapKey : Fin 2 → KeySwitchKey (2 ^ 3) q 24 := fun i =>
      kskEncrypt 1 (s i)
        (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) (s i))
        (fun _ => Negacyclic.ofCoeffs ![0, 1, 1, 0, 0, 0, 0, 0]) (fun _ => 1)
    let msk : Fin 2 → Negacyclic (ZMod q) (2 ^ 3) :=
      ![Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0],
        Negacyclic.ofCoeffs ![2, 0, 1, 0, 0, 0, 0, 0]]
    let ct : MKCiphertext 2 (2 ^ 3) q :=
      ⟨msk, castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) + ∑ i : Fin 2, msk i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 3) := ![1, -1]
    let ctRow := mkTotalSumsCt 1 24 rotKeys ct
    let ctTot := mkTotalSum 1 24 rotKeys swapKey ct
    q % 17 ≠ 0 ∧ s 0 ≠ s 1 ∧
      (∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bfvDecrypt 17 ctRow fun i => mkPartial 1 ctRow i (s i) (e_sm i)) row col =
          ∑ c : Fin (2 ^ 3 / 2), A row c) ∧
      (∀ row col, SlotBatching.batchEquiv (m := 3) (by decide) 3 hprim
        (bfvDecrypt 17 ctTot fun i => mkPartial 1 ctTot i (s i) (e_sm i)) row col =
          ∑ r : Fin 2, ∑ c : Fin (2 ^ 3 / 2), A r c) := by
  intro _ hprim q s A mA rotKeys swapKey msk ct e_sm ctRow ctTot
  have h1_bd : ∀ i : Fin 8, |(1 : Negacyclic ℤ 8).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hph : ct.phase s = castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, by decide, fun row col => ?_, fun row col => ?_⟩
  · exact batchEquiv_mkRowSum_bfvDecrypt (m := 3) (t := 17) (q := q) (by decide) 3 hprim
      1 24 1 1 1 (fun _ _ => by decide) s rotKeys (fun _ _ _ => 1)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => h1_bd) ct A 1 e_sm
      hph h1_bd hsm_bd (by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q]) row col
  · exact batchEquiv_mkTotalSum_bfvDecrypt (m := 3) (t := 17) (q := q) (by decide) 3 hprim
      1 24 1 1 1 (fun _ => by decide) s rotKeys (fun _ _ _ => 1)
      (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => h1_bd) swapKey (fun _ _ => 1)
      (fun _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ => h1_bd) ct A 1 e_sm
      hph h1_bd hsm_bd (by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q]) row col

-- W3: 2-party Multi-Key CKKS slot total sum at `m = 2, d = 4, q = 2 ^ 34, Δ = 2 ^ 20` on
-- `z = ![3, -1]` (recovering `2` within `< 1 / 100`), plus `Q = 1` proper-coalition smudging
-- `CloseTo` bound `< 1` for `C = {0}` at `B_sm = 2000`.
private example :
    let q : ℕ := 2 ^ 34
    let Δ : ℝ := 2 ^ 20
    let z : Fin (2 ^ 2 / 2) → ℂ := ![3, -1]
    let s : Fin 2 → Negacyclic (ZMod q) (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![0, 1, 0, 0], Negacyclic.ofCoeffs ![1, 1, 0, 0]]
    let rotKeys : Fin (2 - 1) → Fin 2 → KeySwitchKey (2 ^ 2) q 34 := fun r i =>
      kskEncrypt 1 (s i)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ r.val)) (s i))
        (fun _ => Negacyclic.ofCoeffs ![1, 2, 0, 0]) (fun _ => 1)
    let v_msg : Negacyclic ℤ (2 ^ 2) := encode (m := 2) (by decide) Δ z
    let ct : MKCiphertext 2 (2 ^ 2) q :=
      ⟨![Negacyclic.ofCoeffs ![1, 2, 0, 0], Negacyclic.ofCoeffs ![2, 0, 1, 0]],
        castPoly (v_msg + 1) + ∑ i : Fin 2, (![Negacyclic.ofCoeffs ![1, 2, 0, 0],
          Negacyclic.ofCoeffs ![2, 0, 1, 0]] : Fin 2 → Negacyclic (ZMod q) (2 ^ 2)) i * s i⟩
    let e_sm : Fin 2 → Negacyclic ℤ (2 ^ 2) := ![1, -1]
    let ctSum := mkTotalSumsCt 1 34 rotKeys ct
    s 0 ≠ s 1 ∧
      (∀ j : Fin (2 ^ 2 / 2),
        ‖mkCKKSDecrypt (pow_ne_zero 2 two_ne_zero) Δ ctSum
            (fun i => mkPartial 1 ctSum i (s i) (e_sm i)) j - ∑ j', z j'‖ < 1 / 100) ∧
      ((∑ _r : Fin 1, (((4 * mkTotalSumsNoiseBound 2 4 1 34 1 1 1 : ℕ) : ℝ≥0) /
        (2 * 2000 + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0) < 1 ∧
        CloseTo (mkMultiCombineReal 1 2000 (fun _ : Fin 1 => ctSum) s {0})
          (mkMultiCombineSim 1 2000 (fun _ : Fin 1 => totalSumsPoly 2 1 (castPoly v_msg)) {0})
          (∑ _r : Fin 1, (((4 * mkTotalSumsNoiseBound 2 4 1 34 1 1 1 : ℕ) : ℝ≥0) /
            (2 * 2000 + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  intro q Δ z s rotKeys v_msg ct e_sm ctSum
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hsm_bd : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℕ) := fun i r => by
    fin_cases i <;> fin_cases r <;> decide
  have hph : ct.phase s = castPoly (v_msg + 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, fun j => ?_, by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound], ?_⟩
  · have hle := mkCKKSTotalSums_decrypt_error_le (n := 2) (m := 2) (q := q) 1 34 1 1 1
      (Δ := Δ) (M := 3) (ε_m := 2) (by norm_num [Δ]) (fun _ _ => by decide)
      s rotKeys (fun _ _ _ => 1) (fun _ _ => isKSK_kskEncrypt 1 _ _ _ _) (fun _ _ _ => h1_bd)
      ct v_msg 1 z e_sm hph h1_bd
      (show ∀ r : Fin 2, ‖(![3, -1] : Fin 2 → ℂ) r‖ ≤ 3 from fun r => by fin_cases r <;> norm_num)
      (fun r => (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ z r).trans (by norm_num))
      hsm_bd (by norm_num [Δ, mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q]) j
    exact hle.trans_lt (by norm_num [Δ, mkCKKSTotalSumsErr, mkTotalSumsNoiseBound,
      mkAutomorphNoiseBound])
  · exact mkTotalSums_multiCombine_closeTo_of_ne_univ (n := 2) (m := 2) (q := q) (k := 1)
      (Q := 1) (B_sm := 2000) 1 34 1 1 (fun _ _ _ => by decide) (fun _ _ _ => by decide)
      s rotKeys (fun _ _ _ => 1)
      (fun _ _ _ => by simpa only [Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ => h1_bd)
      (fun _ => ct) (fun _ => castPoly v_msg) (fun _ => 1) (fun _ => 1)
      (fun _ => by simpa only [map_add, Nat.cast_one, one_smul] using hph)
      (fun _ => h1_bd) {0} (fun _ => by decide)

-- W4: Boundary checks at `k = 0`, `n = 0`, and `Q = 0` (`q = 0, b = 0, ℓ = 0`, universal keys).
private example :
    ∀ (ct2 : MKCiphertext 2 4 0) (ct0 : MKCiphertext 0 4 0)
      (rot2 : Fin 0 → Fin 2 → KeySwitchKey 4 0 0)
      (rot0 : Fin 2 → Fin 0 → KeySwitchKey 4 0 0)
      (cts : Fin 0 → MKCiphertext 2 4 0) (msgs : Fin 0 → Negacyclic (ZMod 0) 4)
      (s2 : Fin 2 → Negacyclic (ZMod 0) 4) (rK : Fin 2 → Fin 2 → KeySwitchKey 4 0 0)
      (_ : Fin 2 → Fin 2 → Fin 0 → Negacyclic ℤ 4),
      (∃ e : Negacyclic ℤ 4,
        (mkTotalSumsCt (m := 2) 0 0 rot2 ct2).phase s2 =
          totalSumsPoly 2 0 (ct2.phase s2) + castPoly ((1 : ℤ) • e) ∧
        ∀ l, |e.coeffs l| ≤ 0) ∧
      (∃ e : Negacyclic ℤ 4,
        (mkTotalSumsCt (m := 2) 0 0 rot0 ct0).phase Fin.elim0 =
          totalSumsPoly 2 2 (ct0.phase Fin.elim0) + castPoly ((1 : ℤ) • e) ∧
        ∀ l, |e.coeffs l| ≤ 0) ∧
      CloseTo
        (mkMultiCombineReal 1 0 (fun r => mkTotalSumsCt (m := 2) 0 0 rK (cts r)) s2 Finset.univ)
        (mkMultiCombineSim 1 0 (fun r => totalSumsPoly 2 2 (msgs r)) Finset.univ)
        0 := fun ct2 ct0 rot2 rot0 cts msgs s2 rK e_r =>
  ⟨by obtain ⟨e, hp, hb⟩ := mkTotalSumsCt_phase_and_noise_le (n := 2) (m := 2) (q := 0) (k := 0)
        0 0 1 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) s2 rot2 (fun r => r.elim0)
        (fun r => r.elim0) (fun r => r.elim0) ct2 (ct2.phase s2) 0 (by simp) (fun _ => by simp)
      exact ⟨e, by simpa only [Nat.cast_one] using hp, fun l => by
        simpa only [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, zero_mul, mul_zero, add_zero,
          Nat.cast_zero] using hb l⟩,
   by obtain ⟨e, hp, hb⟩ := mkTotalSumsCt_phase_and_noise_le (n := 0) (m := 2) (q := 0) (k := 2)
        0 0 1 0 0 (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) Fin.elim0 rot0
        (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0) ct0 (ct0.phase Fin.elim0) 0
        (by simp) (fun _ => by simp)
      exact ⟨e, by simpa only [Nat.cast_one] using hp, fun l => by
        simpa only [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, zero_mul, mul_zero, add_zero,
          Nat.cast_zero] using hb l⟩,
   by simpa only [Finset.univ_eq_empty, Finset.sum_empty, ENNReal.coe_zero]
      using mkTotalSums_multiCombine_closeTo_of_ne_univ (n := 2) (m := 2) (q := 0) (k := 2)
        (Q := 0) (B_sm := 0) 0 0 1 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        s2 rK e_r (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        cts msgs (fun r => r.elim0) (fun _ => 0) (fun r => r.elim0) (fun r => r.elim0)
        Finset.univ (fun h => (h rfl).elim)⟩

end Cslib.Crypto.RLWE.MultiKey
