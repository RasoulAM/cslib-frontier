/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Conv2D
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinear
public import CslibFrontier.Init

import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packed Multi-Key BGV, BFV, and CKKS 2D Convolution

Formalizes non-interactive multi-key depth-0 plaintext-kernel one-sided (bottom/right) zero-padded
2D cross-correlation (standard ML "convolution") over `MKCiphertext n (2 ^ m) q` for packed BGV,
BFV, and CKKS, reusing `SlotBatching.pack2D`, `SlotBatching.conv2DZeroPad`,
`SlotBatching.conv2DMaskSlots`, `SlotBatching.conv2DMask`, `SlotBatching.conv2DPlainPoly`,
`SlotBatching.batchEquiv_conv2DPlainPoly`, `SlotBatching.slotConv2DActiveCount`,
`SlotBatching.conv2DPlainPoly_{map,add,zsmul}`, `SlotBatching.abs_conv2DPlainPoly_le`,
`SlotBatching.sum_active_nz_const`, `SlotBatching.active_count_gt_one`,
`CKKS.norm_conv2DZeroPad_le`, `CKKS.embedInt_conv2DPlainPoly_approx_le`,
`CKKS.ckksConv2DApproxErrBound`, `MultiKey.mkRotStep`,
`MultiKey.mkAutomorphNoiseBound`, `MultiKey.mkCKKSDecrypt_approx_error_le`, and
`MultiKey.mkMultiCombine_closeTo_of_ne_univ` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [SmartVercauteren2014]):

1. **Materialized multi-key 2D convolution (`mkSlotConv2D`, `mkSlotConv2DNoise`,
   `mkSlotConv2D_phase_and_noise_le`)**: short-circuits empty kernels or empty grids
   (`slotConv2DActiveCount H W kH kW = 0`), materializes the input ciphertext once, iterates over
   the `min kH H * min kW W` active offsets using `MultiKey.mkRotStep` (skipping key switching at
   offset `(0, 0)`) and `MKCiphertext.mulConst`, and tabulates the output masks and body via
   `Vector` and `RLWE.materializePoly`. All active modulus, key, and mask hypotheses are guarded
   sharply on active nonzero offsets.
2. **Scheme endpoints (`mkSlotConv2D_bgvDecrypt_eq`, `batchEquiv_mkSlotConv2D_bgvDecrypt`,
   `mkSlotConv2D_bfvDecrypt_eq`, `batchEquiv_mkSlotConv2D_bfvDecrypt`, `mkSlotConv2DCkksErr`,
   `mkSlotConv2D_ckksDecrypt_error_le`)**: 1-round smudged partial decryption for packed BGV
   (`η = t`, raw-message for all `t : ℕ` plus packed CRT endpoint), BFV (`η = 1` via
   `MultiKey.bfvDecrypt_correct_int`, with no spurious `t * (q % t)` cross term), and CKKS (`η = 1`
   reusing `CKKS.embedInt_conv2DPlainPoly_approx_le`, `CKKS.norm_conv2DZeroPad_le`, and
   `CKKS.ckksConv2DApproxErrBound`).
3. **Multi-query proper-coalition smudging simulation
   (`mkSlotConv2D_multiCombine_closeTo_of_ne_univ`)**: composes `mkSlotConv2D_phase_and_noise_le`
   with `MultiKey.mkMultiCombine_closeTo_of_ne_univ` for any `C ≠ Finset.univ`, handling `Q = 0`
   via `CloseTo.piFin_sum`.

## Scope

* All results are deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` bounds and non-adaptive
  statistical smudging bounds over `MKCiphertext n (2 ^ m) q` (zero relinearization keys,
  multiplicative depth `0`, `min kH H * min kW W - 1` nonzero per-party rotations); simulation
  covers the combined `mkCombine` output plus `C`'s smudging coins rather than individual honest
  partial shares. No asymptotic runtime certificate is claimed.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2D.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Conv2D.lean` (single-key packed 2D convolution),
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean` (multi-key BSGS linear
  transforms), and `MultiKey.mkSparseDiagLinear`
  (`CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMul.lean`, `η = 1`, indexed by
  `Finset (Fin (2 ^ m / 2))` rather than arbitrary `H, W` and 2D `Fin kH → Fin kW` masks/keys).
* Multi-channel strided layers, circular convolution, probabilistic noise tails, RNS variants,
  and computational RLWE security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D`: materialized depth-0 multi-key 2D convolution.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DNoise`: worst-case `ℓ_∞` key-switching noise bound.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2DCkksErr`: canonical-embedding error bound for smudged
  multi-key CKKS 2D convolution.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D_phase_and_noise_le`: unified `η`-scaled phase and
  `ℓ_∞` key-switching noise bound for `mkSlotConv2D`.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D_bgvDecrypt_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D_bfvDecrypt_eq`: raw-message 1-round smudged multi-key
  BGV and BFV 2D convolution decryption.
* `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkSlotConv2D_bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.batchEquiv_mkSlotConv2D_bfvDecrypt`: exact 1-round smudged packed
  multi-key BGV and BFV 2D convolution decryption.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D_ckksDecrypt_error_le`: 1-round smudged packed
  multi-key CKKS 2D convolution decryption error bound.
* `Cslib.Crypto.RLWE.MultiKey.mkSlotConv2D_multiCombine_closeTo_of_ne_univ`: `Q`-query
  proper-coalition smudging simulation for `mkSlotConv2D`.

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
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.SlotBatching
open Cslib.Probability
open scoped NNReal

/-! ### 1. Materialized Multi-Key 2D Convolution and Noise Bound -/

/-- Worst-case `ℓ_∞` key-switching noise bound for `mkSlotConv2D` (zero when
`slotConv2DActiveCount H W kH kW ≤ 1` or `n = 0`). -/
@[expose] def mkSlotConv2DNoise (n d b ℓ B_ksk B_mask H W kH kW : ℕ) : ℕ :=
  (slotConv2DActiveCount H W kH kW - 1) * (d * B_mask * mkAutomorphNoiseBound n d b ℓ B_ksk)

/-- Depth-0 materialized multi-key zero-padded 2D cross-correlation on packed ciphertexts:
short-circuits empty kernels or empty grids (`slotConv2DActiveCount H W kH kW = 0`), materializes
the input ciphertext once, iterates over the `min kH H * min kW W` active offsets via `mkRotStep`
(skipping key switching at offset `(0, 0)`) and `MKCiphertext.mulConst`, and tabulates output
masks and body via `Vector` and `RLWE.materializePoly`. -/
@[expose] def mkSlotConv2D {n m q kH kW : ℕ} (b ℓ H W : ℕ)
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) : MKCiphertext n (2 ^ m) q :=
  if h0 : slotConv2DActiveCount H W kH kW = 0 then ⟨fun _ => 0, 0⟩
  else
    let ctMasks : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
      Vector.ofFn fun p => materializePoly (ct.masks p)
    let ctMat : MKCiphertext n (2 ^ m) q := ⟨fun p => ctMasks[p.val], materializePoly ct.body⟩
    let hpos := Nat.mul_ne_zero_iff.mp h0
    let terms : Vector (MKCiphertext n (2 ^ m) q) (min kH H * min kW W) :=
      Vector.ofFn fun idx =>
        let dr : Fin kH := ⟨idx.val / min kW W,
          lt_of_lt_of_le (Nat.div_lt_of_lt_mul (Nat.mul_comm (min kH H) (min kW W) ▸ idx.isLt))
            (min_le_left kH H)⟩
        let dc : Fin kW := ⟨idx.val % min kW W,
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hpos.2)) (min_le_left kW W)⟩
        let p : Negacyclic (ZMod q) (2 ^ m) := materializePoly (castPoly (mask dr dc))
        let rot := mkRotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ctMat
        let sc := rot.mulConst p
        let scMasks : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
          Vector.ofFn fun i => materializePoly (sc.masks i)
        ⟨fun i => scMasks[i.val], materializePoly sc.body⟩
    let outMasks : Vector (Negacyclic (ZMod q) (2 ^ m)) n :=
      Vector.ofFn fun i =>
        materializePoly (∑ idx : Fin (min kH H * min kW W), terms[idx.val].masks i)
    ⟨fun i => outMasks[i.val],
      materializePoly (∑ idx : Fin (min kH H * min kW W), terms[idx.val].body)⟩

/-! ### 2. Private Active-Sum and Phase Helpers -/

private theorem sum_active_eq_sum_fin {M : Type*} [AddCommMonoid M] (H W kH kW : ℕ)
    (f : Fin kH → Fin kW → M) :
    (∑ idx : Fin (min kH H * min kW W),
      f ⟨idx.val / min kW W, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
          simpa only [Nat.mul_comm] using idx.isLt)) (min_le_left kH H)⟩
        ⟨idx.val % min kW W, lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have := idx.isLt
          simp [h] at this)) (min_le_left kW W)⟩) =
      ∑ dr : Fin kH, ∑ dc : Fin kW, if dr.val < H ∧ dc.val < W then f dr dc else 0 := by
  have hmin {K B : ℕ} (h : Fin K → M) :
      (∑ i : Fin (min K B), h ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩) =
        ∑ i : Fin K, if i.val < B then h i else 0 := by
    rw [← Fin.sum_ite_lt_eq_sum_fin (min_le_left K B) h]
    exact Finset.sum_congr rfl fun i _ => if_congr (by simp [lt_min_iff, i.isLt]) rfl rfl
  rw [show (∑ idx : Fin (min kH H * min kW W),
      f ⟨idx.val / min kW W, _⟩ ⟨idx.val % min kW W, _⟩) =
      ∑ dr : Fin (min kH H), ∑ dc : Fin (min kW W),
        f ⟨dr.val, lt_of_lt_of_le dr.isLt (min_le_left _ _)⟩
          ⟨dc.val, lt_of_lt_of_le dc.isLt (min_le_left _ _)⟩ by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl]
  simp_rw [hmin (K := kW) (B := W)]
  rw [hmin (K := kH) (B := H) (fun dr => ∑ dc : Fin kW, if dc.val < W then f dr dc else 0)]
  exact Finset.sum_congr rfl fun dr _ => by by_cases h : dr.val < H <;> simp [h]

private theorem phase_mkSlotConv2D_sum {n m q kH kW : ℕ} (b ℓ H W : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (ct : MKCiphertext n (2 ^ m) q) :
    (mkSlotConv2D b ℓ H W rotKeys mask ct).phase s =
      ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then
          ((mkRotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct).mulConst
            (castPoly (mask dr dc))).phase s
        else 0 := by
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · rw [mkSlotConv2D, dite_eq_left h0]
    simp only [MKCiphertext.phase, zero_mul, Finset.sum_const_zero, sub_self]
    exact (Finset.sum_eq_zero fun dr _ => Finset.sum_eq_zero fun dc _ =>
      ite_eq_right fun h => by
        unfold slotConv2DActiveCount at h0
        have := Nat.mul_pos (lt_min (Nat.zero_lt_of_lt dr.isLt) (Nat.zero_lt_of_lt h.1))
          (lt_min (Nat.zero_lt_of_lt dc.isLt) (Nat.zero_lt_of_lt h.2))
        omega).symm
  · have heq : (mkSlotConv2D b ℓ H W rotKeys mask ct).phase s =
        ∑ idx : Fin (min kH H * min kW W),
          ((mkRotStep b ℓ
            ((idx.val / min kW W) * W + idx.val % min kW W)
            (rotKeys ⟨idx.val / min kW W, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
              simpa only [Nat.mul_comm] using idx.isLt)) (min_le_left kH H)⟩
              ⟨idx.val % min kW W, lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero
                (Nat.mul_ne_zero_iff.mp h0).2)) (min_le_left kW W)⟩) ct).mulConst
            (castPoly (mask
              ⟨idx.val / min kW W, lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by
                simpa only [Nat.mul_comm] using idx.isLt)) (min_le_left kH H)⟩
              ⟨idx.val % min kW W, lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero
                (Nat.mul_ne_zero_iff.mp h0).2)) (min_le_left kW W)⟩))).phase s := by
      simp only [mkSlotConv2D, h0, ↓reduceDIte, MKCiphertext.phase, materializePoly_eq,
        Vector.getElem_ofFn, Fin.eta, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact heq.trans (sum_active_eq_sum_fin H W kH kW fun dr dc =>
      ((mkRotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct).mulConst
        (castPoly (mask dr dc))).phase s)

private theorem conv2DPlainPoly_eq_zero_of_active_zero {R : Type*} [CommRing R] {m H W kH kW : ℕ}
    (mask : Fin kH → Fin kW → Negacyclic R (2 ^ m)) (v : Negacyclic R (2 ^ m))
    (h0 : slotConv2DActiveCount H W kH kW = 0) : conv2DPlainPoly H W mask v = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) h0

/-! ### 3. Core Phase/Noise Bound and Packed BGV/BFV/CKKS Endpoints -/

/-- Unified `η`-scaled phase and worst-case `ℓ_∞` key-switching noise bound for `mkSlotConv2D`:
quantifies `hksk`, `he_ksk`, and `hmask` directly over active nonzero shifts (with `n ≠ 0 →` on
`hmask`), guards `hq_pos` and
`hq_decomp` by `n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW →`, and guards `hph` by
`slotConv2DActiveCount H W kH kW ≠ 0 →`. -/
theorem mkSlotConv2D_phase_and_noise_le {n m q b ℓ η B_ksk B_mask H W kH kW : ℕ}
    (hq_pos : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → 0 < q)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) fun k => (η : ℤ) • e_ksk dr dc p k)
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : n ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (ct : MKCiphertext n (2 ^ m) q) (w : Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly w) :
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (mkSlotConv2D b ℓ H W rotKeys mask ct).phase s =
        castPoly (conv2DPlainPoly H W mask w + (η : ℤ) • e_ks) ∧
      ∀ l : Fin (2 ^ m),
        |e_ks.coeffs l| ≤ mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW := by
  set c_term := 2 ^ m * B_mask * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk
  have hterm (dr : Fin kH) (dc : Fin kW) : ∃ e : Negacyclic ℤ (2 ^ m),
      (if dr.val < H ∧ dc.val < W then
        ((mkRotStep b ℓ (dr.val * W + dc.val) (rotKeys dr dc) ct).mulConst
          (castPoly (mask dr dc))).phase s
      else 0) =
        castPoly ((if dr.val < H ∧ dc.val < W then
            mask dr dc * galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) w
          else 0) + (η : ℤ) • e) ∧
      ∀ l : Fin (2 ^ m), |e.coeffs l| ≤
        ((if dr.val < H ∧ dc.val < W then
            if dr.val * W + dc.val = 0 then 0 else c_term else 0 : ℕ) : ℤ) := by
    by_cases hact : dr.val < H ∧ dc.val < W
    · have hne0 : slotConv2DActiveCount H W kH kW ≠ 0 := by
        unfold slotConv2DActiveCount
        exact Nat.mul_ne_zero (by omega) (by omega)
      obtain ⟨er, hpr, her0, her⟩ := mkRotStep_phase_eq b ℓ η B_ksk (dr.val * W + dc.val)
        (fun hn hnz => hq_pos hn (active_count_gt_one dr dc hact.1 hact.2 hnz))
        (fun hn hnz => hq_decomp hn (active_count_gt_one dr dc hact.1 hact.2 hnz))
        s (rotKeys dr dc) (e_ksk dr dc) (hksk dr dc hact) (he_ksk dr dc hact) ct
      refine ⟨-(mask dr dc * er), ?_, fun l => ?_⟩
      · simp only [hact, and_self, ↓reduceIte, MKCiphertext.phase_mulConst, hpr, hph hne0,
          ← mapPoly_galoisAutomorph, smul_neg, sub_eq_add_neg, map_add, map_neg, map_mul,
          mul_add, mul_neg]
        rw [show (mapPoly (Int.castRingHom (ZMod q)))
            ((galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five)) w) =
            castPoly ((galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five)) w) from rfl,
          ← map_mul, ← mul_smul_comm]
        exact congrArg _ (congrArg Neg.neg
          (map_mul (mapPoly (Int.castRingHom (ZMod q))) _ _).symm)
      · rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
        by_cases hnz : dr.val * W + dc.val = 0
        · simp [hact, hnz, her0 (Or.inr hnz)]
        · by_cases hn : n = 0
          · simp only [hact, hnz, ↓reduceIte, her0 (Or.inl hn), mul_zero, Negacyclic.coeffs_zero,
              Pi.zero_apply, abs_zero, Nat.cast_nonneg]
          · simp only [hact, hnz, ↓reduceIte]
            exact Negacyclic.abs_mul_coeffs_le (hmask hn dr dc hact hnz)
              (fun i => by simpa only [hnz, ↓reduceIte] using her i) l
    · exact ⟨0, by simp [hact], fun _ => by simp [hact]⟩
  choose e he_ph he_bd using hterm
  refine ⟨∑ dr : Fin kH, ∑ dc : Fin kW, e dr dc, ?_, fun l => ?_⟩
  · rw [phase_mkSlotConv2D_sum]
    simp only [conv2DPlainPoly, he_ph, map_add, map_sum, Finset.smul_sum, Finset.sum_add_distrib]
  · rw [mkSlotConv2DNoise, ← sum_active_nz_const H W kH kW c_term, Nat.cast_sum]
    exact Negacyclic.abs_sum_coeffs_le Finset.univ (fun dr => ∑ dc : Fin kW, e dr dc) l fun dr _ =>
      by simpa only [Nat.cast_sum] using
        Negacyclic.abs_sum_coeffs_le Finset.univ (fun dc => e dr dc) l fun dc _ => he_bd dr dc l

/-- Raw-message 1-round smudged multi-key BGV decryption after `mkSlotConv2D` for arbitrary `mask`
bounded by `B_mask` and all `m, t : ℕ`, deriving `0 < q` from `hdec`. -/
theorem mkSlotConv2D_bgvDecrypt_eq {n m t q b ℓ B_ksk B_mask B_v B_sm H W kH kW : ℕ}
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) fun k => (t : ℤ) • e_ksk dr dc p k)
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (ct : MKCiphertext n (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (m_in : Negacyclic (ZMod t) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hm_in : slotConv2DActiveCount H W kH kW ≠ 0 → castPoly (q := t) v_in = m_in)
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l : Fin (2 ^ m), |v_in.coeffs l| ≤ B_v)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_v) +
      t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW + t * n * B_sm) < q) :
    let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
    bgvDecrypt t ct' (fun p => mkPartial t ct' p (s p) (e_sm p)) =
      conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in := by
  obtain ⟨e_ks, hph_out, he_ks⟩ := mkSlotConv2D_phase_and_noise_le (η := t)
    (fun _ _ => by omega) hq_decomp s rotKeys e_ksk hksk he_ksk mask
    (fun _ dr dc h1 _ => hmask dr dc h1) ct v_in hph
  let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
  have hbgv := bgvDecrypt_correct s ct'
    (conv2DPlainPoly H W mask v_in + (t : ℤ) • e_ks)
    (castPoly (q := t) (conv2DPlainPoly H W mask v_in)) e_sm hph_out
    (by rw [map_add, castPoly_smul_self, add_zero])
    (Negacyclic.abs_add_coeffs_le (abs_conv2DPlainPoly_le H W mask hmask v_in hv)
      (BGV.abs_natSmul_coeffs_le he_ks))
    hsm hdec
  dsimp only
  rw [hbgv]
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · rw [conv2DPlainPoly_eq_zero_of_active_zero _ _ h0, map_zero,
      conv2DPlainPoly_eq_zero_of_active_zero _ _ h0]
  · simpa only [Int.coe_castRingHom, hm_in h0] using
      conv2DPlainPoly_map (Int.castRingHom (ZMod t)) H W mask v_in

/-- Exact 1-round smudged multi-key BGV decryption after `mkSlotConv2D` across both CRT rows:
evaluates `conv2DZeroPad K img` with `η = t` rotation keys, deriving `0 < q` from `hdec`. -/
theorem batchEquiv_mkSlotConv2D_bgvDecrypt {n m t q b ℓ B_ksk B_v B_sm H W kH kW : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) fun k => (t : ℤ) • e_ksk dr dc p k)
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (ct : MKCiphertext n (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hm_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      castPoly (q := t) v_in = (batchEquiv hm ζ hprim).symm (pack2D hHW img))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l : Fin (2 ^ m), |v_in.coeffs l| ≤ B_v)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * B_v) +
      t * mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW + t * n * B_sm) < q)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    let ct' := mkSlotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct
    batchEquiv hm ζ hprim
      (bgvDecrypt t ct' fun p => mkPartial t ct' p (s p) (e_sm p))
      row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      conv2DZeroPad K img row r c := by
  dsimp only
  rw [mkSlotConv2D_bgvDecrypt_eq hq_decomp s rotKeys e_ksk hksk he_ksk
    (conv2DMask hm ζ hprim hHW K) (fun _ _ _ l => abs_centerLiftPoly_le _ l) ct v_in
    ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) e_sm hph hm_in hv hsm hdec]
  exact batchEquiv_conv2DPlainPoly hm ζ hprim hHW K img row r c

/-- Raw-message 1-round smudged multi-key BFV decryption after `mkSlotConv2D` for arbitrary `mask`
bounded by `B_mask` and all `m : ℕ` (via `MultiKey.bfvDecrypt_correct_int`, deriving `0 < q` from
`hdec` and requiring `0 < t` only when `slotConv2DActiveCount H W kH kW ≠ 0`). -/
theorem mkSlotConv2D_bfvDecrypt_eq {n m t q b ℓ B_ksk B_mask B_v B_sm H W kH kW : ℕ}
    (ht : slotConv2DActiveCount H W kH kW ≠ 0 → 0 < t)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) (e_ksk dr dc p))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (ct : MKCiphertext n (2 ^ m) q) (m_in : Negacyclic (ZMod t) (2 ^ m))
    (v_in : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 →
      ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + v_in))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l : Fin (2 ^ m), |v_in.coeffs l| ≤ B_v)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_v) +
        mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW + n * B_sm) +
      (q % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1)))) < q) :
    let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
    bfvDecrypt t ct' (fun p => mkPartial 1 ct' p (s p) (e_sm p)) =
      conv2DPlainPoly H W (fun dr dc => castPoly (q := t) (mask dr dc)) m_in := by
  obtain ⟨e_ks, hph_out, he_ks⟩ := mkSlotConv2D_phase_and_noise_le (η := 1)
    (fun _ _ => by omega) hq_decomp s rotKeys e_ksk
    (fun dr dc h1 h2 p => by simpa only [Nat.cast_one, one_zsmul] using hksk dr dc h1 h2 p)
    he_ksk mask (fun _ dr dc h1 _ => hmask dr dc h1) ct _ hph
  by_cases h0 : slotConv2DActiveCount H W kH kW = 0
  · have hdec' := bfvDecrypt_correct_int (t := t) (B_m := 0) s
      (mkSlotConv2D b ℓ H W rotKeys mask ct) 0 e_ks e_sm
      (by
        rw [hph_out, conv2DPlainPoly_eq_zero_of_active_zero _ _ h0, zero_add,
          Nat.cast_one, one_zsmul, smul_zero, zero_add])
      (by simp) (by simpa [h0] using he_ks) hsm (by simpa [h0] using hdec)
    dsimp only
    rw [hdec', map_zero, conv2DPlainPoly_eq_zero_of_active_zero _ _ h0]
  have : NeZero t := ⟨(ht h0).ne'⟩
  let mOut := conv2DPlainPoly H W mask (BFV.plainLift m_in)
  let vOut := conv2DPlainPoly H W mask v_in
  have hm_bd : ∀ l, |mOut.coeffs l| ≤
      (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * (t - 1)) : ℕ) :=
    abs_conv2DPlainPoly_le H W mask hmask _ (fun _ => BFV.abs_plainLift_le m_in)
  have hdec' := bfvDecrypt_correct_int s (mkSlotConv2D b ℓ H W rotKeys mask ct) mOut (vOut + e_ks)
    e_sm
    (by
      rw [hph_out, conv2DPlainPoly_add, conv2DPlainPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc])
    hm_bd (Negacyclic.abs_add_coeffs_le (abs_conv2DPlainPoly_le H W mask hmask v_in hv) he_ks)
    hsm hdec
  dsimp only
  exact hdec'.trans ((conv2DPlainPoly_map (Int.castRingHom (ZMod t)) H W mask _).trans
    (congrArg (conv2DPlainPoly H W _) (BFV.castPoly_plainLift m_in)))

/-- Exact 1-round smudged multi-key BFV decryption after `mkSlotConv2D` across both CRT rows:
evaluates `conv2DZeroPad K img` with `η = 1` rotation keys via `MultiKey.bfvDecrypt_correct_int`
(no spurious `t * (q % t)` cross term), deriving `0 < q` from `hdec`. -/
theorem batchEquiv_mkSlotConv2D_bfvDecrypt {n m t q b ℓ B_ksk B_v B_sm H W kH kW : ℕ}
    [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) (e_ksk dr dc p))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (K : Fin 2 → Fin kH → Fin kW → ZMod t) (img : Fin 2 → Fin H → Fin W → ZMod t)
    (ct : MKCiphertext n (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 →
      ct.phase s = castPoly ((BFV.delta q t : ℤ) •
        BFV.plainLift ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) + v_in))
    (hv : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ l : Fin (2 ^ m), |v_in.coeffs l| ≤ B_v)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * B_v) +
        mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk (t / 2) H W kH kW + n * B_sm) +
      (q % t) * (slotConv2DActiveCount H W kH kW * (2 ^ m * (t / 2) * (t - 1)))) < q)
    (row : Fin 2) (r : Fin H) (c : Fin W) :
    let ct' := mkSlotConv2D b ℓ H W rotKeys (conv2DMask hm ζ hprim hHW K) ct
    batchEquiv hm ζ hprim
      (bfvDecrypt t ct' fun p => mkPartial 1 ct' p (s p) (e_sm p))
      row (Fin.cast hHW (finProdFinEquiv (r, c))) =
      conv2DZeroPad K img row r c := by
  dsimp only
  rw [mkSlotConv2D_bfvDecrypt_eq (fun _ => (Fact.out : t.Prime).pos) hq_decomp s rotKeys e_ksk hksk
    he_ksk (conv2DMask hm ζ hprim hHW K) (fun _ _ _ l => abs_centerLiftPoly_le _ l) ct
    ((batchEquiv hm ζ hprim).symm (pack2D hHW img)) v_in e_sm hph hv hsm hdec]
  exact batchEquiv_conv2DPlainPoly hm ζ hprim hHW K img row r c

/-- Closed-form canonical-embedding error bound for 1-round smudged multi-key CKKS 2D convolution
at output scale `Δ_m * Δ_x`, reusing `CKKS.ckksConv2DApproxErrBound`. -/
@[expose] noncomputable def mkSlotConv2DCkksErr {kH kW : ℕ}
    (n d b ℓ B_ksk B_mask B_sm H W : ℕ) (kernel : Fin kH → Fin kW → ℂ)
    (Δ_m Δ_x B_x E_m E_in : ℝ) : ℝ :=
  ckksConv2DApproxErrBound d b ℓ (n * B_ksk) B_mask H W kernel Δ_m Δ_x B_x E_m E_in +
    (d : ℝ) * ((n : ℝ) * (B_sm : ℝ))

/-- Slotwise 1-round smudged multi-key CKKS decryption error bound for `mkSlotConv2D`: reuses
`CKKS.embedInt_conv2DPlainPoly_approx_le`, `CKKS.norm_conv2DZeroPad_le`,
`CKKS.ckksConv2DApproxErrBound`, and `MultiKey.mkCKKSDecrypt_approx_error_le` with `hmask_bd`
guarded on `n ≠ 0 →`. -/
theorem mkSlotConv2D_ckksDecrypt_error_le {n m q b ℓ B_ksk B_mask B_sm H W kH kW : ℕ}
    (hHW : H * W = 2 ^ m / 2)
    (hq_decomp : n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) (e_ksk dr dc p))
    (he_ksk : ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask_bd : n ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (kernel : Fin kH → Fin kW → ℂ) (img : Fin H → Fin W → ℂ)
    {Δ_m Δ_x B_x E_m E_in : ℝ} (hΔ_m : 0 < Δ_m) (hΔ_x : 0 < Δ_x)
    (hmask_approx : ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) (mask dr dc) j -
        (Δ_m : ℂ) * conv2DMaskSlots hHW (fun _ => kernel) dr dc 0 j‖ ≤ E_m)
    (ct : MKCiphertext n (2 ^ m) q) (v_in : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : slotConv2DActiveCount H W kH kW ≠ 0 → ct.phase s = castPoly v_in)
    (hvin : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ j,
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (Δ_x : ℂ) * pack2D hHW (fun _ => img) 0 j‖ ≤ E_in)
    (himg : slotConv2DActiveCount H W kH kW ≠ 0 → ∀ r c, ‖img r c‖ ≤ B_x)
    (hsm : ∀ p l, |(e_sm p).coeffs l| ≤ B_sm)
    (hnowrap :
      let K_norm := ∑ dr : Fin kH, ∑ dc : Fin kW,
        if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
      (Δ_m * Δ_x) * (K_norm * B_x) +
        (Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in) +
          (mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW : ℝ)) +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let ct' := mkSlotConv2D b ℓ H W rotKeys mask ct
    ‖mkCKKSDecrypt (pow_ne_zero m two_ne_zero) (Δ_m * Δ_x) ct'
        (fun p => mkPartial 1 ct' p (s p) (e_sm p)) j -
      pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0 j‖ ≤
      mkSlotConv2DCkksErr n (2 ^ m) b ℓ B_ksk B_mask B_sm H W kernel Δ_m Δ_x B_x E_m E_in /
        (Δ_m * Δ_x) := by
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hm : 1 ≤ m := one_le_of_fin_half j
  let target := pack2D hHW (conv2DZeroPad (fun _ => kernel) (fun _ => img)) 0
  let K_norm : ℝ := ∑ dr : Fin kH, ∑ dc : Fin kW,
    if dr.val < H ∧ dc.val < W then ‖kernel dr dc‖ else 0
  have hK_nn : 0 ≤ K_norm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  obtain ⟨hmain, htarget, hq_pos⟩ : (∀ l, ‖embedInt hd (conv2DPlainPoly H W mask v_in) l -
        ((Δ_m * Δ_x : ℝ) : ℂ) * target l‖ ≤ Δ_m * K_norm * E_in +
          (slotConv2DActiveCount H W kH kW : ℝ) * (Δ_x * B_x * E_m + E_m * E_in)) ∧
      (∀ l, ‖target l‖ ≤ K_norm * B_x) ∧ (1 < slotConv2DActiveCount H W kH kW → 0 < q) := by
    by_cases h0 : slotConv2DActiveCount H W kH kW = 0
    · have ht0 (l : Fin (2 ^ m / 2)) : target l = 0 :=
        conv2DZeroPad_eq_zero_of_active_zero (fun _ => kernel) (fun _ => img) h0 0 _ _
      have hK0 : K_norm = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        ite_eq_right fun ⟨h1, h2⟩ => Nat.mul_ne_zero (by omega) (by omega) h0
      exact ⟨fun l => by simp [conv2DPlainPoly_eq_zero_of_active_zero mask v_in h0, ht0, hK0, h0],
        fun l => by simp [ht0, hK0], fun h1 => by omega⟩
    · have h0' := Nat.mul_ne_zero_iff.mp h0
      have hBx : 0 ≤ B_x := (norm_nonneg _).trans (himg h0 ⟨0, by omega⟩ ⟨0, by omega⟩)
      have hEm : 0 ≤ E_m := (norm_nonneg _).trans
        (hmask_approx ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨show 0 < H by omega, show 0 < W by omega⟩ j)
      have hEi : 0 ≤ E_in := (norm_nonneg _).trans (hvin h0 j)
      exact ⟨embedInt_conv2DPlainPoly_approx_le hHW mask v_in kernel img hΔ_m.le hΔ_x.le
          hmask_approx (hvin h0) (himg h0),
        fun l => norm_conv2DZeroPad_le kernel img (himg h0) _ _,
        fun _ => Nat.cast_pos.mp (by linarith [(by positivity : (0 : ℝ) ≤ (Δ_m * Δ_x) *
          (K_norm * B_x) + (Δ_m * K_norm * E_in + (slotConv2DActiveCount H W kH kW : ℝ) *
            (Δ_x * B_x * E_m + E_m * E_in) + (mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W
            kH kW : ℝ)) + (n : ℝ) * (B_sm : ℝ)).trans_lt hnowrap] : (0 : ℝ) < q)⟩
  obtain ⟨e_ks, hph_out, he_ks⟩ := mkSlotConv2D_phase_and_noise_le (η := 1) (fun _ => hq_pos)
    hq_decomp s rotKeys e_ksk
    (fun dr dc h1 h2 p => by simpa only [Nat.cast_one, one_zsmul] using hksk dr dc h1 h2 p)
    he_ksk mask hmask_bd ct v_in hph
  have hE' : ‖embedInt hd (conv2DPlainPoly H W mask v_in + e_ks) j -
      ((Δ_m * Δ_x : ℝ) : ℂ) * target j‖ ≤
      ckksConv2DApproxErrBound (2 ^ m) b ℓ (n * B_ksk) B_mask H W kernel Δ_m Δ_x B_x E_m E_in := by
    rw [map_add, Pi.add_apply, add_sub_right_comm]
    refine ((norm_add_le _ _).trans (add_le_add (hmain j)
      (norm_embedInt_le hd e_ks (B := (mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH
        kW : ℝ)) (fun i => by exact_mod_cast he_ks i) j))).trans_eq ?_
    simp only [ckksConv2DApproxErrBound, mkSlotConv2DNoise, mkAutomorphNoiseBound, slotConv2DNoise,
      K_norm, Nat.cast_mul]
    ring
  refine (mkCKKSDecrypt_approx_error_le hd (mul_pos hΔ_m hΔ_x) s _ _ e_sm target
    (by simpa only [Nat.cast_one, one_zsmul] using hph_out) hsm (fun l => by
      have ha := abs_coeffs_int_le_of_approx hm (mul_pos hΔ_m hΔ_x).le _ target htarget hmain l
      have hk : |(e_ks.coeffs l : ℝ)| ≤ (mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH
        kW : ℝ) := by exact_mod_cast he_ks l
      linarith [show |((conv2DPlainPoly H W mask v_in + e_ks).coeffs l : ℝ)| ≤
        |((conv2DPlainPoly H W mask v_in).coeffs l : ℝ)| + |(e_ks.coeffs l : ℝ)| by
          simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using abs_add_le _ _])
    j hE').trans_eq (by
    simp only [mkSlotConv2DCkksErr]
    ring)

/-- Multi-query proper-coalition smudging simulation for `mkSlotConv2D`: for any proper corrupt
coalition `C ≠ Finset.univ` and `Q` ciphertexts with phases `castPoly (w r + η • e_in r)` and
`‖e_in r‖_∞ ≤ B_in r`, the combined transcripts stay within `CloseTo` distance
`∑ r, (2 ^ m * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_in r) +
mkSlotConv2DNoise ...)) / (2 * B_sm + 1)`. Here `mkMultiCombineSim` is parameterized by the
unreduced target phase `castPoly (conv2DPlainPoly H W mask (w r))`. Handles `Q = 0` directly via
`CloseTo.piFin_sum`. -/
theorem mkSlotConv2D_multiCombine_closeTo_of_ne_univ {n m q Q H W kH kW B_sm : ℕ}
    (b ℓ η B_ksk B_mask : ℕ)
    (hq_pos : Q ≠ 0 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → 0 < q)
    (hq_decomp : Q ≠ 0 → n ≠ 0 → 1 < slotConv2DActiveCount H W kH kW → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin kH → Fin kW → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_ksk : Fin kH → Fin kW → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk : Q ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 → ∀ p : Fin n,
      IsKSK b (s p) (galoisAutomorph (5 ^ (dr.val * W + dc.val)) (Odd.pow odd_five) (s p))
        (rotKeys dr dc p) fun k => (η : ℤ) • e_ksk dr dc p k)
    (he_ksk : Q ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → dr.val * W + dc.val ≠ 0 →
      ∀ p k l, |(e_ksk dr dc p k).coeffs l| ≤ B_ksk)
    (mask : Fin kH → Fin kW → Negacyclic ℤ (2 ^ m))
    (hmask : Q ≠ 0 → ∀ dr dc, dr.val < H ∧ dc.val < W → ∀ l, |(mask dr dc).coeffs l| ≤ B_mask)
    (cts : Fin Q → MKCiphertext n (2 ^ m) q) (w e_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_in : Fin Q → ℕ)
    (hphase : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r : Fin Q, (cts r).phase s = castPoly (w r + (η : ℤ) • e_in r))
    (he_in : slotConv2DActiveCount H W kH kW ≠ 0 →
      ∀ r : Fin Q, ∀ l : Fin (2 ^ m), |(e_in r).coeffs l| ≤ B_in r)
    (C : Finset (Fin n)) (hC : Q ≠ 0 → C ≠ Finset.univ) :
    CloseTo
      (mkMultiCombineReal η B_sm (fun r => mkSlotConv2D b ℓ H W rotKeys mask (cts r)) s C)
      (mkMultiCombineSim η B_sm (fun r => castPoly (conv2DPlainPoly H W mask (w r))) C)
      ((∑ r : Fin Q,
        (((2 ^ m * (slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_in r) +
          mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1 : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact (CloseTo.piFin_sum (δ := fun _ => 0) fun r => r.elim0).mono (by simp)
  · have hQ0 : Q ≠ 0 := hQ.ne'
    choose e_ks hph_out hbd_ks using fun r : Fin Q =>
      mkSlotConv2D_phase_and_noise_le (hq_pos hQ0) (hq_decomp hQ0) s rotKeys e_ksk (hksk hQ0)
        (he_ksk hQ0) mask (fun _ dr dc h1 _ => hmask hQ0 dr dc h1) (cts r)
        (w r + (η : ℤ) • e_in r) (fun hne => hphase hne r)
    refine mkMultiCombine_closeTo_of_ne_univ η
      (fun r => mkSlotConv2D b ℓ H W rotKeys mask (cts r)) s
      (fun r => castPoly (conv2DPlainPoly H W mask (w r)))
      (fun r => conv2DPlainPoly H W mask (e_in r) + e_ks r)
      (fun r => slotConv2DActiveCount H W kH kW * (2 ^ m * B_mask * B_in r) +
        mkSlotConv2DNoise n (2 ^ m) b ℓ B_ksk B_mask H W kH kW)
      (fun r => by
        rw [hph_out r, conv2DPlainPoly_add, conv2DPlainPoly_zsmul, ← map_add]
        congr 1
        rw [smul_add]
        abel)
      (fun r => Negacyclic.abs_add_coeffs_le
        (abs_conv2DPlainPoly_le H W mask (hmask hQ0) (e_in r) (fun hne => he_in hne r)) (hbd_ks r))
      C (hC hQ0)

/-! ### 4. Concrete Non-Degenerate, Boundary, and Negative Witnesses -/

private def witC2DMasks (q : ℕ) : Fin 2 → Negacyclic (ZMod q) 8 :=
  ![Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0],
    Negacyclic.ofCoeffs ![2, 0, 1, 0, 0, 0, 0, 0]]

private def witC2DSecrets (q : ℕ) : Fin 2 → Negacyclic (ZMod q) 8 :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0],
    Negacyclic.ofCoeffs ![1, 1, 0, 0, 0, 0, 0, 0]]

private def witC2DRotKeys (q b ℓ η : ℕ) (dr dc : Fin 2) : Fin 2 → KeySwitchKey 8 q ℓ := fun p =>
  kskEncrypt b (witC2DSecrets q p)
    (galoisAutomorph (5 ^ (dr.val * 2 + dc.val)) (Odd.pow odd_five) (witC2DSecrets q p))
    (fun _ => witC2DMasks q p) (fun _ => (η : ℤ) • 1)

private def witC2DImgC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 3 | 1, 1 => 4

private def witC2DKernelC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => 1

private def witC2DExpC : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 6 | 0, 1 => -2 | 1, 0 => 11 | 1, 1 => 4

private def witC2DImgZ : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => 3 | 0, 1, 1 => 4
  | 1, 0, 0 => 2 | 1, 0, 1 => 0 | 1, 1, 0 => 1 | 1, 1, 1 => 5

private def witC2DKerZ : Fin 2 → Fin 2 → Fin 2 → ZMod 17
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => -1 | 0, 1, 1 => 1
  | 1, 0, 0 => 2 | 1, 0, 1 => 1 | 1, 1, 0 => 0 | 1, 1, 1 => 3

-- W1a: Non-degenerate 2-party (`s 0 ≠ s 1`) packed BGV and BFV `2 × 2` zero-padded 2D
-- convolution (`m = 3, d = 8, H = W = kH = kW = 2, t = 17, ζ = 3, q = 2 ^ 30, q % 17 = 13 ≠ 0`,
-- non-canceling smudging coins `![1, 1]`).
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let q : ℕ := 2 ^ 30
    let mA := (batchEquiv (m := 3) (by decide) 3 hprim).symm (pack2D hHW witC2DImgZ)
    let mask := conv2DMask (m := 3) (by decide) 3 hprim hHW witC2DKerZ
    let ctG : MKCiphertext 2 8 q :=
      ⟨witC2DMasks q, castPoly (centerLiftPoly mA + (17 : ℤ) • 1) +
        ∑ p : Fin 2, witC2DMasks q p * witC2DSecrets q p⟩
    let ctF : MKCiphertext 2 8 q :=
      ⟨witC2DMasks q, castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) +
        ∑ p : Fin 2, witC2DMasks q p * witC2DSecrets q p⟩
    let outG := mkSlotConv2D 1 30 2 2 (witC2DRotKeys q 1 30 17) mask ctG
    let outF := mkSlotConv2D 1 30 2 2 (witC2DRotKeys q 1 30 1) mask ctF
    q % 17 ≠ 0 ∧ witC2DSecrets q 0 ≠ witC2DSecrets q 1 ∧
      (∀ row r c, batchEquiv (m := 3) (by decide) 3 hprim
        (bgvDecrypt 17 outG fun p => mkPartial 17 outG p (witC2DSecrets q p) 1) row
        (Fin.cast hHW (finProdFinEquiv (r, c))) = conv2DZeroPad witC2DKerZ witC2DImgZ row r c) ∧
      (∀ row r c, batchEquiv (m := 3) (by decide) 3 hprim
        (bfvDecrypt 17 outF fun p => mkPartial 1 outF p (witC2DSecrets q p) 1) row
        (Fin.cast hHW (finProdFinEquiv (r, c))) = conv2DZeroPad witC2DKerZ witC2DImgZ row r c) := by
  intro _ hprim hHW q mA mask ctG ctF outG outF
  have hvG_bd (l : Fin 8) :
      |(centerLiftPoly mA + (17 : ℤ) • (1 : Negacyclic ℤ 8)).coeffs l| ≤ (25 : ℕ) :=
    (BGV.abs_encrypt_phase_le mA Negacyclic.abs_one_coeffs_le l).trans (by decide)
  have hphG : ctG.phase (witC2DSecrets q) = castPoly (centerLiftPoly mA + (17 : ℤ) • 1) := by
    simp only [ctG, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hmG : castPoly (q := 17) (centerLiftPoly mA + (17 : ℤ) • 1) = mA := by
    rw [map_add, castPoly_centerLiftPoly,
      show castPoly (q := 17) ((17 : ℤ) • (1 : Negacyclic ℤ 8)) = 0 from castPoly_smul_self 1,
      add_zero]
  have hphF : ctF.phase (witC2DSecrets q) =
      castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1) := by
    simp only [ctF, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  refine ⟨by decide, by decide,
    fun row r c => batchEquiv_mkSlotConv2D_bgvDecrypt (m := 3) (t := 17) (q := q)
      (b := 1) (ℓ := 30) (B_ksk := 1) (B_sm := 1) (by decide) 3 hprim hHW (fun _ _ => by decide)
      (witC2DSecrets q) _ (fun _ _ _ _ => 1)
      (fun _ _ _ _ _ => isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      witC2DKerZ witC2DImgZ ctG _ (fun _ => 1) (fun _ => hphG) (fun _ => hmG) (fun _ => hvG_bd)
      (fun _ => Negacyclic.abs_one_coeffs_le) (by decide) row r c,
    fun row r c => batchEquiv_mkSlotConv2D_bfvDecrypt (m := 3) (t := 17) (q := q)
      (b := 1) (ℓ := 30) (B_ksk := 1) (B_v := 1) (B_sm := 1) (by decide) 3 hprim hHW
      (fun _ _ => by decide) (witC2DSecrets q) _ (fun _ _ _ _ => 1)
      (fun _ _ _ _ _ => by
        simpa only [witC2DRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _)
      (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le) witC2DKerZ witC2DImgZ ctF 1 (fun _ => 1)
      (fun _ => hphF) (fun _ => Negacyclic.abs_one_coeffs_le)
      (fun _ => Negacyclic.abs_one_coeffs_le) (by decide) row r c⟩

-- W1b: Non-degenerate 2-party (`s 0 ≠ s 1`) packed CKKS `2 × 2` zero-padded 2D convolution
-- (`m = 3, d = 8, q = 2 ^ 70, b = 1, ℓ = 70, Δ_m = Δ_x = 10 ^ 8`) with error `< 1 / 100` at
-- `B_sm = 1` (non-canceling smudging coins `fun _ => 1`) across all 4 distinct outputs
-- `[[6, -2], [11, 4]]`, plus `Q = 1` proper-coalition (`C = {0}`) smudging simulation at
-- `B_sm = 10 ^ 14` with `ε < 1`.
private example :
    let hHW : 2 * 2 = 2 ^ 3 / 2 := by decide
    let q : ℕ := 2 ^ 70
    let Δ : ℝ := 10 ^ 8
    let mIn := encode (m := 3) (by decide) Δ (pack2D hHW (fun _ => witC2DImgC) 0)
    let mask := fun dr dc =>
      encode (m := 3) (by decide) Δ (conv2DMaskSlots hHW (fun _ => witC2DKernelC) dr dc 0)
    let ct : MKCiphertext 2 8 q :=
      ⟨witC2DMasks q, castPoly (mIn + 1) + ∑ p : Fin 2, witC2DMasks q p * witC2DSecrets q p⟩
    let out := mkSlotConv2D 1 70 2 2 (witC2DRotKeys q 1 70 1) mask ct
    let ε : ℝ≥0 := ∑ _r : Fin 1, (((8 * (slotConv2DActiveCount 2 2 2 2 * (8 * 200000004 * 1) +
      mkSlotConv2DNoise 2 8 1 70 1 200000004 2 2 2 2) : ℕ) : ℝ≥0) /
      (2 * 100000000000000 + 1 : ℝ≥0) : ℝ≥0)
    (∀ r c, ‖mkCKKSDecrypt (pow_ne_zero 3 two_ne_zero) (Δ * Δ) out
      (fun p => mkPartial 1 out p (witC2DSecrets q p) 1)
      (Fin.cast hHW (finProdFinEquiv (r, c))) - witC2DExpC r c‖ < 1 / 100) ∧
    ε < 1 ∧
    CloseTo (mkMultiCombineReal 1 100000000000000 (fun _ : Fin 1 => out) (witC2DSecrets q) {0})
      (mkMultiCombineSim 1 100000000000000
        (fun _ : Fin 1 => castPoly (conv2DPlainPoly 2 2 mask mIn)) {0}) ε := by
  intro hHW q Δ mIn mask ct out ε
  have hK : (∑ dr : Fin 2, ∑ dc : Fin 2,
      if dr.val < 2 ∧ dc.val < 2 then ‖witC2DKernelC dr dc‖ else 0) = 5 := by
    norm_num [Fin.sum_univ_two, witC2DKernelC]
  have hma dr dc (_ : dr.val < 2 ∧ dc.val < 2) j :
      ‖embedInt (pow_ne_zero 3 two_ne_zero) (mask dr dc) j -
        (Δ : ℂ) * conv2DMaskSlots hHW (fun _ => witC2DKernelC) dr dc 0 j‖ ≤ (4 : ℝ) :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ _ j).trans (by norm_num)
  have hmb dr dc (_ : dr.val < 2 ∧ dc.val < 2) l : |(mask dr dc).coeffs l| ≤ (200000004 : ℕ) := by
    have hM j : ‖conv2DMaskSlots hHW (fun _ => witC2DKernelC) dr dc 0 j‖ ≤ 2 := by
      rw [show j = Fin.cast hHW (finProdFinEquiv (finProdFinEquiv.symm (finCongr hHW.symm j)))
        from Fin.ext (Nat.mod_add_div j.val 2).symm, conv2DMaskSlots_apply]
      split_ifs
      · fin_cases dr <;> fin_cases dc <;> norm_num [witC2DKernelC]
      · norm_num
    exact_mod_cast (abs_coeffs_int_le_of_approx (m := 3) (by decide) (Δ := Δ) (M := 2) (E := 4)
      (by norm_num [Δ]) (mask dr dc) _ hM (hma dr dc ⟨dr.isLt, dc.isLt⟩) l).trans
      (by norm_num [Δ] : Δ * 2 + 4 ≤ ((200000004 : ℕ) : ℝ))
  have hph : ct.phase (witC2DSecrets q) = castPoly (mIn + 1) := by
    simp only [ct, MKCiphertext.phase, add_sub_cancel_right]
    rfl
  have hrot dr dc (_ : dr.val < 2 ∧ dc.val < 2) (_ : dr.val * 2 + dc.val ≠ 0) (p : Fin 2) :
      IsKSK 1 (witC2DSecrets q p)
        (galoisAutomorph (5 ^ (dr.val * 2 + dc.val)) (Odd.pow odd_five) (witC2DSecrets q p))
        (witC2DRotKeys q 1 70 1 dr dc p) (fun _ => 1) := by
    simpa only [witC2DRotKeys, Nat.cast_one, one_smul] using isKSK_kskEncrypt 1 _ _ _ _
  refine ⟨fun r c => ?_, by norm_num [ε, slotConv2DActiveCount, mkSlotConv2DNoise,
      mkAutomorphNoiseBound],
    mkSlotConv2D_multiCombine_closeTo_of_ne_univ (n := 2) (m := 3) (q := q) (Q := 1)
      (B_sm := 100000000000000) 1 70 1 1 200000004 (fun _ _ _ => by norm_num [q])
      (fun _ _ _ => by norm_num [q]) (witC2DSecrets q) _ (fun _ _ _ _ => 1)
      (fun _ => by simpa only [Nat.cast_one, one_smul] using hrot)
      (fun _ _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      mask (fun _ => hmb) (fun _ => ct) (fun _ => mIn) (fun _ => 1) (fun _ => 1)
      (fun _ _ => by simpa only [Nat.cast_one, one_smul] using hph)
      (fun _ _ => Negacyclic.abs_one_coeffs_le)
      {0} (fun _ => by decide)⟩
  have hdec := mkSlotConv2D_ckksDecrypt_error_le (n := 2) (m := 3) (q := q) (b := 1) (ℓ := 70)
    (B_ksk := 1) (B_mask := 200000004) (B_sm := 1) (H := 2) (W := 2) (kH := 2) (kW := 2)
    (B_x := 4) (E_m := 4) (E_in := 12) hHW (fun _ _ => by norm_num [q]) (witC2DSecrets q) _
    (fun _ _ _ _ => 1) hrot (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le) mask
    (fun _ dr dc h1 _ => hmb dr dc h1)
    witC2DKernelC witC2DImgC (by norm_num [Δ]) (by norm_num [Δ]) hma ct (mIn + 1) (fun _ => 1)
    (fun _ => hph) (fun _ j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) Δ
      _ 1 (B := 1) (fun i => by exact_mod_cast Negacyclic.abs_one_coeffs_le i) j).trans
        (by norm_num))
    (fun _ r c => by fin_cases r <;> fin_cases c <;> norm_num [witC2DImgC])
    (fun _ => Negacyclic.abs_one_coeffs_le)
    (by
      rw [hK]
      norm_num [q, Δ, slotConv2DActiveCount, mkSlotConv2DNoise, mkAutomorphNoiseBound])
    (Fin.cast hHW (finProdFinEquiv (r, c)))
  rw [pack2D_apply, show conv2DZeroPad (fun _ => witC2DKernelC) (fun _ => witC2DImgC) 0 r c =
      witC2DExpC r c by
    fin_cases r <;> fin_cases c <;>
      norm_num [conv2DZeroPad, Fin.sum_univ_two, witC2DKernelC, witC2DImgC, witC2DExpC]] at hdec
  exact hdec.trans_lt (by
    unfold mkSlotConv2DCkksErr ckksConv2DApproxErrBound
    rw [hK]
    norm_num [Δ, slotConv2DActiveCount, slotConv2DNoise])

-- W2: Sharpness boundary witnesses: `1 × 1` rotation-free (`b = ℓ = 0`), empty kernel (`kH = 0,
-- q = 0`), `n = 0` (`q = 0, kH = kW = 2`), and `Q = 0` (`C = Finset.univ`, distance `0`).
private example
    (rK1 : Fin 1 → Fin 1 → Fin 2 → KeySwitchKey 8 0 0)
    (rK0 : Fin 0 → Fin 2 → Fin 2 → KeySwitchKey 8 0 0)
    (rKn : Fin 2 → Fin 2 → Fin 0 → KeySwitchKey 8 0 0)
    (m0 : Fin 0 → Fin 2 → Negacyclic ℤ 8) (m2 : Fin 2 → Fin 2 → Negacyclic ℤ 8)
    (ct : MKCiphertext 2 8 0) (ctn : MKCiphertext 0 8 0)
    (s : Fin 2 → Negacyclic (ZMod 0) 8) (w : Negacyclic ℤ 8) (cts0 : Fin 0 → MKCiphertext 0 8 0)
    (ws0 : Fin 0 → Negacyclic ℤ 8) :
    (ct.phase s = castPoly w → ∃ e : Negacyclic ℤ 8,
      (mkSlotConv2D (m := 3) 0 0 2 2 rK1 (fun _ _ => 1) ct).phase s =
        castPoly (conv2DPlainPoly (m := 3) (kH := 1) (kW := 1) 2 2 (fun _ _ => 1) w + (1 : ℤ) • e) ∧
        ∀ l, |e.coeffs l| ≤ 0) ∧
    (∃ e : Negacyclic ℤ 8,
      (mkSlotConv2D (m := 3) 0 0 2 2 rK0 m0 ct).phase s =
        castPoly (conv2DPlainPoly (m := 3) 2 2 m0 w + (1 : ℤ) • e) ∧ ∀ l, |e.coeffs l| ≤ 0) ∧
    (ctn.phase Fin.elim0 = castPoly w → ∃ e : Negacyclic ℤ 8,
      (mkSlotConv2D (m := 3) 0 0 2 2 rKn m2 ctn).phase Fin.elim0 =
        castPoly (conv2DPlainPoly (m := 3) 2 2 m2 w + (1 : ℤ) • e) ∧ ∀ l, |e.coeffs l| ≤ 0) ∧
    CloseTo (mkMultiCombineReal 1 0 (fun r => mkSlotConv2D (m := 3) 0 0 2 2 rKn m2 (cts0 r))
        Fin.elim0 Finset.univ)
      (mkMultiCombineSim 1 0 (fun r => castPoly (conv2DPlainPoly (m := 3) 2 2 m2 (ws0 r)))
        Finset.univ)
      0 := by
  have h1 (hph : ct.phase s = castPoly w) :=
    mkSlotConv2D_phase_and_noise_le (n := 2) (m := 3) (q := 0) (b := 0) (ℓ := 0) (η := 1)
      (B_ksk := 0) (B_mask := 0) (H := 2) (W := 2) (kH := 1) (kW := 1)
      (fun _ h => by simp [slotConv2DActiveCount] at h)
      (fun _ h => by simp [slotConv2DActiveCount] at h) s rK1 (fun _ _ _ => Fin.elim0)
      (fun dr dc _ hnz => by omega) (fun dr dc _ hnz => by omega) (fun _ _ => 1)
      (fun _ dr dc _ hnz => by omega) ct w (fun _ => hph)
  have h0 :=
    mkSlotConv2D_phase_and_noise_le (n := 2) (m := 3) (q := 0) (b := 0) (ℓ := 0) (η := 1)
      (B_ksk := 0) (B_mask := 0) (H := 2) (W := 2) (kH := 0) (kW := 2)
      (fun _ h => by simp [slotConv2DActiveCount] at h)
      (fun _ h => by simp [slotConv2DActiveCount] at h) s rK0 (fun dr => dr.elim0)
      (fun dr => dr.elim0) (fun dr => dr.elim0) m0 (fun _ dr => dr.elim0) ct w
      (fun h => absurd (by simp [slotConv2DActiveCount]) h)
  have hn (hph : ctn.phase Fin.elim0 = castPoly w) :=
    mkSlotConv2D_phase_and_noise_le (n := 0) (m := 3) (q := 0) (b := 0) (ℓ := 0) (η := 1)
      (B_ksk := 0) (B_mask := 0) (H := 2) (W := 2) (kH := 2) (kW := 2)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) Fin.elim0 rKn (fun _ _ p => p.elim0)
      (fun _ _ _ _ p => p.elim0) (fun _ _ _ _ p => p.elim0) m2 (fun h => (h rfl).elim) ctn w
      (fun _ => hph)
  have hQ0 :=
    mkSlotConv2D_multiCombine_closeTo_of_ne_univ (n := 0) (m := 3) (q := 0) (Q := 0)
      (H := 2) (W := 2) (kH := 2) (kW := 2) (B_sm := 0) 0 0 1 0 0
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) Fin.elim0 rKn (fun _ _ p => p.elim0)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) m2 (fun h => (h rfl).elim)
      cts0 ws0 (fun r => r.elim0) (fun _ => 0)
      (fun _ r => r.elim0) (fun _ r => r.elim0) Finset.univ (fun h => (h rfl).elim)
  exact ⟨fun hph => by simpa [mkSlotConv2DNoise, slotConv2DActiveCount] using h1 hph,
    by simpa [mkSlotConv2DNoise, slotConv2DActiveCount] using h0,
    fun hph => by simpa [mkSlotConv2DNoise, mkAutomorphNoiseBound] using hn hph,
    by simpa using hQ0⟩

-- W3: Closed negative full-corruption witness (`n = 2, C = Finset.univ, Q = 1, B_sm = 100, d = 8,
-- q = 409`, `1 × 1` kernel with `mask = 2`, `w = 1`, and nonzero error `1`) running real
-- `mkSlotConv2D`: the `CloseTo` theorem RHS is `128 / 201 < 1` (and `2 * (2 * B_sm) = 400 < 409`),
-- yet exposed smudging coins unmask the noise-shifted phase (`4`) versus the ideal target (`2`),
-- yielding exact `Game.advantage = 1` against `mkMultiCombineSim`.
private example :
    let q : ℕ := 409
    let B_sm : ℕ := 100
    let s := witC2DSecrets q
    let rotK : Fin 1 → Fin 1 → Fin 2 → KeySwitchKey 8 q 0 := fun _ _ _ => ⟨Fin.elim0⟩
    let ct : MKCiphertext 2 8 q :=
      ⟨witC2DMasks q,
        castPoly ((1 : Negacyclic ℤ 8) + 1) + ∑ p : Fin 2, witC2DMasks q p * s p⟩
    let out : MKCiphertext 2 8 q :=
      mkSlotConv2D (n := 2) (m := 3) (q := q) 0 0 2 2 rotK (fun _ _ => (2 : ℤ) • 1) ct
    let target : Negacyclic (ZMod q) 8 :=
      castPoly (conv2DPlainPoly (m := 3) (kH := 1) (kW := 1) 2 2
        (fun _ _ => (2 : ℤ) • 1) (1 : Negacyclic ℤ 8))
    let ε : ℝ≥0 := ∑ _r : Fin 1, (((8 * (slotConv2DActiveCount 2 2 1 1 * (8 * 2 * 1) +
      mkSlotConv2DNoise 2 8 0 0 0 2 2 2 1 1) : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)
    let adv : MultiCombineView 2 8 q 1 Finset.univ → Bool := fun view =>
      let e0 := (view 0).2 ⟨0, Finset.mem_univ _⟩
      let e1 := (view 0).2 ⟨1, Finset.mem_univ _⟩
      decide (((view 0).1 + castPoly (e0 + e1)).coeffs 0 = 4)
    ε < 1 ∧ Game.advantage
      ((mkMultiCombineReal (n := 2) (d := 8) (q := q) 1 B_sm (fun _ : Fin 1 => out) s
        Finset.univ).map adv)
      ((mkMultiCombineSim (n := 2) (d := 8) (q := q) 1 B_sm (fun _ : Fin 1 => target)
        Finset.univ).map adv) = 1 := by
  intro q B_sm s rotK ct out target ε adv
  have hreal : (mkMultiCombineReal 1 B_sm (fun _ : Fin 1 => out) s Finset.univ).map adv =
      PMF.pure true := by
    rw [mkMultiCombineReal, PMF.map_eq_pure_iff]
    intro view hview
    have hv0 := (Probability.PMF.mem_support_piFin_iff _ _).mp hview 0
    rw [PMF.support_map] at hv0
    obtain ⟨e_sm, -, hveq⟩ := hv0
    have hph : out.phase s = (4 : Negacyclic (ZMod q) 8) := by
      have hct : ct.phase s = (2 : Negacyclic (ZMod q) 8) := by
        simp only [ct, MKCiphertext.phase, add_sub_cancel_right, one_add_one_eq_two,
          castPoly, map_ofNat]
      have hs := phase_mkSlotConv2D_sum (n := 2) (m := 3) (q := q) 0 0 2 2 s rotK
        (fun _ _ => (2 : ℤ) • 1) ct
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hs
      simp only [Fin.val_zero, zero_mul, add_zero, show 0 < 2 by decide, and_self, ↓reduceIte,
        mkRotStep_zero, MKCiphertext.phase_mulConst, hct, two_zsmul] at hs
      exact hs.trans (by
        simp only [one_add_one_eq_two, castPoly, map_ofNat]
        norm_num)
    have hcomb : ((view 0).1 + castPoly ((view 0).2 ⟨0, Finset.mem_univ _⟩ +
        (view 0).2 ⟨1, Finset.mem_univ _⟩)).coeffs 0 = (4 : ZMod q) := by
      dsimp only at hveq
      rw [← hveq, mkCombine_eq, hph, Nat.cast_one, one_zsmul, Fin.sum_univ_two, sub_add_cancel]
      norm_num [Negacyclic.coeffs_ofNat]
    exact (congrArg (fun x : ZMod q => decide (x = 4)) hcomb).trans (by decide)
  have hsim : (mkMultiCombineSim (n := 2) (d := 8) (q := q) 1 B_sm (fun _ : Fin 1 => target)
      Finset.univ).map adv = PMF.pure false := by
    rw [mkMultiCombineSim, PMF.map_eq_pure_iff]
    intro view hview
    have hv0 := (Probability.PMF.mem_support_piFin_iff _ _).mp hview 0
    rw [PMF.support_map] at hv0
    obtain ⟨e_sm, -, hveq⟩ := hv0
    have htg : target = (2 : Negacyclic (ZMod q) 8) := by
      dsimp only [target, conv2DPlainPoly]
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Fin.val_zero, zero_mul, add_zero, show 0 < 2 by decide, and_self, ↓reduceIte,
        map_one, mul_one, two_zsmul, one_add_one_eq_two, castPoly, map_ofNat]
    have hcomb : ((view 0).1 + castPoly ((view 0).2 ⟨0, Finset.mem_univ _⟩ +
        (view 0).2 ⟨1, Finset.mem_univ _⟩)).coeffs 0 = (2 : ZMod q) := by
      dsimp only at hveq
      rw [← hveq, htg, Nat.cast_one, one_zsmul, Fin.sum_univ_two, sub_add_cancel]
      norm_num [Negacyclic.coeffs_ofNat]
    exact (congrArg (fun x : ZMod q => decide (x = 4)) hcomb).trans (by decide)
  refine ⟨by norm_num [ε, B_sm, slotConv2DActiveCount, mkSlotConv2DNoise,
    mkAutomorphNoiseBound], ?_⟩
  rw [hreal, hsim]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.MultiKey
