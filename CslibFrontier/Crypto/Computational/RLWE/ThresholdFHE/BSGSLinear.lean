/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Collective
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Init

import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collective-Key Packed BSGS Linear Transforms for Threshold and Shamir FHE

Composes 1-round collective automorphism keys (`ThresholdFHE.collectiveAutKey`) with baby-step
giant-step packed diagonal linear transforms (`bsgsDiag`), 1-round smudged additive `n`-of-`n` and
`(k + 1)`-of-`n` Shamir threshold decryption across BFV, BGV, and CKKS, and unconditional
`Q`-query smudging simulation (background: [AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BrakerskiGentryVaikuntanathan2014], [CheonKimKimSong2017], [FanVercauteren2012],
[GentryHaleviSmart2012], [Shamir1979]):

1. **Collective-key BSGS phase and noise (`collectiveBsgsDiag_phase_and_noise_le`)**: aggregates
   `n` parties' `collectiveAutKeyShare` shares under additive secret sharing `s = ∑ i, s_share i`
   via `isKSK_collectiveAutKey` (no single party ever holds `s`) and feeds the resulting keys into
   `SlotBatching.bsgsDiag_phase_and_noise_le` with `B_ksk := n * B_e` (`B_e` per-party share error
   bound; `n * B_e` summed unscaled KSK-entry error bound). `hq` is guarded by
   `n ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) →`, `hdiag` by `n ≠ 0 → 1 < n₁ →`, and the
   rotation-key share hypotheses by `0 < n₂ →` / `0 < n₁ →` and `j.val ≠ 0 →`; at `n = 0`,
   `n₁ = 0 ∨ n₂ = 0`, or `n₁ = n₂ = 1`, zero key switching occurs.
2. **Additive `n`-of-`n` and `(k + 1)`-of-`n` Shamir threshold decryption**: pairs `bsgsDiag`
   under collective rotation keys with `batchEquiv_bsgsPoly` and `bfvDecrypt` / `bgvDecrypt` /
   `ckksDecrypt` (additive `n`-of-`n`, delegating integer-representative BFV decryption to
   `bfv_decrypt_correct_int_of_sum`) or `shamirBfvDecrypt` / `shamirBgvDecrypt` /
   `ckksShamirDecrypt` (any committee `S` of size `k + 1 ≤ S.card`, delegating BFV to
   `shamirBfvDecrypt_correct_int`, with exact `(n!) ^ 2`-scaled Lagrange reconstruction and
   `Nat.Coprime (Nat.factorial n) t` for BFV/BGV).
3. **`Q`-query smudging simulation**: composes `collectiveBsgsDiag_phase_and_noise_le` with
   `partialDecrypt_multi_closeTo` (additive proper coalition `C ≠ Finset.univ`) and
   `multiShamir_closeTo` (Shamir bounded coalition `C ⊆ L`, `L.card = k`) over arbitrary
   `scale : ℕ`, covering BFV (`scale = 1`), BGV (`scale = t`), and CKKS (`scale = 1`) uniformly
   with respect to the unreduced target phase `castPoly (bsgsPoly diagPt (msgs r))`.

## Scope

* Deterministic worst-case base-`2 ^ b` gadget `ℓ_∞` bounds and unconditional non-adaptive
  1-round smudging simulation over single-level `Ciphertext (2 ^ m) q` for `bsgsDiag` with
  pre-generated honest `collectiveAutKeyShare` rotation keys (semi-honest static corruptions).
  `bsgsDiag`'s unmemoized `Fin`-indexed lambdas recompute `rotStep` values under direct evaluation;
  no asymptotic runtime claim is proved.
* Simulation-model boundaries:
  1. Both `threshold_bsgsDiag_partialDecrypt_multi_closeTo` and
     `shamir_bsgsDiag_multiShamir_closeTo` hand the simulator the **unreduced** integer target
     phase `castPoly (bsgsPoly diagPt (msgs r))` rather than `bfvAdditiveSim`/`bgvAdditiveSim`'s
     reduced mod-`t` plaintext lift, so mod-`t` carries are not absorbed into `errs_out` and these
     bounds alone do not give plaintext-only BGV or `t ∤ q` BFV simulation.
  2. `multiAdditiveReal` and `multiShamirReal` draw a fresh uniform sharing of `∑ i, s_share i`
     independent of the fixed `s_share` used to build `babyShares`/`giantShares`, and omit
     `s_share`, `babyShares`, and `giantShares` from the view (joint key-share and decryption
     simulation is out of scope).
  3. `multiAdditiveSim` and `multiShamirSim` are `noncomputable` ideal `PMF`s with no PPT witness.
  4. All four Shamir theorems pair `n`-of-`n` additive-share `collectiveAutKey` generation with a
     separate `shamirShare` of `∑ j, s_share j` (no Shamir-to-additive conversion or
     `(k + 1)`-of-`n` key generation is modeled).
* Malicious key-share proofs, adaptive corruptions, multi-level rescaling, computational RLWE
  security, and swapped-row `fullLinear` composition are out of scope.
* Closed witnesses cover additive `n = 2` (`W1a`, simultaneous `B_sm = 35000`), Shamir `2`-of-`3`
  (`W1b`, simultaneous `B_sm = 2000000`) across BGV, BFV, CKKS, and `Q = 1` smudging `< 1` at
  `scale = 1` (CKKS at `ε_diag = 0, B_err = 0`), rotation-free / empty-factor / `Q = 0` boundaries
  (`W2`), and a closed negative full-corruption witness comparing real `bsgsDiag` against a
  zero-secret `multiAdditiveReal` baseline (`Game.advantage = 1` for all `B_sm`, `W3`).

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.collectiveBsgsDiag_phase_and_noise_le`: collective-key `bsgsDiag`
  phase identity and `ℓ_∞` key-switching error bound with `n * B_e`.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_threshold_bsgsDiag_bfvDecrypt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_threshold_bsgsDiag_bgvDecrypt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bsgsDiag_ckksDecrypt_error_le`: additive `n`-of-`n`
  1-round smudged BSGS decryption across BFV, BGV, and CKKS.
* `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_shamir_bsgsDiag_bfvDecrypt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.batchEquiv_shamir_bsgsDiag_bgvDecrypt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bsgsDiag_ckksDecrypt_error_le`: `(k + 1)`-of-`n` Shamir
  1-round smudged BSGS decryption across BFV, BGV, and CKKS.
* `Cslib.Crypto.RLWE.ThresholdFHE.threshold_bsgsDiag_partialDecrypt_multi_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamir_bsgsDiag_multiShamir_closeTo`: `Q`-query statistical
  smudging simulation bounds on collective-key `bsgsDiag` outputs.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
-/

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Negacyclic Cslib.Probability
open Cslib.Crypto.RLWE.SlotBatching
open scoped NNReal

public section

/-! ### 1. Collective-Key BSGS Phase and Noise Bound -/

private theorem bsgsDiag_single_phase {m q : ℕ} (b ℓ : ℕ)
    (bK gK : Fin 1 → KeySwitchKey (2 ^ m) q ℓ) (d : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (s : Negacyclic (ZMod q) (2 ^ m)) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v) :
    (bsgsDiag b ℓ 1 1 bK gK d ct).phase s = castPoly (bsgsPoly d v) := by
  have hmul_eq : bsgsDiag b ℓ 1 1 bK gK d ct = ct.mulConst (castPoly (d 0 0)) := by
    simp only [bsgsDiag, Fin.sum_univ_one, Fin.val_zero, zero_mul, rotStep_zero]
  rw [hmul_eq, Ciphertext.phase_mulConst, hph, ← map_mul]
  simp only [bsgsPoly, Fin.sum_univ_one, Fin.val_zero, zero_mul, add_zero,
    galoisAutomorph_powMod_five, pow_zero, galoisAutomorph_one]

private theorem rotStep_collective_zero_phase {m q b ℓ : ℕ}
    (a : Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) (sh : Fin 0 → KeySwitchKey (2 ^ m) q ℓ)
    (r : ℕ) (ct : Ciphertext (2 ^ m) q) :
    (rotStep b ℓ r (collectiveAutKey a sh) ct).phase 0 =
      galoisAutomorph (Nat.powMod 5 r (2 * 2 ^ m)) (odd_powMod_five m r) (ct.phase 0) := by
  by_cases hr : r = 0
  · subst hr
    simp only [rotStep_zero, galoisAutomorph_powMod_five, pow_zero, galoisAutomorph_one]
  · simp only [rotStep, hr, ↓reduceIte, automorphKeySwitch, keySwitch, keySwitchWith,
      collectiveAutKey, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
      sub_zero, Ciphertext.phase, Ciphertext.mapAut]

private theorem bsgsDiag_collective_zero_phase {m q b ℓ n₁ n₂ : ℕ}
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin 0 → KeySwitchKey (2 ^ m) q ℓ)
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin 0 → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (hph0 : ct.body = castPoly v) :
    (bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct).phase 0 =
        castPoly (bsgsPoly diagPt v) := by
  simp only [bsgsDiag, bsgsPoly, Ciphertext.phase, mul_zero, sub_zero]
  simp_rw [show ∀ (i : Fin n₂) (c : Ciphertext (2 ^ m) q),
      (rotStep b ℓ (i.val * n₁) (collectiveAutKey (a_giant i) (giantShares i)) c).body =
        galoisAutomorph (5 ^ (i.val * n₁)) (Odd.pow odd_five) c.body
      from fun i c => by simpa only [Ciphertext.phase, mul_zero, sub_zero,
        galoisAutomorph_powMod_five] using
        rotStep_collective_zero_phase (a_giant i) (giantShares i) (i.val * n₁) c]
  simp only [Ciphertext.mulConst, map_sum, map_mul,
    show ∀ (j : Fin n₁), (rotStep b ℓ j.val (collectiveAutKey (a_baby j) (babyShares j)) ct).body
        = galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly v)
      from fun j => by simpa only [Ciphertext.phase, mul_zero, sub_zero, hph0,
        galoisAutomorph_powMod_five] using
        rotStep_collective_zero_phase (a_baby j) (babyShares j) j.val ct,
    ← mapPoly_galoisAutomorph, galoisAutomorph_comp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [castPoly, galoisAutomorph_powMod_five, ← pow_add]

/-- Aggregating honest `collectiveAutKeyShare` shares under additive secret sharing
`s = ∑ i : Fin n, s_share i` yields a valid base-`2 ^ b` BSGS evaluation `bsgsDiag`, where `B_e`
bounds each party's share error, `n * B_e` bounds the summed unscaled KSK-entry error, and `e_ks`
is bounded by `bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))`. Requires
no `[NeZero q]` and skips key-switching hypotheses whenever `n = 0`, `n₁ = 0`, `n₂ = 0`, or
`n₁ = n₂ = 1` (and guards `hdiag` by `n ≠ 0 → 1 < n₁ →`, using a finite maximum on
`n₁ = 1, 1 < n₂` where `bsgsKsFactor` ignores `B_d`). -/
theorem collectiveBsgsDiag_phase_and_noise_le {m q n n₁ n₂ : ℕ}
    (b ℓ η B_e B_d : ℕ)
    (hq : n ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare η b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : 0 < n₂ → ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : 0 < n₁ → ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare η b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : 0 < n₁ → ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : n ≠ 0 → 1 < n₁ → ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (hph : 0 < n₁ → 0 < n₂ → ct.phase (∑ i : Fin n, s_share i) = castPoly v) :
    let babyKeys := fun j => collectiveAutKey (a_baby j) (babyShares j)
    let giantKeys := fun j => collectiveAutKey (a_giant j) (giantShares j)
    ∃ e_ks : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct).phase (∑ i : Fin n, s_share i) =
        castPoly (bsgsPoly diagPt v + (η : ℤ) • e_ks) ∧
      ∀ l : Fin (2 ^ m), |e_ks.coeffs l| ≤
        ((bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ) := by
  have h0_bd (B : ℕ) (l : Fin (2 ^ m)) : |(0 : Negacyclic ℤ (2 ^ m)).coeffs l| ≤ (B : ℤ) := by
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
    exact Int.natCast_nonneg B
  by_cases h12 : n₁ = 0 ∨ n₂ = 0
  · exact ⟨0, by rcases h12 with rfl | rfl <;> simp [bsgsDiag, bsgsPoly, Ciphertext.phase], h0_bd _⟩
  push Not at h12
  have ⟨hn₁, hn₂⟩ : 0 < n₁ ∧ 0 < n₂ := ⟨Nat.pos_of_ne_zero h12.1, Nat.pos_of_ne_zero h12.2⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hph0 : ct.body = castPoly v := by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, Ciphertext.phase, mul_zero, sub_zero]
        using hph hn₁ hn₂
    exact ⟨0, by simpa only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero] using
      bsgsDiag_collective_zero_phase a_baby babyShares a_giant giantShares diagPt ct v hph0,
      h0_bd _⟩
  by_cases hrot : 1 < n₁ ∨ 1 < n₂
  · have hn0 : n ≠ 0 := hn_pos.ne'
    have ⟨hq_pos, hq_le⟩ := hq hn0 hn₁ hn₂ hrot
    have : NeZero q := ⟨hq_pos.ne'⟩
    have hbaby (j : Fin n₁) (hj : j.val ≠ 0) := isKSK_collectiveAutKey η b (5 ^ j.val)
      (Odd.pow odd_five) (a_baby j) s_share (fun i => e_baby i j) (babyShares j)
      (hshares_baby hn₂ j hj) (fun i => he_baby hn₂ i j hj)
    have hgiant (j : Fin n₂) (hj : j.val * n₁ ≠ 0) := isKSK_collectiveAutKey η b (5 ^ (j.val * n₁))
      (Odd.pow odd_five) (a_giant j) s_share (fun i => e_giant i j) (giantShares j)
      (hshares_giant hn₁ j fun hz => hj (by simp [hz]))
      (fun i => he_giant hn₁ i j fun hz => hj (by simp [hz]))
    let B_d' : ℕ := if 1 < n₁ then B_d else
      Finset.univ.sup fun p : Fin n₂ × Fin n₁ × Fin (2 ^ m) =>
        ((diagPt p.1 p.2.1).coeffs p.2.2).natAbs
    have hdiag' : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d' : ℤ) := fun i j l => by
      by_cases h1 : 1 < n₁
      · simpa only [B_d', ite_eq_left h1] using hdiag hn0 h1 i j l
      · simp only [B_d', ite_eq_right h1]
        rw [Int.abs_eq_natAbs]
        exact_mod_cast Finset.le_sup (f := fun p : Fin n₂ × Fin n₁ × Fin (2 ^ m) =>
          ((diagPt p.1 p.2.1).coeffs p.2.2).natAbs) (Finset.mem_univ (i, j, l))
    have hfac : bsgsKsFactor (2 ^ m) n₁ n₂ B_d' = bsgsKsFactor (2 ^ m) n₁ n₂ B_d := by
      by_cases h1 : 1 < n₁
      · simp [B_d', h1]
      · simp [bsgsKsFactor, show n₁ - 1 = 0 by omega]
    simpa only [hfac] using bsgsDiag_phase_and_noise_le b ℓ n₁ n₂ η (n * B_e) B_d' hq_le
      (∑ i, s_share i) (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j k => if j.val = 0 then 0 else ∑ i : Fin n, e_baby i j k)
      (fun j hj => by simpa only [ite_eq_right hj] using (hbaby j hj).1)
      (fun j k l => if hj : j.val = 0 then by simpa only [ite_eq_left hj] using h0_bd _ l
        else by simpa only [ite_eq_right hj, Nat.cast_mul] using (hbaby j hj).2 k l)
      (fun j => collectiveAutKey (a_giant j) (giantShares j))
      (fun j k => if j.val = 0 then 0 else ∑ i : Fin n, e_giant i j k)
      (fun j hj => by
        simpa only [ite_eq_right (fun hz : j.val = 0 => hj (by simp [hz]))] using (hgiant j hj).1)
      (fun j k l => if hj : j.val = 0 then by simpa only [ite_eq_left hj] using h0_bd _ l
        else by simpa only [ite_eq_right hj, Nat.cast_mul] using
          (hgiant j (Nat.mul_ne_zero hj hn₁.ne')).2 k l)
      diagPt hdiag' ct v (hph hn₁ hn₂)
  · push Not at hrot
    have h1 : n₁ = 1 := by omega
    have h2 : n₂ = 1 := by omega
    subst h1 h2
    exact ⟨0, by simpa only [smul_zero, add_zero] using
      bsgsDiag_single_phase b ℓ _ _ diagPt ct _ v (hph hn₁ hn₂), h0_bd _⟩

/-! ### 2. Additive `n`-of-`n` and Shamir `(k + 1)`-of-`n` BSGS Decryption -/

private theorem bsgsDiag_bfv_phase_and_bounds {m t q n n₁ n₂ : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_e B_d B_v : ℕ)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ)) :
    let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    ∃ v_err : Negacyclic ℤ (2 ^ m),
      ctOut.phase (∑ i : Fin n, s_share i) =
        castPoly ((BFV.delta q t : ℤ) • bsgsPoly diagPt m0 + v_err) ∧
      (∀ l, |(bsgsPoly diagPt m0).coeffs l| ≤ ((n₂ * n₁ * 2 ^ m * B_d * (t - 1) : ℕ) : ℤ)) ∧
      (∀ l, |v_err.coeffs l| ≤
        ((n₂ * n₁ * 2 ^ m * B_d * B_v +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ)) ∧
      ∀ row col, batchEquiv hm ζ hprim (castPoly (q := t) (bsgsPoly diagPt m0)) row col =
        (M row).mulVec (u row) col := by
  obtain ⟨e_ks, hp, he⟩ := collectiveBsgsDiag_phase_and_noise_le b ℓ 1 B_e B_d
    (fun hn0 _ _ h => hq hn0 h) s_share a_baby babyShares e_baby
    (fun _ => hshares_baby) (fun _ => he_baby) a_giant giantShares e_giant
    (fun _ => hshares_giant) (fun _ => he_giant) diagPt (fun _ _ => hdiag_bd) ct _ (fun _ _ => hph)
  let m0 := BFV.plainLift ((batchEquiv hm ζ hprim).symm u)
  refine ⟨bsgsPoly diagPt v + e_ks, ?_,
    abs_bsgsPoly_le hdiag_bd (BFV.abs_plainLift_le _),
    fun l => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (abs_bsgsPoly_le hdiag_bd hv l) (he l)),
    fun row col => by
      rw [castPoly, mapPoly_bsgsPoly, BFV.castPoly_plainLift,
        show (fun i j => castPoly (q := t) (diagPt i j)) =
          fun i j => diagPoly hm ζ hprim n₁ i.val j.val M from
          funext fun i => funext fun j => hdiag_mod i j,
        batchEquiv_bsgsPoly hm ζ hprim hn]
      simp only [RingEquiv.apply_symm_apply]⟩
  rw [hp]
  exact congrArg castPoly (by
    rw [bsgsPoly_add, bsgsPoly_zsmul, Nat.cast_one, one_zsmul, add_assoc])

private theorem bsgsDiag_bgv_phase_and_bounds {m t q n n₁ n₂ : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_e B_d B_v : ℕ)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare t b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare t b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      ctOut.phase (∑ i : Fin n, s_share i) = castPoly v_out ∧
      (∀ l, |v_out.coeffs l| ≤
        ((n₂ * n₁ * 2 ^ m * B_d * B_v +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t : ℕ) : ℤ)) ∧
      ∀ row col, batchEquiv hm ζ hprim (castPoly (q := t) v_out) row col =
        (M row).mulVec (u row) col := by
  obtain ⟨e_ks, hp, he⟩ := collectiveBsgsDiag_phase_and_noise_le b ℓ t B_e B_d
    (fun hn0 _ _ h => hq hn0 h) s_share a_baby babyShares e_baby
    (fun _ => hshares_baby) (fun _ => he_baby) a_giant giantShares e_giant
    (fun _ => hshares_giant) (fun _ => he_giant) diagPt (fun _ _ => hdiag_bd) ct v (fun _ _ => hph)
  refine ⟨bsgsPoly diagPt v + (t : ℤ) • e_ks, hp, fun l => ?_, fun row col => ?_⟩
  · simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add, Nat.mul_comm t] using
      (abs_add_le _ _).trans
        (add_le_add (abs_bsgsPoly_le hdiag_bd hv l) (BGV.abs_natSmul_coeffs_le (t := t) he l))
  · rw [map_add, castPoly_smul_self, add_zero, castPoly, mapPoly_bsgsPoly, hmu,
      show (fun i j => castPoly (q := t) (diagPt i j)) =
        fun i j => diagPoly hm ζ hprim n₁ i.val j.val M from
        funext fun i => funext fun j => hdiag_mod i j,
      batchEquiv_bsgsPoly hm ζ hprim hn]
    simp only [RingEquiv.apply_symm_apply]

/-- Additive `n`-of-`n` threshold BFV decryption of collective-key `bsgsDiag` recovers
`(M row).mulVec (u row) col` in every slot `(row, col)`. -/
theorem batchEquiv_threshold_bsgsDiag_bfvDecrypt {m t q n n₁ n₂ : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_e B_d B_v B_sm : ℕ)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ))
    (hsm : ∀ i : Fin n, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) + n * B_sm) +
        (q % t) * (n₂ * n₁ * 2 ^ m * B_d * (t - 1))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    batchEquiv hm ζ hprim
        (bfvDecrypt t Finset.univ ctOut (fun i => bfvPartial ctOut (s_share i) (e_sm i))) row col =
      (M row).mulVec (u row) col := by
  intro ctOut
  have hq_pos : 0 < q := by omega
  obtain ⟨v_err, hp, hm_bd, hv_bd, hslot⟩ := bsgsDiag_bfv_phase_and_bounds hm ζ hprim hn b ℓ B_e
    B_d B_v (fun hn0 h => ⟨hq_pos, hq hn0 h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant M diagPt hdiag_mod hdiag_bd ct u v hph hv
  rw [bfv_decrypt_correct_int_of_sum Finset.univ (∑ i, s_share i) s_share rfl ctOut _ v_err e_sm
    hp hm_bd hv_bd (fun i _ => hsm i)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hdec)]
  exact hslot row col

/-- Additive `n`-of-`n` threshold BGV decryption of collective-key `bsgsDiag` recovers
`(M row).mulVec (u row) col` in every slot `(row, col)`. -/
theorem batchEquiv_threshold_bsgsDiag_bgvDecrypt {m t q n n₁ n₂ : ℕ} [Fact t.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (b ℓ B_e B_d B_v B_sm : ℕ)
    (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare t b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare t b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ))
    (hsm : ∀ i : Fin n, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hdec : 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t +
        n * t * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    batchEquiv hm ζ hprim
        (bgvDecrypt t Finset.univ ctOut (fun i => bgvPartial t ctOut (s_share i) (e_sm i))) row
        col =
      (M row).mulVec (u row) col := by
  intro ctOut
  have hq_pos : 0 < q := by omega
  obtain ⟨v_out, hp, hv_bd, hslot⟩ := bsgsDiag_bgv_phase_and_bounds hm ζ hprim hn b ℓ B_e B_d B_v
    (fun hn0 h => ⟨hq_pos, hq hn0 h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant M diagPt hdiag_mod hdiag_bd ct v u hph hmu hv
  rw [bgv_decrypt_correct (∑ i, s_share i) s_share rfl ctOut v_out (castPoly (q := t) v_out) e_sm
    hp rfl hv_bd hsm hdec]
  exact hslot row col

private theorem bsgsPoly_ckks_approx_error_le {m n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (hm : 1 ≤ m) (b ℓ : ℕ)
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (msg err : Negacyclic ℤ (2 ^ m))
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err)
    (r : Fin (2 ^ m / 2)) :
    ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (bsgsPoly preDiag (msg + err)) r -
      M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤
      CKKS.bsgsDiagApproxErrBound hn b ℓ 0 M_target ε_diag B_msg B_err r := by
  let e : Fin n₂ × Fin n₁ ≃ Fin (2 ^ m / 2) := finProdFinEquiv.trans (finCongr hn)
  have _ : NeZero (2 ^ m / 2) := ⟨(halfDim_pos hm).ne'⟩
  have hre {α : Type} [AddCommMonoid α] (f : Fin (2 ^ m / 2) → α) :
      ∑ c, f c = ∑ i : Fin n₂, ∑ j : Fin n₁, f (r + e (i, j)) := by
    rw [← Fintype.sum_equiv (Equiv.addLeft r) (fun c => f (r + c)) f (fun _ => rfl),
      ← Fintype.sum_equiv e (fun p => f (r + e p)) _ (fun _ => rfl), Fintype.sum_prod_type]
  have hlhs : CKKS.embedInt (pow_ne_zero m two_ne_zero) (bsgsPoly preDiag (msg + err)) r =
      ∑ i : Fin n₂, ∑ j : Fin n₁,
        CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j)
          (r + ⟨i.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt
            (Nat.zero_lt_of_lt j.isLt)⟩) *
        CKKS.embedInt (pow_ne_zero m two_ne_zero) (msg + err) (r + e (i, j)) := by
    rw [CKKS.embedInt_apply, mapPoly_bsgsPoly, bsgsPoly_eq_nested]
    simp only [map_sum, Finset.sum_apply, CKKS.canonicalEmbed_automorph_five_pow hm,
      map_mul, Pi.mul_apply, ← CKKS.embedInt_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· * ·) (congrArg _ (Fin.ext (by simp [Fin.val_add])))
        (congrArg _ (Fin.ext (by simp [e, Fin.val_add, add_comm, add_left_comm, mul_comm])))
  rw [hlhs, Matrix.mulVec, dotProduct,
    hre (fun c => M_target r c * CKKS.embedInt (pow_ne_zero m two_ne_zero) msg c),
    ← Finset.sum_sub_distrib, CKKS.bsgsDiagApproxErrBound, hre (fun c => ‖M_target r c‖)]
  calc _ ≤ ∑ i : Fin n₂, ∑ j : Fin n₁, (ε_diag * B_msg +
        (‖M_target r (r + e (i, j))‖ + ε_diag) * B_err) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        let iS : Fin (2 ^ m / 2) :=
          ⟨i.val * n₁, hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩
        have h2 : (r + iS) + ⟨j.val, lt_of_lt_of_le j.isLt (hn ▸ Nat.le_mul_of_pos_left n₁
            (Nat.zero_lt_of_lt i.isLt))⟩ = r + e (i, j) := Fin.ext (by
          simp [iS, e, Fin.add_def, add_comm, add_left_comm, mul_comm])
        have hd_ij := happrox i j (r + iS)
        rw [add_sub_cancel_right, h2] at hd_ij
        have ha_ij : ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) (r + iS)‖ ≤
            ‖M_target r (r + e (i, j))‖ + ε_diag := by
          linarith [norm_sub_norm_le
            (CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) (r + iS))
            (M_target r (r + e (i, j))), hd_ij]
        rw [map_add, Pi.add_apply, show ∀ a b c d : ℂ, a * (c + d) - b * c =
          (a - b) * c + a * d from fun _ _ _ _ => by ring]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_mul _ _).trans_le (mul_le_mul hd_ij (hmsg _) (norm_nonneg _)
            ((norm_nonneg _).trans hd_ij)))
          ((norm_mul _ _).trans_le (mul_le_mul ha_ij (hBerr _) (norm_nonneg _)
            ((norm_nonneg _).trans ha_ij)))))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← hn, Nat.cast_mul]
      ring

private theorem bsgsDiag_ckks_phase_and_coeff_le {m q n n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) (hm : 1 ≤ m)
    (b ℓ B_e : ℕ) (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly (msg + err))
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err)
    {B_out : ℝ}
    (hB_out : ∀ j : Fin (2 ^ m / 2),
      (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err j < B_out) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) preDiag ct
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      ctOut.phase (∑ i : Fin n, s_share i) = castPoly v_out ∧
      (∀ r : Fin (2 ^ m / 2),
        ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out r -
          M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err r) ∧
      ∀ l : Fin (2 ^ m), |(v_out.coeffs l : ℝ)| < B_out := by
  have hphase_err : ∃ v_out : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
        (fun j => collectiveAutKey (a_giant j) (giantShares j)) preDiag ct).phase
          (∑ i : Fin n, s_share i) = castPoly v_out ∧
      ∀ r : Fin (2 ^ m / 2),
        ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out r -
          M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) r‖ ≤
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · obtain ⟨e_ks, hp, he⟩ := collectiveBsgsDiag_phase_and_noise_le b ℓ 1 B_e 0
        (fun h => (h rfl).elim) s_share a_baby babyShares e_baby
        (fun _ _ _ i => i.elim0) (fun _ i => i.elim0) a_giant giantShares e_giant
        (fun _ _ _ i => i.elim0) (fun _ i => i.elim0) preDiag (fun h => (h rfl).elim) ct
        (msg + err) (fun _ _ => hph)
      have h0 : e_ks = 0 := Negacyclic.ext (funext fun l => abs_nonpos_iff.mp
        (by simpa only [zero_mul, mul_zero, Nat.cast_zero] using he l))
      exact ⟨bsgsPoly preDiag (msg + err), by simpa only [h0, smul_zero, add_zero] using hp,
        fun r => by simpa only [zero_mul] using
          bsgsPoly_ckks_approx_error_le hn hm b ℓ preDiag M_target happrox msg err hmsg hBerr r⟩
    · have hbaby (j : Fin n₁) (hj : 0 < j.val) :=
        isKSK_collectiveAutKey 1 b (5 ^ j.val) (Odd.pow odd_five) (a_baby j) s_share
          (fun i => e_baby i j) (babyShares j) (hshares_baby j hj.ne')
          (fun i => he_baby i j hj.ne')
      have hgiant (j : Fin n₂) (hj : 0 < j.val) :=
        isKSK_collectiveAutKey 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five) (a_giant j) s_share
          (fun i => e_giant i j) (giantShares j) (hshares_giant j hj.ne')
          (fun i => he_giant i j hj.ne')
      exact CKKS.bsgsDiag_approx_phase_and_error_le hn b ℓ (n * B_e) (fun _ h => hq hn_pos.ne' h)
        (∑ i, s_share i) (fun j => collectiveAutKey (a_baby j) (babyShares j))
        (fun j => collectiveAutKey (a_giant j) (giantShares j))
        (fun j k => ∑ i : Fin n, e_baby i j k) (fun j k => ∑ i : Fin n, e_giant i j k)
        (fun _ j hj => by simpa only [Nat.cast_one, one_smul] using (hbaby j hj).1)
        (fun _ j hj => by simpa only [Nat.cast_one, one_smul] using (hgiant j hj).1)
        (fun _ j hj k l => (hbaby j hj).2 k l) (fun _ j hj k l => (hgiant j hj).2 k l)
        preDiag M_target happrox ct msg err (fun _ => hph) hmsg hBerr
  obtain ⟨v_out, hp, hbd⟩ := hphase_err
  have hmv_bd (j : Fin (2 ^ m / 2)) :
      ‖M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) j‖ ≤
        (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmsg c) (norm_nonneg _))
  have hv_lt (j : Fin (2 ^ m / 2)) :
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j‖ < B_out := by
    have htri := norm_add_le
      (CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j -
        M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) j)
      (M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) j)
    rw [sub_add_cancel] at htri
    linarith [htri, hbd j, hmv_bd j, hB_out j]
  let M_max := Finset.univ.sup' ⟨⟨0, halfDim_pos hm⟩, Finset.mem_univ _⟩
    fun j : Fin (2 ^ m / 2) => ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out j‖
  have hM_lt : M_max < B_out := (Finset.sup'_lt_iff _).mpr fun j _ => hv_lt j
  refine ⟨v_out, hp, hbd, fun l => lt_of_le_of_lt ?_ hM_lt⟩
  exact CKKS.abs_coeffs_int_le_of_embedInt hm v_out
    (fun j => Finset.le_sup' (f := fun k => ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out k‖)
      (Finset.mem_univ j)) l

private theorem ckks_mulVec_div_cancel {m : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) (msg : Negacyclic ℤ (2 ^ m))
    (j : Fin (2 ^ m / 2)) :
    (Δ : ℂ) * M.mulVec
        (fun c => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg c / (Δ : ℂ)) j =
      M.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) j := by
  have h := congrFun (M.mulVec_smul (Δ : ℂ)
    (fun c => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg c / (Δ : ℂ))) j
  have hcancel : (Δ : ℂ) • (fun c => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg c / (Δ : ℂ)) =
      CKKS.embedInt (pow_ne_zero m two_ne_zero) msg := funext fun c => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hΔ.ne')]
  rw [hcancel] at h
  exact h.symm

/-- Additive `n`-of-`n` threshold CKKS approximate decryption error bound for collective-key
`bsgsDiag`, reusing `CKKS.bsgsDiag_approx_phase_and_error_le` and `CKKS.norm_decode_sub_le`. -/
theorem threshold_bsgsDiag_ckksDecrypt_error_le {m q n n₁ n₂ : ℕ}
    (hn : n₂ * n₁ = 2 ^ m / 2) {Δ : ℝ} (hΔ : 0 < Δ)
    (b ℓ B_e B_sm : ℕ) (hq : n ≠ 0 → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun k => castPoly (e_baby i j k)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_baby i j k).coeffs l| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun k => castPoly (e_giant i j k)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ k l, |(e_giant i j k).coeffs l| ≤ (B_e : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (r : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) r -
        M_target (r - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (r + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly (msg + err))
    (hmsg : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg r‖ ≤ B_msg)
    (hBerr : ∀ r : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err r‖ ≤ B_err)
    (hsm : ∀ i : Fin n, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2),
      (∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
        CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err j +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (r : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) preDiag ct
    ‖ckksDecrypt (pow_ne_zero m two_ne_zero) Δ Finset.univ ctOut
        (fun i => partialScaled 1 ctOut (s_share i) (e_sm i)) r -
      M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) r‖ ≤
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err r +
        ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ctOut
  have hm : 1 ≤ m := one_le_of_fin_half r
  have ⟨hn₁, hn₂⟩ : 0 < n₁ ∧ 0 < n₂ :=
    ⟨Nat.pos_of_mul_pos_left (hn ▸ halfDim_pos hm),
      Nat.pos_of_mul_pos_right (hn ▸ halfDim_pos hm)⟩
  have hBmsg_nn : 0 ≤ B_msg := (norm_nonneg _).trans (hmsg r)
  have hBerr_nn : 0 ≤ B_err := (norm_nonneg _).trans (hBerr r)
  have hε_nn : 0 ≤ ε_diag := (norm_nonneg _).trans (happrox ⟨0, hn₂⟩ ⟨0, hn₁⟩ r)
  have hq_pos : 0 < q := by
    have hbd_nn := CKKS.bsgsDiagApproxErrBound_nonneg hn b ℓ (n * B_e) M_target
      (r := r) hε_nn (fun _ => hBmsg_nn) (fun _ => hBerr_nn)
    have hsum_nn : 0 ≤ (∑ c : Fin (2 ^ m / 2), ‖M_target r c‖) * B_msg :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hBmsg_nn
    have hq_r : (0 : ℝ) < (q : ℝ) := by
      linarith [hnowrap r, hbd_nn, hsum_nn,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) B_sm)]
    exact_mod_cast hq_r
  obtain ⟨v_out, hp, hbd, hvc⟩ := bsgsDiag_ckks_phase_and_coeff_le hn hm b ℓ B_e
    (fun hn0 h => ⟨hq_pos, hq hn0 h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant preDiag M_target happrox ct msg err hph
    hmsg hBerr (B_out := (q : ℝ) / 2 - (n : ℝ) * (B_sm : ℝ)) (fun j => by linarith [hnowrap j])
  have hsm_l (l : Fin (2 ^ m)) : |((∑ i : Fin n, e_sm i).coeffs l : ℝ)| ≤ (n : ℝ) * (B_sm : ℝ) := by
    exact_mod_cast (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul] using
      Negacyclic.abs_sum_coeffs_le Finset.univ e_sm l (fun i _ => hsm i l) :
      |(∑ i : Fin n, e_sm i).coeffs l| ≤ (n : ℤ) * (B_sm : ℤ))
  have hno (l : Fin (2 ^ m)) : |((v_out - ∑ i : Fin n, e_sm i).coeffs l : ℝ)| < (q : ℝ) / 2 := by
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    linarith [abs_sub (v_out.coeffs l : ℝ) ((∑ i : Fin n, e_sm i).coeffs l : ℝ), hvc l, hsm_l l]
  rw [ckksDecrypt_eq, combine_scaled_eq Finset.univ 1 (∑ i, s_share i) s_share rfl ctOut e_sm,
    hp, one_smul, ← map_sub, CKKS.centerLiftPoly_castPoly_eq_of_real hno]
  refine CKKS.norm_decode_sub_le (pow_ne_zero m two_ne_zero) hΔ _ _ r ?_
  have hsm_emb : ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (∑ i : Fin n, e_sm i) r‖ ≤
      ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * (B_sm : ℝ)) :=
    CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) _ hsm_l r
  rw [map_sub, Pi.sub_apply, ckks_mulVec_div_cancel hΔ M_target msg r,
    show CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out r -
      CKKS.embedInt (pow_ne_zero m two_ne_zero) (∑ i : Fin n, e_sm i) r -
      M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) r =
      (CKKS.embedInt (pow_ne_zero m two_ne_zero) v_out r -
        M_target.mulVec (CKKS.embedInt (pow_ne_zero m two_ne_zero) msg) r) -
      CKKS.embedInt (pow_ne_zero m two_ne_zero) (∑ i : Fin n, e_sm i) r by ring]
  exact (norm_sub_le _ _).trans (add_le_add (hbd r) hsm_emb)

/-- Shamir `(k + 1)`-of-`n` threshold BFV decryption of collective-key `bsgsDiag` recovers
`(M row).mulVec (u row) col` for any qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem batchEquiv_shamir_bsgsDiag_bfvDecrypt {m t q k n n₁ n₂ : ℕ} [Fact t.Prime] [Fact q.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (b ℓ B_e B_d B_v B_sm : ℕ) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) (v : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u) + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hdec : 2 * (t * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) +
        S.card * Nat.factorial n ^ 2 * B_sm) +
        (q % t) * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * (t - 1)))) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    batchEquiv hm ζ hprim
        (shamirBfvDecrypt t hcop S ctOut
          (fun i => shamirPartial n 1 ctOut (shamirShare hkn hnq r (∑ j, s_share j) i) (e_sm i)))
        row col =
      (M row).mulVec (u row) col := by
  intro ctOut
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨v_err, hp, hm_bd, hv_bd, hslot⟩ := bsgsDiag_bfv_phase_and_bounds hm ζ hprim hn b ℓ B_e
    B_d B_v (fun _ h => ⟨hq_pos, hq h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant M diagPt hdiag_mod hdiag_bd ct u v hph hv
  rw [shamirBfvDecrypt_correct_int hkn hnq hcop r (∑ j, s_share j) S hS ctOut _ v_err e_sm
    hp hm_bd hv_bd hsm hdec]
  exact hslot row col

/-- Shamir `(k + 1)`-of-`n` threshold BGV decryption of collective-key `bsgsDiag` recovers
`(M row).mulVec (u row) col` for any qualifying committee `S` (`k + 1 ≤ S.card`). -/
theorem batchEquiv_shamir_bsgsDiag_bgvDecrypt {m t q k n n₁ n₂ : ℕ} [Fact t.Prime] [Fact q.Prime]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (hn : n₂ * n₁ = 2 ^ m / 2) (hkn : k < n) (hnq : n < q)
    (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (b ℓ B_e B_d B_v B_sm : ℕ) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare t b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare t b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod t))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag_mod : ∀ i j, castPoly (q := t) (diagPt i j) = diagPoly hm ζ hprim n₁ i.val j.val M)
    (hdiag_bd : ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t)
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly v)
    (hmu : castPoly (q := t) v = (batchEquiv hm ζ hprim).symm u)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hdec : 2 * (Nat.factorial n ^ 2 * (n₂ * n₁ * 2 ^ m * B_d * B_v +
        bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) * t) +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q)
    (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt ct
    batchEquiv hm ζ hprim
        (shamirBgvDecrypt t hcop S ctOut
          (fun i => shamirPartial n (t : ℤ) ctOut
            (shamirShare hkn hnq r (∑ j, s_share j) i) (e_sm i)))
        row col =
      (M row).mulVec (u row) col := by
  intro ctOut
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨v_out, hp, hv_bd, hslot⟩ := bsgsDiag_bgv_phase_and_bounds hm ζ hprim hn b ℓ B_e B_d B_v
    (fun _ h => ⟨hq_pos, hq h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant M diagPt hdiag_mod hdiag_bd ct v u hph hmu hv
  rw [shamirBgvDecrypt_correct hkn hnq hcop r (∑ j, s_share j) S hS ctOut v_out
    (castPoly (q := t) v_out) e_sm hp rfl hv_bd hsm hdec]
  exact hslot row col

/-- Shamir `(k + 1)`-of-`n` threshold CKKS approximate decryption error bound for collective-key
`bsgsDiag`, reusing `CKKS.bsgsDiag_approx_phase_and_error_le`, `shamirCombine_scaled_eq`, and
`CKKS.norm_decode_sub_le` (exact `(n!) ^ 2`-scaled Lagrange reconstruction). -/
theorem shamir_bsgsDiag_ckksDecrypt_error_le {m q k n n₁ n₂ : ℕ} [Fact q.Prime]
    (hn : n₂ * n₁ = 2 ^ m / 2) (hkn : k < n) (hnq : n < q)
    {Δ : ℝ} (hΔ : 0 < Δ) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (r_sh : Fin (2 ^ m) → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (b ℓ B_e B_sm : ℕ) (hq : (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare 1 b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare 1 b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : ∀ i j, j.val ≠ 0 → ∀ l idx, |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (preDiag : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (M_target : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ) {ε_diag B_msg B_err : ℝ}
    (happrox : ∀ (i : Fin n₂) (j : Fin n₁) (idx : Fin (2 ^ m / 2)),
      ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) (preDiag i j) idx -
        M_target (idx - ⟨i.val * n₁,
            hn ▸ Nat.mul_lt_mul_of_pos_right i.isLt (Nat.zero_lt_of_lt j.isLt)⟩)
          (idx + ⟨j.val, lt_of_lt_of_le j.isLt
            (hn ▸ Nat.le_mul_of_pos_left n₁ (Nat.zero_lt_of_lt i.isLt))⟩)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m))
    (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase (∑ i : Fin n, s_share i) = castPoly (msg + err))
    (hmsg : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) msg idx‖ ≤ B_msg)
    (hBerr : ∀ idx : Fin (2 ^ m / 2), ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) err idx‖ ≤ B_err)
    (hsm : ∀ i ∈ S, ∀ l : Fin (2 ^ m), |(e_sm i).coeffs l| ≤ (B_sm : ℤ))
    (hnowrap : ∀ j : Fin (2 ^ m / 2),
      ((Nat.factorial n ^ 2 : ℕ) : ℝ) *
        ((∑ c : Fin (2 ^ m / 2), ‖M_target j c‖) * B_msg +
          CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err j) +
        ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2)
    (idx : Fin (2 ^ m / 2)) :
    let ctOut := bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) preDiag ct
    ‖ckksShamirDecrypt (pow_ne_zero m two_ne_zero) Δ S ctOut
        (fun i => shamirPartial n 1 ctOut (shamirShare hkn hnq r_sh (∑ j, s_share j) i) (e_sm i))
        idx -
      M_target.mulVec (fun j => CKKS.embedInt (pow_ne_zero m two_ne_zero) msg j / (Δ : ℂ)) idx‖ ≤
      (CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err idx +
        ((2 ^ m : ℕ) : ℝ) * ((S.card : ℝ) * (B_sm : ℝ))) / Δ := by
  intro ctOut
  have hm : 1 ≤ m := one_le_of_fin_half idx
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hN_pos : (0 : ℝ) < ((Nat.factorial n ^ 2 : ℕ) : ℝ) := by positivity
  obtain ⟨v_out, hp, hbd, hvc⟩ := bsgsDiag_ckks_phase_and_coeff_le hn hm b ℓ B_e
    (fun _ h => ⟨hq_pos, hq h⟩) s_share a_baby babyShares e_baby hshares_baby he_baby
    a_giant giantShares e_giant hshares_giant he_giant preDiag M_target happrox ct msg err hph
    hmsg hBerr
    (B_out := ((q : ℝ) / 2 - ((S.card * Nat.factorial n ^ 2 : ℕ) : ℝ) * (B_sm : ℝ)) /
      ((Nat.factorial n ^ 2 : ℕ) : ℝ))
    (fun j => (lt_div_iff₀' hN_pos).mpr (by linarith [hnowrap j]))
  let N : ℕ := Nat.factorial n ^ 2
  let eSum := ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hlag_l (l : Fin (2 ^ m)) : |(eSum.coeffs l : ℝ)| ≤ ((S.card * N : ℕ) : ℝ) * (B_sm : ℝ) := by
    exact_mod_cast abs_sum_lagrangeInt_smul_le S e_sm hsm l
  have hno (l : Fin (2 ^ m)) : |(((N : ℤ) • v_out - eSum).coeffs l : ℝ)| < (q : ℝ) / 2 := by
    have h1 : |(((N : ℤ) • v_out).coeffs l : ℝ)| < (q : ℝ) / 2 - ((S.card * N : ℕ) : ℝ) * B_sm := by
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul,
        Int.cast_natCast, Nat.abs_cast]
      exact (lt_div_iff₀' hN_pos).mp (hvc l)
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub]
    linarith [abs_sub (((N : ℤ) • v_out).coeffs l : ℝ) (eSum.coeffs l : ℝ), h1, hlag_l l]
  rw [ckksShamirDecrypt_eq,
    shamirCombine_scaled_eq 1 hkn hnq r_sh (∑ j, s_share j) S hS ctOut e_sm, hp, one_smul,
    ← BGV.castPoly_smul_nat, ← map_sub, CKKS.centerLiftPoly_castPoly_eq_of_real hno]
  refine (CKKS.norm_decode_sub_le (pow_ne_zero m two_ne_zero) (mul_pos hN_pos hΔ) _ _ idx
    (B := (N : ℝ) * CKKS.bsgsDiagApproxErrBound hn b ℓ (n * B_e) M_target ε_diag B_msg B_err idx +
      ((2 ^ m : ℕ) : ℝ) * (((S.card * N : ℕ) : ℝ) * (B_sm : ℝ))) ?_).trans ?_
  · let em := CKKS.embedInt (pow_ne_zero m two_ne_zero)
    have hsc : (((N : ℝ) * Δ : ℝ) : ℂ) * M_target.mulVec (fun j => em msg j / (Δ : ℂ)) idx =
        (N : ℂ) * M_target.mulVec (em msg) idx := by
      rw [Complex.ofReal_mul, mul_assoc, ckks_mulVec_div_cancel hΔ M_target msg idx]
      norm_cast
    rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, hsc, zsmul_eq_mul,
      show (((N : ℤ) : ℂ) * em v_out idx - em eSum idx - (N : ℂ) * M_target.mulVec (em msg) idx) =
        (N : ℂ) * (em v_out idx - M_target.mulVec (em msg) idx) - em eSum idx by
          push_cast
          ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_
      (CKKS.norm_embedInt_le (pow_ne_zero m two_ne_zero) _ hlag_l idx))
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hbd idx) hN_pos.le
  · dsimp only [N]
    rw [div_le_div_iff₀ (mul_pos hN_pos hΔ) hΔ]
    refine le_of_eq ?_
    push_cast
    ring

/-! ### 3. `Q`-Query Smudging Simulation -/

private theorem bsgsDiag_scaled_err_decomp {m q n n₁ n₂ Q : ℕ}
    (scale b ℓ B_e B_d : ℕ)
    (hq : Q ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → 0 < q ∧ q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : Q ≠ 0 → 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare scale b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : Q ≠ 0 → 0 < n₂ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : Q ≠ 0 → 0 < n₁ → ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare scale b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : Q ≠ 0 → 0 < n₁ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : Q ≠ 0 → ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (cts : Fin Q → Ciphertext (2 ^ m) q) (msgs errs_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_in : Fin Q → ℕ)
    (hph : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, (cts r).phase (∑ i, s_share i) =
      castPoly (msgs r + (scale : ℤ) • errs_in r))
    (hB_in : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, ∀ l, |(errs_in r).coeffs l| ≤ (B_in r : ℤ)) :
    let ctOuts := fun r => bsgsDiag b ℓ n₁ n₂
      (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt (cts r)
    ∃ errs_out : Fin Q → Negacyclic ℤ (2 ^ m),
      (∀ r : Fin Q, (ctOuts r).phase (∑ i, s_share i) =
        castPoly (bsgsPoly diagPt (msgs r)) + castPoly ((scale : ℤ) • errs_out r)) ∧
      ∀ r : Fin Q, ∀ l, |(errs_out r).coeffs l| ≤
        ((n₂ * n₁ * 2 ^ m * B_d * B_in r +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ) := by
  have hex (r : Fin Q) : ∃ e : Negacyclic ℤ (2 ^ m),
      (bsgsDiag b ℓ n₁ n₂ (fun j => collectiveAutKey (a_baby j) (babyShares j))
        (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt (cts r)).phase
          (∑ i, s_share i) =
        castPoly (bsgsPoly diagPt (msgs r)) + castPoly ((scale : ℤ) • e) ∧
      ∀ l, |e.coeffs l| ≤
        ((n₂ * n₁ * 2 ^ m * B_d * B_in r +
          bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e)) : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · exact ⟨0, by simp [bsgsDiag, bsgsPoly, Ciphertext.phase], fun _ => by
        simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
        exact Int.natCast_nonneg _⟩
    rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · exact ⟨0, by simp [bsgsDiag, bsgsPoly, Ciphertext.phase], fun _ => by
        simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
        exact Int.natCast_nonneg _⟩
    have hQ : Q ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
    obtain ⟨e_ks, hp, he⟩ := collectiveBsgsDiag_phase_and_noise_le b ℓ scale B_e B_d
      (fun _ => hq hQ) s_share a_baby babyShares e_baby
      (hshares_baby hQ) (he_baby hQ) a_giant giantShares e_giant
      (hshares_giant hQ) (he_giant hQ) diagPt (fun _ _ => hdiag hQ) (cts r) _
      (fun _ _ => hph hn₁ hn₂ r)
    refine ⟨bsgsPoly diagPt (errs_in r) + e_ks, ?_, fun l => by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (abs_bsgsPoly_le (hdiag hQ) (hB_in hn₁ hn₂ r) l) (he l))⟩
    rw [hp, ← map_add]
    exact congrArg castPoly (by
      rw [bsgsPoly_add, bsgsPoly_zsmul, smul_add, add_assoc])
  exact ⟨fun r => (hex r).choose, fun r => (hex r).choose_spec.1, fun r => (hex r).choose_spec.2⟩

/-- `Q`-query additive `n`-of-`n` smudging simulation bound for collective-key `bsgsDiag` outputs
against any proper corrupt coalition `C ≠ Finset.univ`, covering BFV/CKKS (`scale = 1`) and BGV
(`scale = t`). The simulator receives the unreduced target phase
`castPoly (bsgsPoly diagPt (msgs r))` (not a reduced mod-`t` lift, so mod-`t` carries are not
absorbed into `errs_out`), `multiAdditiveReal` resamples a fresh sharing of `∑ i, s_share i`
independent of `s_share` and omits `babyShares`/`giantShares` from the view, and
`multiAdditiveSim` is a `noncomputable` ideal `PMF` with no PPT witness. -/
theorem threshold_bsgsDiag_partialDecrypt_multi_closeTo {m q n n₁ n₂ Q B_sm : ℕ} [NeZero q]
    (scale b ℓ B_e B_d : ℕ)
    (hq : Q ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : Q ≠ 0 → 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare scale b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : Q ≠ 0 → 0 < n₂ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : Q ≠ 0 → 0 < n₁ → ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare scale b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : Q ≠ 0 → 0 < n₁ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : Q ≠ 0 → ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (cts : Fin Q → Ciphertext (2 ^ m) q) (msgs errs_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_in : Fin Q → ℕ)
    (hph : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, (cts r).phase (∑ i, s_share i) =
      castPoly (msgs r + (scale : ℤ) • errs_in r))
    (hB_in : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, ∀ l, |(errs_in r).coeffs l| ≤ (B_in r : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let ctOuts := fun r => bsgsDiag b ℓ n₁ n₂
      (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt (cts r)
    CloseTo (multiAdditiveReal (scale : ℤ) B_sm (∑ i, s_share i) ctOuts C)
      (multiAdditiveSim (scale : ℤ) B_sm ctOuts
        (fun r => castPoly (bsgsPoly diagPt (msgs r))) C hC)
      (∑ r : Fin Q,
        ((((2 ^ m *
          (n₂ * n₁ * 2 ^ m * B_d * B_in r +
            bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0))) := by
  intro ctOuts
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨errs_out, hp, he⟩ := bsgsDiag_scaled_err_decomp scale b ℓ B_e B_d
    (fun hQ h1 h2 hr => ⟨hq_pos, hq hQ h1 h2 hr⟩) s_share a_baby
    babyShares e_baby hshares_baby he_baby a_giant giantShares e_giant hshares_giant he_giant
    diagPt hdiag cts msgs errs_in B_in hph hB_in
  refine (partialDecrypt_multi_closeTo (scale : ℤ) (∑ i, s_share i) ctOuts
    (fun r => castPoly (bsgsPoly diagPt (msgs r))) errs_out _ hp he C hC).mono (le_of_eq ?_)
  exact Finset.sum_congr rfl fun r _ =>
    (fun (d B : ℕ) => show ENNReal.ofReal (((d : ℝ) * (B : ℝ)) / (2 * (B_sm : ℝ) + 1)) =
        ((((d * B : ℕ) : ℝ≥0) / (2 * B_sm + 1) : ℝ≥0) : ENNReal) by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast
      rfl) (2 ^ m) _

/-- `Q`-query Shamir `(k + 1)`-of-`n` smudging simulation bound for collective-key `bsgsDiag`
outputs against any bounded corrupt coalition `C ⊆ L` (`L.card = k`), covering BFV/CKKS
(`scale = 1`) and BGV (`scale = t`). The simulator receives the unreduced target phase
`castPoly (bsgsPoly diagPt (msgs r))` (not a reduced mod-`t` lift, so mod-`t` carries are not
absorbed into `errs_out`), `collectiveAutKey` uses `n`-of-`n` additive shares paired with a
separate `shamirShare` of `∑ i, s_share i`, `multiShamirReal` resamples a fresh sharing
independent of `s_share` and omits `babyShares`/`giantShares` from the view, and `multiShamirSim`
is a `noncomputable` ideal `PMF` with no PPT witness. -/
theorem shamir_bsgsDiag_multiShamir_closeTo {m q k n n₁ n₂ Q B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale b ℓ B_e B_d : ℕ)
    (hq : Q ≠ 0 → 0 < n₁ → 0 < n₂ → (1 < n₁ ∨ 1 < n₂) → q ≤ 2 ^ (ℓ * b))
    (s_share : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (a_baby : Fin n₁ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (babyShares : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_baby : Fin n → Fin n₁ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_baby : Q ≠ 0 → 0 < n₂ → ∀ j : Fin n₁, j.val ≠ 0 → ∀ i : Fin n,
      babyShares j i = collectiveAutKeyShare scale b (5 ^ j.val) (Odd.pow odd_five)
        (a_baby j) (s_share i) (fun l => castPoly (e_baby i j l)))
    (he_baby : Q ≠ 0 → 0 < n₂ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_baby i j l).coeffs idx| ≤ (B_e : ℤ))
    (a_giant : Fin n₂ → Fin ℓ → Negacyclic (ZMod q) (2 ^ m))
    (giantShares : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_giant : Fin n → Fin n₂ → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hshares_giant : Q ≠ 0 → 0 < n₁ → ∀ j : Fin n₂, j.val ≠ 0 → ∀ i : Fin n,
      giantShares j i = collectiveAutKeyShare scale b (5 ^ (j.val * n₁)) (Odd.pow odd_five)
        (a_giant j) (s_share i) (fun l => castPoly (e_giant i j l)))
    (he_giant : Q ≠ 0 → 0 < n₁ → ∀ i j, j.val ≠ 0 → ∀ l idx,
      |(e_giant i j l).coeffs idx| ≤ (B_e : ℤ))
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m))
    (hdiag : Q ≠ 0 → ∀ i j l, |(diagPt i j).coeffs l| ≤ (B_d : ℤ))
    (cts : Fin Q → Ciphertext (2 ^ m) q) (msgs errs_in : Fin Q → Negacyclic ℤ (2 ^ m))
    (B_in : Fin Q → ℕ)
    (hph : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, (cts r).phase (∑ i, s_share i) =
      castPoly (msgs r + (scale : ℤ) • errs_in r))
    (hB_in : 0 < n₁ → 0 < n₂ → ∀ r : Fin Q, ∀ l, |(errs_in r).coeffs l| ≤ (B_in r : ℤ))
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k) :
    let ctOuts := fun r => bsgsDiag b ℓ n₁ n₂
      (fun j => collectiveAutKey (a_baby j) (babyShares j))
      (fun j => collectiveAutKey (a_giant j) (giantShares j)) diagPt (cts r)
    CloseTo (multiShamirReal hkn hnq (scale : ℤ) B_sm (∑ i, s_share i) ctOuts S C)
      (multiShamirSim hkn hnq (scale : ℤ) B_sm ctOuts
        (fun r => castPoly (bsgsPoly diagPt (msgs r))) S C L hCL)
      (∑ r : Fin Q,
        ((((S \ C).card * 2 ^ m * Nat.factorial n ^ 2 *
          (n₂ * n₁ * 2 ^ m * B_d * B_in r +
            bsgsKsFactor (2 ^ m) n₁ n₂ B_d * (ℓ * 2 ^ m * (2 ^ b - 1) * (n * B_e))) : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) := by
  intro ctOuts
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨errs_out, hp, he⟩ := bsgsDiag_scaled_err_decomp scale b ℓ B_e B_d
    (fun hQ h1 h2 hr => ⟨hq_pos, hq hQ h1 h2 hr⟩) s_share a_baby
    babyShares e_baby hshares_baby he_baby a_giant giantShares e_giant hshares_giant he_giant
    diagPt hdiag cts msgs errs_in B_in hph hB_in
  exact multiShamir_closeTo hkn hnq (scale : ℤ) B_sm (∑ i, s_share i) ctOuts
    (fun r => castPoly (bsgsPoly diagPt (msgs r))) errs_out _ S C L hCL hL hp he

end

/-! ### 4. Concrete Non-Vacuity, Boundary, and Negative Witnesses -/

private def witThrDiag : Fin 2 → Fin 2 → Negacyclic ℤ 8 :=
  fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then Negacyclic.ofCoeffs fun l => if l.val = 1 then 1 else 0
    else 0

private def witThrInputU : Fin 2 → Fin 4 → ZMod 17 :=
  fun r c => (r.val * 3 + c.val + 1 : ZMod 17)

private def witThrMat {ζ : ZMod 17}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ 3)) :
    Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  fun row r c =>
    let e := (finProdFinEquiv (m := 2) (n := 2)).symm (c - r)
    batchEquiv (m := 3) (by decide) ζ hprim (castPoly (q := 17) (witThrDiag e.1 e.2)) row
      (r + ⟨e.1.val * 2, by omega⟩)

private theorem witThrDiag_bd (i j : Fin 2) (l : Fin 8) :
    |(witThrDiag i j).coeffs l| ≤ (1 : ℤ) := by
  fin_cases i <;> fin_cases j <;>
    simp [witThrDiag, Negacyclic.coeffs_one] <;> split_ifs <;> norm_num

private theorem witThr_hM {ζ : ZMod 17}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ 3)) (i j : Fin 2) :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    castPoly (q := 17) (witThrDiag i j) =
      diagPoly (m := 3) (by decide) ζ hprim 2 i.val j.val (witThrMat hprim) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine (batchEquiv (m := 3) (by decide) ζ hprim).injective ?_
  ext row col
  simp only [diagPoly, RingEquiv.apply_symm_apply, witThrMat]
  have hsub : rotCol j.val col - rotCol (2 ^ 3 / 2 - (i.val * 2) % (2 ^ 3 / 2)) col =
      finProdFinEquiv (m := 2) (n := 2) (i, j) := by
    fin_cases i <;> fin_cases j <;> fin_cases col <;>
      apply Fin.ext <;> simp only [Fin.val_sub, rotCol_val, finProdFinEquiv, Equiv.coe_fn_mk] <;>
      decide
  have hadd : rotCol (2 ^ 3 / 2 - (i.val * 2) % (2 ^ 3 / 2)) col +
      ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩ = col := by
    fin_cases i <;> fin_cases col <;>
      apply Fin.ext <;> simp only [Fin.val_add, rotCol_val] <;> decide
  simp only [hsub, Equiv.symm_apply_apply, hadd]

private theorem witThrHprim : IsPrimitiveRoot (3 : ZMod 17) (2 * 2 ^ 3) :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)

private theorem witThrMsg_bd (Δ : ℝ) (hΔ : 0 ≤ Δ) (r : Fin 4) :
    ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero)
      (CKKS.encode (m := 3) (by decide) Δ (fun _ => (1 : ℂ))) r‖ ≤ Δ + 4 := by
  have h := CKKS.norm_embedInt_encode_sub_le (m := 3) (by decide) Δ (fun _ => 1) r
  have htri := norm_add_le
    (CKKS.embedInt (pow_ne_zero 3 two_ne_zero)
      (CKKS.encode (m := 3) (by decide) Δ (fun _ => 1)) r - (Δ : ℂ)) (Δ : ℂ)
  have hsub : ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero)
      (CKKS.encode (m := 3) (by decide) Δ (fun _ => 1)) r - (Δ : ℂ)‖ ≤ 4 := by
    simpa only [mul_one, CKKS.embedInt_apply, CKKS.canonicalEmbed_apply,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom] using h.trans (by norm_num)
  simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ] at htri
  linarith

private theorem witThrBgv_mu_and_bd :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let mA := (batchEquiv (m := 3) (by decide) 3 witThrHprim).symm witThrInputU
    castPoly (q := 17) (centerLiftPoly mA + (17 : ℤ) • 1) = mA ∧
      ∀ l : Fin 8, |(centerLiftPoly mA + (17 : ℤ) • (1 : Negacyclic ℤ 8)).coeffs l| ≤ (25 : ℕ) :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  let mA := (batchEquiv (m := 3) (by decide) 3 witThrHprim).symm witThrInputU
  ⟨by rw [map_add, castPoly_centerLiftPoly,
        show castPoly (q := 17) ((17 : ℤ) • (1 : Negacyclic ℤ 8)) = 0 from castPoly_smul_self 1,
        add_zero],
   fun l => (BGV.abs_encrypt_phase_le mA Negacyclic.abs_one_coeffs_le l).trans (by decide)⟩

private noncomputable def witThrCKKSMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r' c' =>
    let e := (finProdFinEquiv (m := 2) (n := 2)).symm (c' - r')
    CKKS.embedInt (pow_ne_zero 3 two_ne_zero) (witThrDiag e.1 e.2)
      (r' + ⟨e.1.val * 2, Nat.mul_lt_mul_of_pos_right e.1.isLt two_pos⟩)

private theorem witThrCKKS_approx (i j : Fin 2) (r : Fin 4) :
    ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero) (witThrDiag i j) r -
      witThrCKKSMat (r - ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩)
        (r + ⟨j.val, lt_of_lt_of_le j.isLt (by decide)⟩)‖ ≤ 0 := by
  have hsub : (r + ⟨j.val, lt_of_lt_of_le j.isLt (by decide)⟩) -
      (r - ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩) =
      finProdFinEquiv (m := 2) (n := 2) (i, j) := by
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      apply Fin.ext <;>
      simp only [Fin.val_sub, Fin.val_add, finProdFinEquiv, Equiv.coe_fn_mk]
  have hadd : (r - ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩) +
      ⟨i.val * 2, Nat.mul_lt_mul_of_pos_right i.isLt two_pos⟩ = r := by
    fin_cases i <;> fin_cases r <;> simp
  simp [witThrCKKSMat, hsub, Equiv.symm_apply_apply, hadd]

private theorem witThrCKKS_row_le (r : Fin 4) :
    (∑ c : Fin 4, ‖witThrCKKSMat r c‖) ≤ 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      if j.val = 0 then (0 : ℝ)
      else ‖witThrCKKSMat r (r + finCongr rfl (finProdFinEquiv (i, j)))‖) ≤ 1 := by
  have he (i j : Fin 2) (k : Fin 4) : ‖CKKS.embedInt (pow_ne_zero 3 two_ne_zero)
      (witThrDiag i j) k‖ ≤ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
    rw [CKKS.embedInt_apply]
    refine (CKKS.norm_canonicalEmbed_le_sum 8 (pow_ne_zero 3 two_ne_zero) _ k).trans ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_eight, witThrDiag, Negacyclic.coeffs_mapPoly, Negacyclic.coeffs_one]
  have h1 (c : Fin 4) : ‖witThrCKKSMat r c‖ ≤
      if (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
         (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0) then 1 else 0 := by
    have heq : ((finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
        (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0)) ↔
        (((finProdFinEquiv (m := 2) (n := 2)).symm (c - r)).1 = 0 ∧
          ((finProdFinEquiv (m := 2) (n := 2)).symm (c - r)).2 = 1) ∨
        (((finProdFinEquiv (m := 2) (n := 2)).symm (c - r)).1 = 1 ∧
          ((finProdFinEquiv (m := 2) (n := 2)).symm (c - r)).2 = 0) := by
      simp only [Prod.ext_iff]
    rw [witThrCKKSMat, Matrix.of_apply]
    simp only [heq]
    exact he _ _ _
  constructor
  · refine (Finset.sum_le_sum fun c _ => h1 c).trans_eq ?_
    exact_mod_cast (show (∑ c : Fin 4,
      if (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (0, 1) ∨
         (finProdFinEquiv (m := 2) (n := 2)).symm (c - r) = (1, 0) then (1 : ℕ) else 0) = 2 by
      fin_cases r <;> decide)
  · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      show (if j.val = 0 then (0 : ℝ) else
        ‖witThrCKKSMat r (r + finCongr rfl (finProdFinEquiv (i, j)))‖) ≤
        if j.val = 0 then 0
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 from ?_).trans_eq
      (by norm_num [Fin.sum_univ_two])
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simpa only [finCongr_refl, Equiv.refl_apply, add_sub_cancel_left, Equiv.symm_apply_apply,
        Prod.mk.injEq, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, zero_ne_one, and_self,
        and_false, or_false, or_true, Fin.zero_eta, Fin.mk_one] using
        h1 (r + finProdFinEquiv (m := 2) (n := 2) (0, 1))
    · exact le_rfl
    · simpa only [finCongr_refl, Equiv.refl_apply, add_sub_cancel_left, Equiv.symm_apply_apply,
        Prod.mk.injEq, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, zero_ne_one, and_self,
        and_false, or_false, or_true, Fin.mk_one, false_and, true_and, or_self] using
        h1 (r + finProdFinEquiv (m := 2) (n := 2) (1, 1))

private theorem witThr_phase {q n : ℕ} (s : Fin n → Negacyclic (ZMod q) 8)
    (v : Negacyclic ℤ 8) :
    (⟨1, 1 * (∑ i, s i) + castPoly v⟩ : Ciphertext 8 q).phase (∑ i, s i) = castPoly v := by
  simp only [Ciphertext.phase, one_mul, add_sub_cancel_left]

private theorem witThrCKKS_err_le (ℓ n : ℕ) (B_msg : ℝ) (r : Fin 4) :
    CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * 1)
      witThrCKKSMat 0 B_msg 0 r ≤ 2 * (8 * (ℓ : ℝ) * 8 * (n : ℝ)) := by
  have hrow := (witThrCKKS_row_le r).2
  have hmul := mul_le_mul_of_nonneg_right (add_le_add hrow (le_refl (1 : ℝ)))
    (show (0 : ℝ) ≤ 8 * (ℓ : ℝ) * 8 * (n : ℝ) by positivity)
  simp only [CKKS.bsgsDiagApproxErrBound, zero_mul, mul_zero, add_zero, zero_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one]
  norm_num
  simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
    zero_add, finCongr_refl, Equiv.refl_apply] using hmul.trans_eq (by ring)

private theorem witThrCKKS_row_bound (ℓ n : ℕ) (B_msg : ℝ) (hB : 0 ≤ B_msg) (j : Fin 4) :
    (∑ c : Fin 4, ‖witThrCKKSMat j c‖) * B_msg +
      CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * 1)
        witThrCKKSMat 0 B_msg 0 j ≤ 2 * B_msg + 2 * (8 * (ℓ : ℝ) * 8 * (n : ℝ)) :=
  add_le_add (mul_le_mul_of_nonneg_right (witThrCKKS_row_le j).1 hB)
    (witThrCKKS_err_le ℓ n B_msg j)

private theorem witThrCKKS_div_lt (ℓ n : ℕ) (B_msg c Δ bound : ℝ) (hΔ : 0 < Δ)
    (hnum : 2 * (8 * (ℓ : ℝ) * 8 * (n : ℝ)) + c < bound * Δ) (r : Fin 4) :
    (CKKS.bsgsDiagApproxErrBound (m := 3) (n₁ := 2) (n₂ := 2) rfl 1 ℓ (n * 1)
      witThrCKKSMat 0 B_msg 0 r + c) / Δ < bound :=
  (div_lt_iff₀ hΔ).mpr (lt_of_le_of_lt (add_le_add (witThrCKKS_err_le ℓ n B_msg r) le_rfl) hnum)

-- W1a: Additive `2`-of-`2` collective-key BSGS witness (`m = 3, d = 8, n₁ = n₂ = 2, t = 17, ζ = 3,
-- q = 2 ^ 30, b = 1, ℓ = 30, B_d = 1, B_e = 1, B_sm = 35000`): distinct nonzero shares `s 0 ≠ s 1`,
-- nontrivial diagonals, exact BGV and BFV decryption, CKKS error `< 1 / 10`, and `Q = 1` smudging
-- distance `< 1`.
private example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q : ℕ := 2 ^ 30
    let s : Fin 2 → Negacyclic (ZMod q) 8 :=
      ![1, Negacyclic.ofCoeffs fun l => if l.val = 1 then 1 else 0]
    let a : Fin 2 → Fin 30 → Negacyclic (ZMod q) 8 := fun _ _ => 1
    let bSh : Fin 2 → Fin 2 → KeySwitchKey 8 q 30 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => castPoly 1)
    let gSh : Fin 2 → Fin 2 → KeySwitchKey 8 q 30 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ (j.val * 2)) (Odd.pow odd_five) (a j) (s i)
        (fun _ => castPoly 1)
    let mA := (batchEquiv (m := 3) (by decide) 3 witThrHprim).symm witThrInputU
    let ctBgv : Ciphertext 8 q := ⟨1, 1 * (∑ i, s i) + castPoly (centerLiftPoly mA + (17 : ℤ) • 1)⟩
    let bShT : Fin 2 → Fin 2 → KeySwitchKey 8 q 30 := fun j i =>
      collectiveAutKeyShare 17 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => castPoly 1)
    let gShT : Fin 2 → Fin 2 → KeySwitchKey 8 q 30 := fun j i =>
      collectiveAutKeyShare 17 1 (5 ^ (j.val * 2)) (Odd.pow odd_five) (a j) (s i)
        (fun _ => castPoly 1)
    let ctOutT := bsgsDiag 1 30 2 2 (fun j => collectiveAutKey (a j) (bShT j))
      (fun j => collectiveAutKey (a j) (gShT j)) witThrDiag ctBgv
    let ctBfv : Ciphertext 8 q :=
      ⟨1, 1 * (∑ i, s i) + castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1)⟩
    let ctOutB := bsgsDiag 1 30 2 2 (fun j => collectiveAutKey (a j) (bSh j))
      (fun j => collectiveAutKey (a j) (gSh j)) witThrDiag ctBfv
    let msgC := CKKS.encode (m := 3) (by decide) (2 ^ 24 : ℝ) (fun _ => (1 : ℂ))
    let ctC : Ciphertext 8 q := ⟨1, 1 * (∑ i, s i) + castPoly (msgC + 0)⟩
    let ctOutC := bsgsDiag 1 30 2 2 (fun j => collectiveAutKey (a j) (bSh j))
      (fun j => collectiveAutKey (a j) (gSh j)) witThrDiag ctC
    let ε : ℝ≥0 := ((65536 : ℕ) : ℝ≥0) / ((70001 : ℕ) : ℝ≥0)
    s 0 ≠ s 1 ∧ ε < 1 ∧
      (∀ row col, batchEquiv (m := 3) (by decide) 3 witThrHprim
        (bgvDecrypt 17 Finset.univ ctOutT (fun i => bgvPartial 17 ctOutT (s i) 1)) row col =
          (witThrMat witThrHprim row).mulVec (witThrInputU row) col) ∧
      (∀ row col, batchEquiv (m := 3) (by decide) 3 witThrHprim
        (bfvDecrypt 17 Finset.univ ctOutB (fun i => bfvPartial ctOutB (s i) 1)) row col =
          (witThrMat witThrHprim row).mulVec (witThrInputU row) col) ∧
      (∀ r : Fin 4, ‖ckksDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 24 : ℝ) Finset.univ ctOutC
        (fun i => partialScaled 1 ctOutC (s i) 1) r -
          witThrCKKSMat.mulVec
            (fun j => CKKS.embedInt (pow_ne_zero 3 two_ne_zero) msgC j / (2 ^ 24 : ℂ))
            r‖ < 1 / 10) ∧
      CloseTo (multiAdditiveReal 1 35000 (∑ i, s i) (fun _ : Fin 1 => ctOutB) {0})
        (multiAdditiveSim 1 35000 (fun _ : Fin 1 => ctOutB)
          (fun _ => castPoly (bsgsPoly witThrDiag ((BFV.delta q 17 : ℤ) • BFV.plainLift mA)))
          {0} (by decide : ({0} : Finset (Fin 2)) ≠ Finset.univ)) ε := by
  intro _ q s a bSh gSh mA ctBgv bShT gShT ctOutT ctBfv ctOutB msgC ctC ctOutC ε
  have hne : s 0 ≠ s 1 := fun h => by
    have h0 : (1 : ZMod q) = 0 := by
      simpa [s, Negacyclic.coeffs_one] using congrFun (congrArg Negacyclic.coeffs h) 0
    have : Fact (1 < q) := ⟨by norm_num [q]⟩
    exact one_ne_zero h0
  obtain ⟨hmu, hv_bd⟩ := witThrBgv_mu_and_bd
  have hbgv := fun row col => batchEquiv_threshold_bsgsDiag_bgvDecrypt (m := 3) (t := 17) (q := q)
    (n := 2) (n₁ := 2) (n₂ := 2) (by decide) 3 witThrHprim rfl 1 30 1 1 25 35000
    (fun _ _ => by decide)
    s a bShT (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    a gShT (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (witThrMat witThrHprim) witThrDiag (witThr_hM witThrHprim) witThrDiag_bd ctBgv _ witThrInputU
    (fun _ => 1) (witThr_phase s _) hmu hv_bd
    (fun _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num)) (by decide) row col
  have hbfv := fun row col => batchEquiv_threshold_bsgsDiag_bfvDecrypt (m := 3) (t := 17) (q := q)
    (n := 2) (n₁ := 2) (n₂ := 2) (by decide) 3 witThrHprim rfl 1 30 1 1 1 35000
    (fun _ _ => by decide)
    s a bSh (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    a gSh (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    (witThrMat witThrHprim) witThrDiag (witThr_hM witThrHprim) witThrDiag_bd ctBfv witThrInputU 1
    (fun _ => 1) (witThr_phase s _) Negacyclic.abs_one_coeffs_le
    (fun _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num)) (by decide) row col
  have hckks (r : Fin 4) : ‖ckksDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 24 : ℝ) Finset.univ ctOutC
      (fun i => partialScaled 1 ctOutC (s i) 1) r -
        witThrCKKSMat.mulVec
          (fun j => CKKS.embedInt (pow_ne_zero 3 two_ne_zero) msgC j / (2 ^ 24 : ℂ))
          r‖ < 1 / 10 := by
    have hres := threshold_bsgsDiag_ckksDecrypt_error_le (m := 3) (q := q) (n := 2)
      (n₁ := 2) (n₂ := 2) rfl (Δ := (2 ^ 24 : ℝ)) (by norm_num) 1 30 1 35000
      (fun _ _ => by decide)
      s a bSh (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      a gSh (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le)
      witThrDiag witThrCKKSMat (B_msg := 2 ^ 24 + 4) (B_err := 0) witThrCKKS_approx ctC msgC 0
      (fun _ => 1) (witThr_phase s _)
      (witThrMsg_bd (2 ^ 24) (by norm_num)) (fun _ => by simp)
      (fun _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num))
      (fun j => by
        have h := witThrCKKS_row_bound 30 2 (2 ^ 24 + 4) (by norm_num) j
        norm_num [q] at h ⊢
        exact lt_of_le_of_lt (add_le_add h le_rfl) (by norm_num)) r
    have hlt := witThrCKKS_div_lt 30 2 (2 ^ 24 + 4)
      (((2 ^ 3 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * ((35000 : ℕ) : ℝ))) (2 ^ 24) (1 / 10)
      (by norm_num) (by norm_num) r
    dsimp only [ctOutC]
    simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hres
    convert hres.trans_lt hlt
  have hcl := threshold_bsgsDiag_partialDecrypt_multi_closeTo (m := 3) (q := q) (n := 2)
    (n₁ := 2) (n₂ := 2) (Q := 1) (B_sm := 35000) 1 1 30 1 1 (fun _ _ _ _ => by decide)
    s a bSh (fun _ _ _ => 1) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    a gSh (fun _ _ _ => 1) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le)
    witThrDiag (fun _ => witThrDiag_bd) (fun _ => ctBfv)
    (fun _ => (BFV.delta q 17 : ℤ) • BFV.plainLift mA) (fun _ => 1) (fun _ => 1)
    (fun _ _ _ => by simpa only [Nat.cast_one, one_smul] using witThr_phase s _)
    (fun _ _ _ => Negacyclic.abs_one_coeffs_le) {0} (by decide)
  rw [Fin.sum_univ_one] at hcl
  refine ⟨hne, by norm_num [ε], hbgv, hbfv, hckks, hcl.mono (le_of_eq ?_)⟩
  norm_num [bsgsKsFactor]

private theorem witThrPrime : Nat.Prime 7918845953 :=
  let cert : List Cslib.Pratt.Step :=
    [⟨2, 1, []⟩, ⟨3, 2, [2]⟩, ⟨7, 3, [2, 3]⟩, ⟨29, 2, [2, 2, 7]⟩, ⟨59, 2, [2, 29]⟩,
      ⟨7918845953, 3, 59 :: List.replicate 27 2⟩]
  Cslib.Pratt.prime_of_certifies (cert := cert) (by decide +kernel)

-- W1b: Shamir `2`-of-`3` collective-key BSGS witness at prime `q = 7918845953` (`q % 17 = 14 ≠ 0`,
-- `m = 3, d = 8, n₁ = n₂ = 2, t = 17, ζ = 3, b = 1, ℓ = 33, B_d = 1, B_e = 1, B_sm = 2000000`,
-- committee `S = {0, 1}`, corrupt `C = {0}`): exact BGV and BFV decryption, CKKS error `< 1`, and
-- `Q = 1` Shamir smudging distance `< 1`.
private example :
    ∃ hq : Fact (Nat.Prime 7918845953),
    let _ := hq
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q : ℕ := 7918845953
    let hkn : 1 < 3 := by decide
    let hnq : 3 < q := by norm_num
    let hcop : Nat.Coprime (Nat.factorial 3) 17 := by decide
    let S : Finset (Fin 3) := {0, 1}
    let s : Fin 3 → Negacyclic (ZMod q) 8 :=
      ![1, Negacyclic.ofCoeffs fun l => if l.val = 1 then 1 else 0, 2]
    let rSh : Fin 8 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
    let a : Fin 2 → Fin 33 → Negacyclic (ZMod q) 8 := fun _ _ => 1
    let bSh : Fin 2 → Fin 3 → KeySwitchKey 8 q 33 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => castPoly 1)
    let gSh : Fin 2 → Fin 3 → KeySwitchKey 8 q 33 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ (j.val * 2)) (Odd.pow odd_five) (a j) (s i)
        (fun _ => castPoly 1)
    let bShT : Fin 2 → Fin 3 → KeySwitchKey 8 q 33 := fun j i =>
      collectiveAutKeyShare 17 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => castPoly 1)
    let gShT : Fin 2 → Fin 3 → KeySwitchKey 8 q 33 := fun j i =>
      collectiveAutKeyShare 17 1 (5 ^ (j.val * 2)) (Odd.pow odd_five) (a j) (s i)
        (fun _ => castPoly 1)
    let mA := (batchEquiv (m := 3) (by decide) 3 witThrHprim).symm witThrInputU
    let ctBgv : Ciphertext 8 q := ⟨1, 1 * (∑ i, s i) + castPoly (centerLiftPoly mA + (17 : ℤ) • 1)⟩
    let ctOutT := bsgsDiag 1 33 2 2 (fun j => collectiveAutKey (a j) (bShT j))
      (fun j => collectiveAutKey (a j) (gShT j)) witThrDiag ctBgv
    let ctBfv : Ciphertext 8 q :=
      ⟨1, 1 * (∑ i, s i) + castPoly ((BFV.delta q 17 : ℤ) • BFV.plainLift mA + 1)⟩
    let ctOutB := bsgsDiag 1 33 2 2 (fun j => collectiveAutKey (a j) (bSh j))
      (fun j => collectiveAutKey (a j) (gSh j)) witThrDiag ctBfv
    let msgC := CKKS.encode (m := 3) (by decide) (2 ^ 25 : ℝ) (fun _ => (1 : ℂ))
    let ctC : Ciphertext 8 q := ⟨1, 1 * (∑ i, s i) + castPoly (msgC + 0)⟩
    let ctOutC := bsgsDiag 1 33 2 2 (fun j => collectiveAutKey (a j) (bSh j))
      (fun j => collectiveAutKey (a j) (gSh j)) witThrDiag ctC
    let ε : ℝ≥0 := ((3886848 : ℕ) : ℝ≥0) / ((4000001 : ℕ) : ℝ≥0)
    q % 17 ≠ 0 ∧ ε < 1 ∧
      (∀ row col, batchEquiv (m := 3) (by decide) 3 witThrHprim
        (shamirBgvDecrypt 17 hcop S ctOutT
          (fun i => shamirPartial 3 17 ctOutT (shamirShare hkn hnq rSh (∑ j, s j) i) 1))
        row col = (witThrMat witThrHprim row).mulVec (witThrInputU row) col) ∧
      (∀ row col, batchEquiv (m := 3) (by decide) 3 witThrHprim
        (shamirBfvDecrypt 17 hcop S ctOutB
          (fun i => shamirPartial 3 1 ctOutB (shamirShare hkn hnq rSh (∑ j, s j) i) 1))
        row col = (witThrMat witThrHprim row).mulVec (witThrInputU row) col) ∧
      (∀ r : Fin 4, ‖ckksShamirDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 25 : ℝ) S ctOutC
        (fun i => shamirPartial 3 1 ctOutC (shamirShare hkn hnq rSh (∑ j, s j) i) 1) r -
          witThrCKKSMat.mulVec
            (fun j => CKKS.embedInt (pow_ne_zero 3 two_ne_zero) msgC j / (2 ^ 25 : ℂ)) r‖ < 1) ∧
      CloseTo (multiShamirReal hkn hnq 1 2000000 (∑ i, s i) (fun _ : Fin 1 => ctOutB) S {0})
        (multiShamirSim hkn hnq 1 2000000 (fun _ : Fin 1 => ctOutB)
          (fun _ => castPoly (bsgsPoly witThrDiag ((BFV.delta q 17 : ℤ) • BFV.plainLift mA)))
          S {0} {0} (Finset.Subset.refl _)) ε := by
  refine ⟨⟨witThrPrime⟩, ?_⟩
  intro _ _ q hkn hnq hcop S s rSh a bSh gSh bShT gShT mA ctBgv ctOutT ctBfv ctOutB msgC ctC
    ctOutC ε
  obtain ⟨hmu, hv_bd⟩ := witThrBgv_mu_and_bd
  have hcard : S.card = 2 := by decide
  have hbgv := fun row col => batchEquiv_shamir_bsgsDiag_bgvDecrypt (m := 3) (t := 17) (q := q)
    (k := 1) (n := 3) (n₁ := 2) (n₂ := 2) (by decide) 3 witThrHprim rfl hkn hnq hcop rSh S
    (by decide) 1 33 1 1 25 2000000 (fun _ => by norm_num) s a bShT (fun _ _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) a gShT (fun _ _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (witThrMat witThrHprim)
    witThrDiag (witThr_hM witThrHprim) witThrDiag_bd ctBgv _ witThrInputU (fun _ => 1)
    (witThr_phase s _) hmu hv_bd (fun _ _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num))
    (by norm_num [hcard, bsgsKsFactor]) row col
  have hbfv := fun row col => batchEquiv_shamir_bsgsDiag_bfvDecrypt (m := 3) (t := 17) (q := q)
    (k := 1) (n := 3) (n₁ := 2) (n₂ := 2) (by decide) 3 witThrHprim rfl hkn hnq hcop rSh S
    (by decide) 1 33 1 1 1 2000000 (fun _ => by norm_num) s a bSh (fun _ _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) a gSh (fun _ _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) (witThrMat witThrHprim)
    witThrDiag (witThr_hM witThrHprim) witThrDiag_bd ctBfv witThrInputU 1 (fun _ => 1)
    (witThr_phase s _) Negacyclic.abs_one_coeffs_le
    (fun _ _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num))
    (by norm_num [hcard, bsgsKsFactor]) row col
  have hckks (r : Fin 4) : ‖ckksShamirDecrypt (pow_ne_zero 3 two_ne_zero) (2 ^ 25 : ℝ) S ctOutC
    (fun i => shamirPartial 3 1 ctOutC (shamirShare hkn hnq rSh (∑ j, s j) i) 1) r -
      witThrCKKSMat.mulVec
        (fun j => CKKS.embedInt (pow_ne_zero 3 two_ne_zero) msgC j / (2 ^ 25 : ℂ)) r‖ < 1 := by
    have hres := shamir_bsgsDiag_ckksDecrypt_error_le (m := 3) (q := q) (k := 1) (n := 3)
      (n₁ := 2) (n₂ := 2) rfl hkn hnq (Δ := (2 ^ 25 : ℝ)) (by norm_num) S (by decide) rSh 1 33 1
      2000000 (fun _ => by norm_num) s a bSh (fun _ _ _ => 1) (fun _ _ _ => rfl)
      (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) a gSh (fun _ _ _ => 1) (fun _ _ _ => rfl)
      (fun _ _ _ _ => Negacyclic.abs_one_coeffs_le) witThrDiag witThrCKKSMat
      (B_msg := 2 ^ 25 + 4) (B_err := 0) witThrCKKS_approx ctC msgC 0 (fun _ => 1)
      (witThr_phase s _) (witThrMsg_bd (2 ^ 25) (by norm_num)) (fun _ => by simp)
      (fun _ _ l => (Negacyclic.abs_one_coeffs_le l).trans (by norm_num))
      (fun j => by
        have h := witThrCKKS_row_bound 33 3 (2 ^ 25 + 4) (by norm_num) j
        rw [hcard]
        norm_num [q] at h ⊢
        exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)
          (by norm_num)) r
    have hlt := witThrCKKS_div_lt 33 3 (2 ^ 25 + 4)
      (((2 ^ 3 : ℕ) : ℝ) * ((S.card : ℝ) * ((2000000 : ℕ) : ℝ))) (2 ^ 25) 1
      (by norm_num) (by norm_num [hcard]) r
    dsimp only [ctOutC]
    simp only [Complex.ofReal_pow, Complex.ofReal_ofNat] at hres
    convert hres.trans_lt hlt
  have hcl := shamir_bsgsDiag_multiShamir_closeTo (m := 3) (q := q) (k := 1) (n := 3)
    (n₁ := 2) (n₂ := 2) (Q := 1) (B_sm := 2000000) hkn hnq 1 1 33 1 1
    (fun _ _ _ _ => by norm_num) s a bSh (fun _ _ _ => 1) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le) a gSh (fun _ _ _ => 1)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => Negacyclic.abs_one_coeffs_le) witThrDiag
    (fun _ => witThrDiag_bd) (fun _ => ctBfv)
    (fun _ => (BFV.delta q 17 : ℤ) • BFV.plainLift mA) (fun _ => 1) (fun _ => 1)
    (fun _ _ _ => by simpa only [Nat.cast_one, one_smul] using witThr_phase s _)
    (fun _ _ _ => Negacyclic.abs_one_coeffs_le) S {0} {0} (Finset.Subset.refl _) (by decide)
  rw [Fin.sum_univ_one] at hcl
  refine ⟨by norm_num [q], by norm_num [ε], hbgv, hbfv, hckks, hcl.mono (le_of_eq ?_)⟩
  rw [show (S \ {0}).card = 1 by decide]
  norm_num [bsgsKsFactor]

-- W2: Boundary witnesses — rotation-free `n₁ = n₂ = 1` with `q = b = ℓ = 0` and arbitrary keys,
-- empty factor `n₁ = 0`, and `Q = 0` empty-query smudging distance `0`.
private example :
    (∀ (s : Fin 2 → Negacyclic (ZMod 0) 4)
      (aB aG : Fin 1 → Fin 0 → Negacyclic (ZMod 0) 4)
      (bS gS : Fin 1 → Fin 2 → KeySwitchKey 4 0 0)
      (d : Fin 1 → Fin 1 → Negacyclic ℤ 4)
      (ct : Ciphertext 4 0) (v : Negacyclic ℤ (2 ^ 2)),
      ct.phase (∑ i, s i) = castPoly v →
      ∃ e : Negacyclic ℤ (2 ^ 2),
        (bsgsDiag (m := 2) 0 0 1 1 (fun j => collectiveAutKey (aB j) (bS j))
          (fun j => collectiveAutKey (aG j) (gS j)) d ct).phase (∑ i, s i) =
          castPoly (bsgsPoly d v + (1 : ℤ) • e) ∧ ∀ l, |e.coeffs l| ≤ 0) ∧
    (∀ (s : Fin 2 → Negacyclic (ZMod 0) 4)
      (aB : Fin 0 → Fin 0 → Negacyclic (ZMod 0) 4) (aG : Fin 2 → Fin 0 → Negacyclic (ZMod 0) 4)
      (bS : Fin 0 → Fin 2 → KeySwitchKey 4 0 0) (gS : Fin 2 → Fin 2 → KeySwitchKey 4 0 0)
      (d : Fin 2 → Fin 0 → Negacyclic ℤ 4) (ct : Ciphertext 4 0) (v : Negacyclic ℤ (2 ^ 2)),
      ∃ e : Negacyclic ℤ (2 ^ 2),
        (bsgsDiag (m := 2) 0 0 0 2 (fun j => collectiveAutKey (aB j) (bS j))
          (fun j => collectiveAutKey (aG j) (gS j)) d ct).phase (∑ i, s i) =
          castPoly (bsgsPoly d v + (1 : ℤ) • e) ∧ ∀ l, |e.coeffs l| ≤ 0) ∧
    (∀ (s : Fin 2 → Negacyclic (ZMod 5) (2 ^ 2))
      (aB aG : Fin 2 → Fin 0 → Negacyclic (ZMod 5) (2 ^ 2))
      (bS gS : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 5 0)
      (d : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2))
      (cts : Fin 0 → Ciphertext (2 ^ 2) 5) (msgs : Fin 0 → Negacyclic ℤ (2 ^ 2)),
      CloseTo
        (multiAdditiveReal 1 0 (∑ i, s i)
          (fun r => bsgsDiag 0 0 2 2 (fun j => collectiveAutKey (aB j) (bS j))
            (fun j => collectiveAutKey (aG j) (gS j)) d (cts r)) {0})
        (multiAdditiveSim 1 0
          (fun r => bsgsDiag 0 0 2 2 (fun j => collectiveAutKey (aB j) (bS j))
            (fun j => collectiveAutKey (aG j) (gS j)) d (cts r))
          (fun r => castPoly (bsgsPoly d (msgs r))) ({0} : Finset (Fin 2)) (by decide)) 0) :=
  ⟨fun s aB aG bS gS d ct v hph => by
      simpa only [bsgsKsFactor, Nat.sub_self, zero_mul, mul_zero, add_zero, Nat.cast_zero,
        Nat.cast_one] using
        collectiveBsgsDiag_phase_and_noise_le (m := 2) (q := 0) (n := 2) (n₁ := 1) (n₂ := 1)
          0 0 1 0 1 (fun _ _ _ h => by omega) s aB bS (fun _ _ l => l.elim0)
          (fun _ j hj => by omega) (fun _ _ j hj => by omega) aG gS (fun _ _ l => l.elim0)
          (fun _ j hj => by omega) (fun _ _ j hj => by omega) d (fun _ h => by omega) ct v
          (fun _ _ => hph),
   fun s aB aG bS gS d ct v => by
      simpa only [bsgsKsFactor, zero_mul, mul_zero, Nat.cast_zero, Nat.cast_one] using
        collectiveBsgsDiag_phase_and_noise_le (m := 2) (q := 0) (n := 2) (n₁ := 0) (n₂ := 2)
          0 0 1 0 0 (fun _ h => by omega) s aB bS (fun _ _ l => l.elim0)
          (fun _ j => j.elim0) (fun _ _ j => j.elim0) aG gS (fun _ _ l => l.elim0)
          (fun h => by omega) (fun h => by omega) d (fun _ h => by omega) ct v
          (fun h => by omega),
   fun s aB aG bS gS d cts msgs => by
      have : NeZero 5 := ⟨by decide⟩
      simpa only [Fin.sum_univ_zero, Nat.cast_one] using
        threshold_bsgsDiag_partialDecrypt_multi_closeTo (m := 2) (q := 5) (n := 2)
          (n₁ := 2) (n₂ := 2) (Q := 0) (B_sm := 0) 1 0 0 0 1 (fun h => (h rfl).elim)
          s aB bS (fun _ _ l => l.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
          aG gS (fun _ _ l => l.elim0) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
          d (fun h => (h rfl).elim) cts msgs (fun r => r.elim0) (fun r => r.elim0)
          (fun _ _ r => r.elim0) (fun _ _ r => r.elim0) {0} (by decide)⟩

-- W3: Closed negative full-corruption witness (`n = 2, C = Finset.univ, m = 1, n₁ = n₂ = 1, q = 97,
-- Q = 1`, arbitrary `B_sm : ℕ`): compares real `bsgsDiag` under `∑ i, s i` against a zero-secret
-- `multiAdditiveReal` baseline (not `multiAdditiveSim`, which requires `C ≠ Finset.univ`).
-- Distinct nonzero shares `s 0 ≠ s 1` and nonzero mask yield phase `1` versus
-- `ctOut.phase 0 = 4 + 3 X ≠ 1`, so combining both corrupted shares achieves exact
-- `Game.advantage = 1` for every `B_sm`.
private example (B_sm : ℕ) :
    let q : ℕ := 97
    let s : Fin 2 → Negacyclic (ZMod q) 2 :=
      ![1, Negacyclic.ofCoeffs fun l => if l.val = 1 then 1 else 0]
    let a : Fin 1 → Fin 7 → Negacyclic (ZMod q) 2 := fun _ _ => 2
    let bS : Fin 1 → Fin 2 → KeySwitchKey 2 q 7 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => 0)
    let gS : Fin 1 → Fin 2 → KeySwitchKey 2 q 7 := fun j i =>
      collectiveAutKeyShare 1 1 (5 ^ j.val) (Odd.pow odd_five) (a j) (s i) (fun _ => 0)
    let ct : Ciphertext (2 ^ 1) q := ⟨3, 3 * (∑ i, s i) + 1⟩
    let ctOut : Ciphertext (2 ^ 1) q := bsgsDiag 1 7 1 1 (fun j => collectiveAutKey (a j) (bS j))
      (fun j => collectiveAutKey (a j) (gS j)) (fun _ _ => 1) ct
    let real : PMF (MultiAdditiveView 2 q 1 Finset.univ) :=
      multiAdditiveReal 1 B_sm (∑ i, s i) (fun _ => ctOut) Finset.univ
    let ideal : PMF (MultiAdditiveView 2 q 1 Finset.univ) :=
      multiAdditiveReal 1 B_sm 0 (fun _ => ctOut) Finset.univ
    let dist : MultiAdditiveView 2 q 1 Finset.univ → Bool := fun v =>
      decide (ctOut.phase (∑ i : Fin 2, v.1 ⟨i, Finset.mem_univ i⟩) = 1)
    s 0 ≠ s 1 ∧ Cslib.Crypto.Game.advantage (real.map dist) (ideal.map dist) = 1 := by
  intro q s a bS gS ct ctOut real ideal dist
  have hne : s 0 ≠ s 1 := fun h => by
    have h0 : (1 : ZMod q) = 0 := by
      simpa [s, Negacyclic.coeffs_one] using congrFun (congrArg Negacyclic.coeffs h) 0
    exact (by decide : (1 : ZMod 97) ≠ 0) h0
  have hph : ctOut.phase (∑ i, s i) = 1 := by
    have := bsgsDiag_single_phase 1 7 (fun j => collectiveAutKey (a j) (bS j))
      (fun j => collectiveAutKey (a j) (gS j)) (fun _ _ => (1 : Negacyclic ℤ 2)) ct (∑ i, s i) 1
      (by simp [ct, Ciphertext.phase])
    simpa [bsgsPoly] using this
  have hph0 : ctOut.phase 0 ≠ 1 := fun h => by
    have hct : ctOut = ct := by
      simp only [ctOut, bsgsDiag, rotStep, Fin.sum_univ_one, Fin.val_zero, ↓reduceIte,
        Ciphertext.mulConst, map_one, one_mul]
    have h0 : (ctOut.phase 0).coeffs 0 = (4 : ZMod q) := by
      rw [hct]
      have h3 : (3 : Negacyclic (ZMod q) 2) = 1 + 1 + 1 := by norm_num
      simp [ct, Ciphertext.phase, h3, add_mul, s, Fin.sum_univ_two, Negacyclic.coeffs_one]
      norm_num
    have h1 : (ctOut.phase 0).coeffs 0 = (1 : ZMod q) := by
      simpa [Negacyclic.coeffs_one] using congrFun (congrArg Negacyclic.coeffs h) 0
    exact (by decide : (4 : ZMod 97) ≠ 1) (h0.symm.trans h1)
  have hrun (sec : Negacyclic (ZMod q) 2) (b : Bool)
      (hb : decide (ctOut.phase sec = 1) = b) :
      (multiAdditiveReal 1 B_sm sec (fun _ => ctOut) Finset.univ).map dist = _root_.PMF.pure b := by
    dsimp only [multiAdditiveReal]
    rw [_root_.PMF.map_bind]
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun sh hsh => ?_
    have hsum : ∑ i : Fin 2, sh i = sec :=
      (ProbComp.mem_support_sampleAdditiveShares_iff sec sh).mp hsh
    rw [_root_.PMF.map_comp]
    simp only [Function.comp_def, dist, hsum, hb]
    exact _root_.PMF.map_const _ b
  refine ⟨hne, ?_⟩
  rw [hrun (∑ i, s i) true (decide_eq_true hph), hrun 0 false (decide_eq_false hph0)]
  simp [Cslib.Crypto.Game.advantage, Cslib.Crypto.Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
